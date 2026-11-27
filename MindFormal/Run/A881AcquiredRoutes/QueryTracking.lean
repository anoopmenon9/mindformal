import MindFormal.Run.A881AcquiredRoutes.QueryCaps
import MindFormal.Tools.A881AcquiredRoutes.ContractiveConvolution
import MindFormal.Tools.ReceiptTiming.ConstantVariation
set_option linter.style.header false

/-! R5 compares a full native read with the frozen-bank comparison
under the same drive calendar. Its discrepancy is derived, not a field. -/
set_option backward.isDefEq.respectTransparency false
namespace MindFormal.A881AcquiredRoutes
noncomputable section
open Set MeasureTheory CountableContinuationRepair
open scoped BigOperators

variable {N n : ℕ} {T : Type*} [Fintype T]

structure QueryBudget (F : FormationPlan N n T) (P : SharpPath N n T Unit)
    (G : Fin N → Fin N → ℝ) where
  H : ℝ
  X : ℝ
  E : ℝ
  K : ℝ
  εW : ℝ
  bx : ℝ
  bW : ℝ
  E₀ : ℝ
  horizon_nonnegative : 0 ≤ H
  activity_nonnegative : 0 ≤ X
  drive_nonnegative : 0 ≤ E
  relation_nonnegative : 0 ≤ K
  entry_nonnegative : 0 ≤ E₀
  activity_noise_nonnegative : 0 ≤ bx
  coefficients : P.data = F.data
  entering_bank : ∀ i j, |mindRelation (P.state 0) i j - G i j| ≤ εW
  entering_trace : ∀ i, mindTrace (P.state 0) i () ≤ X
  drive_bound : ∀ t ∈ Icc 0 H, ∀ i, |P.input t i + F.d * P.pulse t i| ≤ E
  activity_noise : ∀ t ∈ Icc 0 H, ∀ i, |P.driver t.toNNReal (.inr (.inl i))| ≤ bx
  relation_noise : ∀ t ∈ Icc 0 H, ∀ i j, |P.driver t.toNNReal (.inl (i, j))| ≤ bW
  relation_cap : ∀ i j, |G i j| + queryBankError F H X E K εW bW < K
  activity_cap : ∀ i, max (mindActivity (P.state 0) i) (1 - P.data.activity.g) + 4 * bx < X
  contraction : (N + 1) * rowSumNorm G / F.activity.σ < 1

def QueryBudget.L {F : FormationPlan N n T} {P : SharpPath N n T Unit}
    {G : Fin N → Fin N → ℝ} (_Q : QueryBudget F P G) : ℝ :=
  (N + 1) * rowSumNorm G / F.activity.σ

def QueryBudget.dW {F : FormationPlan N n T} {P : SharpPath N n T Unit}
    {G : Fin N → Fin N → ℝ} (Q : QueryBudget F P G) : ℝ :=
  queryBankError F Q.H Q.X Q.E Q.K Q.εW Q.bW

def QueryBudget.dT {F : FormationPlan N n T} {P : SharpPath N n T Unit}
    {G : Fin N → Fin N → ℝ} (Q : QueryBudget F P G) : ℝ :=
  (N + 1) * N * Q.X * Q.dW / F.activity.σ

def QueryBudget.allowance {F : FormationPlan N n T} {P : SharpPath N n T Unit}
    {G : Fin N → Fin N → ℝ} (Q : QueryBudget F P G) : ℝ :=
  Q.E₀ + (Q.dT + 4 * Q.bx) / (1 - Q.L)

structure FrozenQuery (p : ActivityParameters) (G : Fin N → Fin N → ℝ) (H : ℝ) where
  e : ℝ → Fin N → ℝ
  y : C(ℝ, Fin N → ℝ)
  target_integrable : ∀ i, IntervalIntegrable (fun t => queryTarget p.σ p.g G (e t) (y t) i)
    volume 0 H
  equation : ∀ t ∈ Icc 0 H, ∀ i, y t i - y 0 i =
    ∫ s in (0 : ℝ)..t, p.ν * (queryTarget p.σ p.g G (e s) (y s) i - y s i)

theorem FrozenQuery.convolution {p : ActivityParameters} {G : Fin N → Fin N → ℝ}
    {H : ℝ} (R : FrozenQuery p G H) (t : ℝ) (ht : t ∈ Icc 0 H) (i : Fin N) :
    R.y t i = expConv p.ν (R.y 0 i)
      (fun s => queryTarget p.σ p.g G (R.e s) (R.y s) i) t := by
  have hsub : uIcc (0 : ℝ) t ⊆ uIcc 0 H := by
    rw [uIcc_of_le ht.1, uIcc_of_le (ht.1.trans ht.2)]
    exact Icc_subset_Icc le_rfl ht.2
  have hh := ReceiptTiming.constant_variation ht.1 p.ν (fun s => R.y s i)
    (fun s => p.ν * queryTarget p.σ p.g G (R.e s) (R.y s) i)
    (by fun_prop) ((R.target_integrable i).mono_set hsub |>.const_mul p.ν)
    (fun s hs => by
      convert R.equation s ⟨hs.1, hs.2.trans ht.2⟩ i using 1
      congr 1
      ext u
      ring)
  rw [expConv_eq, ← intervalIntegral.integral_const_mul]
  convert hh using 1
  congr 1
  apply intervalIntegral.integral_congr
  intro s _
  ring

theorem FormationPlan.actual_target (F : FormationPlan N n T)
    (P : SharpPath N n T Unit) (hd : P.data = F.data) (t : ℝ) (i : Fin N) :
    P.target i t = queryTarget F.activity.σ F.activity.g (mindRelation (P.state t))
      (fun j => P.input t j + F.d * P.pulse t j) (mindActivity (P.state t)) i := by
  unfold SharpPath.target queryTarget
  rw [hd]
  congr 1
  funext j
  simp [FormationPlan.data, formationData, assembledInputs, rawInput,
    CompanionNoisePilot.pilotTransform]

/-- Uniform full-native R5 error, with the printed E₀ and 4bx constants.
The supplied comparison solves I with the full moving pool. The equality
of drive calendars is the printed transfer qualification, separate from any
later winner/margin certificate. Values and all II entries remain live. -/
theorem native_query_tracking (F : FormationPlan N n T) (P : SharpPath N n T Unit)
    (G : Fin N → Fin N → ℝ) (Q : QueryBudget F P G)
    (R : FrozenQuery F.activity G Q.H)
    (hcalendar : ∀ t ∈ Icc 0 Q.H, R.e t = fun j => P.input t j + F.d * P.pulse t j)
    (hentry : ∀ i, |mindActivity (P.state 0) i - R.y 0 i| ≤ Q.E₀) :
    ∀ t ∈ Icc 0 Q.H, ∀ i, |mindActivity (P.state t) i - R.y t i| ≤ Q.allowance := by
  classical
  by_cases hn : Nonempty (Fin N)
  case neg =>
    intro t ht i
    exact False.elim (hn ⟨i⟩)
  have hc := native_query_caps F P Q.coefficients G Q.activity_nonnegative
    Q.drive_nonnegative Q.relation_nonnegative Q.activity_noise_nonnegative
    Q.entering_bank Q.entering_trace Q.drive_bound Q.activity_noise Q.relation_noise
    Q.relation_cap Q.activity_cap
  have hdW : 0 ≤ Q.dW := by
    exact (abs_nonneg _).trans
      ((hc 0 ⟨le_rfl, Q.horizon_nonnegative⟩).2.2.2 hn.some hn.some)
  have hdT : 0 ≤ Q.dT := by
    unfold QueryBudget.dT
    exact div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
      (by positivity) (by positivity)) Q.activity_nonnegative) hdW) F.activity.σ_pos.le
  have hL : 0 ≤ Q.L := by
    unfold QueryBudget.L rowSumNorm
    exact div_nonneg (by positivity) F.activity.σ_pos.le
  have hh := contractive_convolution_bound Q.horizon_nonnegative F.activity.ν_pos
    Q.entry_nonnegative hdT Q.activity_noise_nonnegative hL Q.contraction
    (fun t => mindActivity (P.state t)) R.y
    (by exact (continuous_pi fun i => (continuous_apply _).comp P.state.continuous).continuousOn)
    R.y.continuous.continuousOn (P.target)
    (fun i t => queryTarget F.activity.σ F.activity.g G (R.e t) (R.y t) i)
    (fun i => P.target_integrable i Q.horizon_nonnegative) R.target_integrable hentry
    R.convolution (fun t ht i => by
      have hn := P.activity_near_targetConv i (fun s hs => Q.activity_noise s hs i) t ht
      simpa only [SharpPath.targetConv, Q.coefficients, FormationPlan.data, formationData] using hn)
    (fun t ht i => by
      have hb := queryTarget_bank_error (g := F.activity.g) F.activity.σ_pos
        Q.activity_nonnegative hdW (mindRelation (P.state t)) G (R.e t)
        (mindActivity (P.state t)) ((hc t ht).2.2.2)
        (fun j => by rw [abs_of_nonneg ((P.physical t).1 j)]; exact ((hc t ht).1 j).le) i
      have hx := queryTarget_contraction (g := F.activity.g) F.activity.σ_pos
        (norm_nonneg (mindActivity (P.state t) - R.y t)) G (R.e t)
        (mindActivity (P.state t)) (R.y t)
        (fun j => norm_le_pi_norm (mindActivity (P.state t) - R.y t) j) i
      have ha := abs_sub_le (P.target i t)
        (queryTarget F.activity.σ F.activity.g G (R.e t) (mindActivity (P.state t)) i)
        (queryTarget F.activity.σ F.activity.g G (R.e t) (R.y t) i)
      rw [F.actual_target P Q.coefficients, ← hcalendar t ht] at ha
      rw [F.actual_target P Q.coefficients, ← hcalendar t ht]
      exact ha.trans (add_le_add hb hx))
  intro t ht i
  exact (norm_le_pi_norm (mindActivity (P.state t) - R.y t) i).trans (hh t ht)

end
end MindFormal.A881AcquiredRoutes
