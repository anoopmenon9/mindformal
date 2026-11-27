import MindFormal.Run.A881AcquiredRoutes.QueryTracking
set_option linter.style.header false

/-! A pre-event comparison uses only the prefix on which its drive
agrees. Its constants are bounded by the declared full-horizon R5 bill;
continuity includes a first event without extending the old drive past it. -/
set_option backward.isDefEq.respectTransparency false
namespace MindFormal.A881AcquiredRoutes
noncomputable section
open Set MeasureTheory CountableContinuationRepair

variable {N n : ℕ} {T : Type*} [Fintype T]

omit [Fintype T] in
theorem queryWriterBound_nonnegative (F : FormationPlan N n T)
    {X E K : ℝ} (hX : 0 ≤ X) (hE : 0 ≤ E) (hK : 0 ≤ K) :
    0 ≤ queryWriterBound (N := N) F.β X E K := by
  have := F.beta_positive.le
  have := sub_nonneg.mpr F.beta_lt_one.le
  unfold queryWriterBound
  positivity

omit [Fintype T] in
theorem queryBankError_horizon_mono (F : FormationPlan N n T)
    {X E K εW bW a b : ℝ} (hX : 0 ≤ X) (hE : 0 ≤ E) (hK : 0 ≤ K) (hab : a ≤ b) :
    queryBankError F a X E K εW bW ≤ queryBankError F b X E K εW bW := by
  unfold queryBankError
  exact add_le_add (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hab F.gain_positive.le)
      (queryWriterBound_nonnegative F hX hE hK))) le_rfl

def QueryBudget.restrict {F : FormationPlan N n T} {P : SharpPath N n T Unit}
    {G : Fin N → Fin N → ℝ} (Q : QueryBudget F P G) {h : ℝ} (hh : h ∈ Icc 0 Q.H) :
    QueryBudget F P G :=
  { Q with
    H := h
    horizon_nonnegative := hh.1
    drive_bound := fun t ht => Q.drive_bound t ⟨ht.1, ht.2.trans hh.2⟩
    activity_noise := fun t ht => Q.activity_noise t ⟨ht.1, ht.2.trans hh.2⟩
    relation_noise := fun t ht => Q.relation_noise t ⟨ht.1, ht.2.trans hh.2⟩
    relation_cap := fun i j =>
      (add_le_add le_rfl (queryBankError_horizon_mono F Q.activity_nonnegative
        Q.drive_nonnegative Q.relation_nonnegative hh.2)).trans_lt (Q.relation_cap i j) }

theorem QueryBudget.restrict_allowance {F : FormationPlan N n T}
    {P : SharpPath N n T Unit} {G : Fin N → Fin N → ℝ}
    (Q : QueryBudget F P G) {h : ℝ} (hh : h ∈ Icc 0 Q.H) :
    (Q.restrict hh).allowance ≤ Q.allowance := by
  change Q.E₀ + (((N + 1) * N * Q.X *
    queryBankError F h Q.X Q.E Q.K Q.εW Q.bW / F.activity.σ) + 4 * Q.bx) /
      (1 - Q.L) ≤ Q.allowance
  unfold QueryBudget.allowance QueryBudget.dT QueryBudget.dW
  gcongr
  · exact sub_nonneg.mpr Q.contraction.le
  · exact F.activity.σ_pos.le
  · have := Q.activity_nonnegative
    positivity
  · exact queryBankError_horizon_mono F Q.activity_nonnegative Q.drive_nonnegative
      Q.relation_nonnegative hh.2

def FrozenQuery.restrict {p : ActivityParameters} {G : Fin N → Fin N → ℝ} {H : ℝ}
    (R : FrozenQuery p G H) {h : ℝ} (hh : h ∈ Icc 0 H) : FrozenQuery p G h where
  e := R.e
  y := R.y
  target_integrable i := (R.target_integrable i).mono_set (by
    rw [uIcc_of_le hh.1, uIcc_of_le (hh.1.trans hh.2)]
    exact Icc_subset_Icc le_rfl hh.2)
  equation t ht := R.equation t ⟨ht.1, ht.2.trans hh.2⟩

theorem native_query_pre_event (F : FormationPlan N n T) (P : SharpPath N n T Unit)
    (G : Fin N → Fin N → ℝ) (Q : QueryBudget F P G) (R : FrozenQuery F.activity G Q.H)
    {τ : ℝ} (hτ : τ ∈ Icc 0 Q.H)
    (hcalendar : ∀ t ∈ Ico 0 τ, R.e t = fun i => P.input t i + F.d * P.pulse t i)
    (hentry : ∀ i, |mindActivity (P.state 0) i - R.y 0 i| ≤ Q.E₀) :
    ∀ t ∈ Icc 0 τ, ∀ i, |mindActivity (P.state t) i - R.y t i| ≤ Q.allowance := by
  classical
  by_cases hn : Nonempty (Fin N)
  case neg =>
    intro t ht i
    exact False.elim (hn ⟨i⟩)
  have hD : 0 ≤ Q.dW := by
    have hε := (abs_nonneg _).trans (Q.entering_bank hn.some hn.some)
    have hb := (abs_nonneg _).trans (Q.relation_noise 0
      ⟨le_rfl, Q.horizon_nonnegative⟩ hn.some hn.some)
    have hm := queryWriterBound_nonnegative F Q.activity_nonnegative
      Q.drive_nonnegative Q.relation_nonnegative
    unfold QueryBudget.dW queryBankError
    have := F.gain_positive.le
    have := Q.horizon_nonnegative
    positivity
  have hallow : Q.E₀ ≤ Q.allowance := by
    unfold QueryBudget.allowance QueryBudget.dT
    have hden := sub_pos.mpr Q.contraction
    have hnum : 0 ≤ (N + 1) * N * Q.X * Q.dW / F.activity.σ + 4 * Q.bx := by
      have := Q.activity_nonnegative
      have := Q.activity_noise_nonnegative
      have := F.activity.σ_pos.le
      positivity
    exact le_add_of_nonneg_right (div_nonneg hnum hden.le)
  intro t ht i
  by_cases hz : τ = 0
  · have ht0 : t = 0 := by linarith [ht.1, ht.2]
    rw [ht0]
    exact (hentry i).trans hallow
  have hτp : 0 < τ := lt_of_le_of_ne hτ.1 (Ne.symm hz)
  have hprefix : Ico (0 : ℝ) τ ⊆ {t | |mindActivity (P.state t) i - R.y t i| ≤ Q.allowance} := by
    intro u hu
    let Q' := Q.restrict (h := u) ⟨hu.1, hu.2.le.trans hτ.2⟩
    let R' := R.restrict (h := u) ⟨hu.1, hu.2.le.trans hτ.2⟩
    have hh := native_query_tracking F P G Q' R' (by
      intro s hs
      exact hcalendar s ⟨hs.1, hs.2.trans_lt hu.2⟩) hentry u ⟨hu.1, le_rfl⟩ i
    exact hh.trans (Q.restrict_allowance ⟨hu.1, hu.2.le.trans hτ.2⟩)
  have hclosed : IsClosed {t | |mindActivity (P.state t) i - R.y t i| ≤ Q.allowance} :=
    isClosed_le (by unfold mindActivity; fun_prop) continuous_const
  have hc := closure_minimal hprefix hclosed
  rw [closure_Ico hτp.ne] at hc
  exact hc ht

end
end MindFormal.A881AcquiredRoutes
