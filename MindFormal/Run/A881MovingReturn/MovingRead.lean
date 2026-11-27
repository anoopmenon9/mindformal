import MindFormal.Equations.A881MovingReturn.RestPoint
import MindFormal.Tools.A881MovingReturn.ContractionComparison
import MindFormal.Tools.A881MovingReturn.ConvolutionEnvelope
import MindFormal.Run.A881MovingReturn.FixedSupportRead
set_option linter.style.header false

/-! R12d is obtained from I's integral equation about the constructed
limiting rest. The R5 allowance and all its horizon-dependent caps remain
live at the selected read horizon. -/
set_option backward.isDefEq.respectTransparency false
namespace MindFormal.A881MovingReturn
noncomputable section
open Set MeasureTheory A881AcquiredRoutes AccessibleOutcome CountableContinuationRepair
open scoped BigOperators NNReal

variable {N n : ℕ} {T : Type*} [Fintype T]

theorem limiting_root_bound (p : ActivityParameters) (G : Fin N → Fin N → ℝ)
    (hL : bankL p G < 1) {H δ D : ℝ} (R : FrozenQuery p G H)
    (eLim : Fin N → ℝ) (hH : 0 ≤ H) (hD : 0 ≤ D)
    (he : ∀ t ∈ Icc 0 H, ∀ i, |R.e t i - eLim i| ≤ p.σ * D * Real.exp (-δ * t)) :
    ∀ t ∈ Icc 0 H, ‖R.y t - rest p G hL eLim‖ ≤
      lag (p.ν * (1 - bankL p G)) δ ‖R.y 0 - rest p G hL eLim‖ (p.ν * ((N + 1) * D)) t := by
  let r := rest p G hL eLim
  let L := bankL p G
  let F := (N + 1) * D
  have hL0 : 0 ≤ L := bankL_nonnegative p G
  have hF : 0 ≤ F := mul_nonneg (by positivity) hD
  have hφ : Continuous (fun t => ‖R.y t - r‖) := (R.y.continuous.sub continuous_const).norm
  have hV : Continuous (fun t => L * ‖R.y t - r‖ + F * Real.exp (-δ * t)) :=
    (hφ.const_mul L).add (by fun_prop)
  have htarget (t : ℝ) (ht : t ∈ Icc 0 H) (i : Fin N) :
      |queryTarget p.σ p.g G (R.e t) (R.y t) i - r i| ≤
        L * ‖R.y t - r‖ + F * Real.exp (-δ * t) := by
    have hc := queryTarget_contraction (g := p.g) p.σ_pos (norm_nonneg (R.y t - r)) G
      (R.e t) (R.y t) r (fun j => norm_le_pi_norm (R.y t - r) j) i
    have hi := target_input_error p G (R.e t) eLim r
      (mul_nonneg (mul_nonneg p.σ_pos.le hD) (Real.exp_pos _).le) (he t ht) i
    have hroot := congrFun (rest_equation p G hL eLim) i
    have hcancel : (N + 1 : ℝ) * (p.σ * D * Real.exp (-δ * t)) / p.σ =
        F * Real.exp (-δ * t) := by dsimp [F]; field_simp [p.σ_pos.ne']
    rw [hcancel] at hi
    rw [hroot] at hi
    exact (abs_sub_le _ (queryTarget p.σ p.g G (R.e t) r i) _).trans (add_le_add hc hi)
  apply contractive_fading_bound p.ν_pos hL0 hL hH hφ
  intro t ht
  have hsub : uIcc (0 : ℝ) t ⊆ uIcc 0 H := by
    rw [uIcc_of_le ht.1, uIcc_of_le hH]
    exact Icc_subset_Icc le_rfl ht.2
  have hnonneg : 0 ≤ expConv p.ν ‖R.y 0 - r‖
      (fun s => L * ‖R.y s - r‖ + F * Real.exp (-δ * s)) t := by
    rw [expConv_eq]
    apply add_nonneg (mul_nonneg (Real.exp_pos _).le (norm_nonneg _))
    apply mul_nonneg p.ν_pos.le
    apply intervalIntegral.integral_nonneg ht.1
    intro s _
    exact mul_nonneg (Real.exp_pos _).le
      (add_nonneg (mul_nonneg hL0 (norm_nonneg _)) (mul_nonneg hF (Real.exp_pos _).le))
  apply (pi_norm_le_iff_of_nonneg hnonneg).mpr
  intro i
  have hh := convolution_envelope p.ν_pos ht.1 ((R.target_integrable i).mono_set hsub)
    intervalIntegrable_const (hV.intervalIntegrable 0 t)
    (norm_le_pi_norm (R.y 0 - r) i) (fun s hs => htarget s ⟨hs.1, hs.2.trans ht.2⟩ i)
  have hconst : expConv p.ν (r i) (fun _ => r i) t = r i := by
    rw [constant_convolution p.ν_pos]
    ring
  rw [← R.convolution t ht i, hconst] at hh
  exact hh

theorem limiting_root_clearance (p : ActivityParameters) (G : Fin N → Fin N → ℝ)
    (hL : bankL p G < 1) {H δ D ε α : ℝ} (R : FrozenQuery p G H)
    (eLim : Fin N → ℝ) (hH : 0 ≤ H) (hδ : 0 < δ) (hD : 0 ≤ D) (hε : 0 < ε)
    (he : ∀ t ∈ Icc 0 H, ∀ i, |R.e t i - eLim i| ≤ p.σ * D * Real.exp (-δ * t))
    (horizon : clearanceHorizon (min (p.ν * (1 - bankL p G)) δ)
      (‖R.y 0 - rest p G hL eLim‖ + 2 * (p.ν * ((N + 1) * D)) /
        (Real.exp 1 * min (p.ν * (1 - bankL p G)) δ)) ε ≤ H)
    (h : Fin N) (hroot : α + 2 * ε < rest p G hL eLim h) : α + ε < R.y H h := by
  have hb := (limiting_root_bound p G hL R eLim hH hD he) H ⟨hH, le_rfl⟩
  have ha : 0 < p.ν * (1 - bankL p G) := mul_pos p.ν_pos (sub_pos.mpr hL)
  have hl := lag_clearance ha hδ (norm_nonneg _) (mul_nonneg p.ν_pos.le
    (mul_nonneg (by positivity) hD)) hε hH horizon
  have hc := (norm_le_pi_norm (R.y H - rest p G hL eLim) h).trans (hb.trans hl)
  have hlo := (abs_le.mp hc).1
  change -ε ≤ R.y H h - rest p G hL eLim h at hlo
  linarith

theorem limiting_root_native_read (F : FormationPlan N n T) (P : SharpPath N n T Unit)
    (G : Fin N → Fin N → ℝ) (Q : QueryBudget F P G) (R : FrozenQuery F.activity G Q.H)
    {δ D ε α : ℝ} (eLim : Fin N → ℝ) (hδ : 0 < δ) (hD : 0 ≤ D) (hε : 0 < ε)
    (he : ∀ t ∈ Icc 0 Q.H, ∀ i, |R.e t i - eLim i| ≤ F.activity.σ * D * Real.exp (-δ * t))
    (horizon : clearanceHorizon (min (F.activity.ν * (1 - bankL F.activity G)) δ)
      (‖R.y 0 - rest F.activity G Q.contraction eLim‖ +
        2 * (F.activity.ν * ((N + 1) * D)) /
        (Real.exp 1 * min (F.activity.ν * (1 - bankL F.activity G)) δ)) ε ≤ Q.H)
    (h : Fin N) (hroot : α + 2 * ε < rest F.activity G Q.contraction eLim h)
    (hcalendar : ∀ t ∈ Icc 0 Q.H, R.e t = fun i => P.input t i + F.d * P.pulse t i)
    (hentry : ∀ i, |mindActivity (P.state 0) i - R.y 0 i| ≤ Q.E₀)
    (herror : Q.allowance < ε) :
    ReadResult P R.y Q.H Q.allowance α ∧ α < mindActivity (P.state Q.H) h ∧
      ∃ τ ≤ Q.H, firstContact (fun t => mindActivity (P.state t) h - α) Q.H = some τ := by
  have hm := limiting_root_clearance F.activity G Q.contraction R eLim
    Q.horizon_nonnegative hδ hD hε he horizon h hroot
  have hr := read_result P R.y (α := α) (native_query_tracking F P G Q R hcalendar hentry)
  have hh := hr.above Q.H ⟨Q.horizon_nonnegative, le_rfl⟩ h (by linarith)
  refine ⟨hr, hh, ?_⟩
  exact firstContact_by (((continuous_apply _).comp P.state.continuous).sub continuous_const)
    ⟨Q.horizon_nonnegative, le_rfl⟩ (sub_nonneg.mpr hh.le)

/-- R12d's vanishing prefactor already starts at the limiting root.
The singleton native read still uses its actual live R5 entry budget. -/
structure ZeroHorizonReadFacts (N n : ℕ) (T : Type*) [Fintype T] : Prop where
  native_read : ∀ (F : FormationPlan N n T) (P : SharpPath N n T Unit)
    (G : Fin N → Fin N → ℝ) (Q : QueryBudget F P G) (R : FrozenQuery F.activity G Q.H)
    (δ D ε α : ℝ) (eLim : Fin N → ℝ), 0 < δ → 0 ≤ D → 0 < ε → Q.H = 0 →
    ‖R.y 0 - rest F.activity G Q.contraction eLim‖ +
      2 * (F.activity.ν * ((N + 1) * D)) /
        (Real.exp 1 * min (F.activity.ν * (1 - bankL F.activity G)) δ) = 0 →
    ∀ h, α + 2 * ε < rest F.activity G Q.contraction eLim h →
    (∀ t ∈ Icc 0 Q.H, R.e t = fun i => P.input t i + F.d * P.pulse t i) →
    (∀ i, |mindActivity (P.state 0) i - R.y 0 i| ≤ Q.E₀) → Q.allowance < ε →
    ReadResult P R.y Q.H Q.allowance α ∧ α < mindActivity (P.state 0) h ∧
      firstContact (fun t => mindActivity (P.state t) h - α) Q.H = some 0

theorem zero_horizon_read_facts : ZeroHorizonReadFacts N n T where
  native_read F P G Q R δ D ε α eLim hδ hD hε hH hamp h hroot hcalendar hentry herror := by
    have ha : 0 < F.activity.ν * (1 - bankL F.activity G) :=
      mul_pos F.activity.ν_pos (sub_pos.mpr Q.contraction)
    have hcoef : 0 ≤ 2 * (F.activity.ν * ((N + 1) * D)) /
        (Real.exp 1 * min (F.activity.ν * (1 - bankL F.activity G)) δ) :=
      div_nonneg (mul_nonneg (by norm_num) (mul_nonneg F.activity.ν_pos.le
        (mul_nonneg (by positivity) hD))) (mul_pos (Real.exp_pos _) (lt_min ha hδ)).le
    have hn : ‖R.y 0 - rest F.activity G Q.contraction eLim‖ = 0 := by
      linarith [norm_nonneg (R.y 0 - rest F.activity G Q.contraction eLim)]
    have hy := sub_eq_zero.mp (norm_eq_zero.mp hn)
    have hr := read_result P R.y (α := α) (native_query_tracking F P G Q R hcalendar hentry)
    have hzero : (0 : ℝ) ∈ Icc 0 Q.H := by simp [hH]
    have hh := hr.above 0 hzero h (by rw [hy]; linarith)
    exact ⟨hr, hh, firstContact_entry
      (((continuous_apply _).comp P.state.continuous).sub continuous_const)
      Q.horizon_nonnegative (sub_nonneg.mpr hh.le)⟩

end
end MindFormal.A881MovingReturn
