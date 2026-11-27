import MindFormal.Chapters.Ch07Concepts.CoholdingCalendarBank
import MindFormal.Tools.ActivityConvolution
set_option linter.style.header false

namespace MindFormal.ConceptPreparation
noncomputable section
open Set MeasureTheory
open CoholdingExample

variable {N : ℕ}

def calendarRelationM (P : Parameters) (X R Ub : ℝ) : ℝ :=
  (P.m : ℝ) * R * ((1 / 10) * Ub + (9 / 10) * X)

/-- A full-bank drift bound derived from the complete II coefficient,
without assuming signs for the current bank. -/
theorem calendarRelation_growth (P : Parameters) (x r U : ℝ → Fin N → ℝ)
    {t X R Ub : ℝ} (hX : 0 ≤ X) (hR : 0 ≤ R) (hUb : 0 ≤ Ub)
    (hx : ∀ i, |x t i| ≤ X) (hr : ∀ i, |r t i| ≤ R)
    (hU : ∀ i, |U t i| ≤ Ub) (W : RelationBank N) :
    ‖calendarRelation P x r U t W‖ ≤
      calendarRelationL N P X R * ‖W‖ + calendarRelationM P X R Ub := by
  have hd := (calendarRelation_lipschitz P x r U hX hR hx hr).dist_le_mul W 0
  rw [dist_eq_norm, dist_zero_right] at hd
  exact (norm_le_norm_sub_add _ _).trans
    (add_le_add hd (calendarRelation_zero_bound P x r U hX hR hUb hx hr hU))

/-- A priori complete-bank bound for the whole finite calendar.
This is derived from full II and primitive activity/trace/drive bounds;
it can be used to choose C3--C6 boxes before a stochastic tube is priced. -/
theorem calendar_bank_growth (P : Parameters) {H X R Ub : ℝ}
    (hX : 0 ≤ X) (hR : 0 ≤ R) (hUb : 0 ≤ Ub)
    (x r U : ℝ → Fin N → ℝ) (hx : Continuous x) (hr : Continuous r)
    (hU : Continuous U) (W : ℝ → RelationBank N) (hW : Continuous W) (W₀ : RelationBank N)
    (hxB : ∀ t ∈ Icc 0 H, ∀ i, |x t i| ≤ X)
    (hrB : ∀ t ∈ Icc 0 H, ∀ i, |r t i| ≤ R)
    (hUB : ∀ t ∈ Icc 0 H, ∀ i, |U t i| ≤ Ub)
    (heq : ∀ t ∈ Icc 0 H, W t = W₀ + ∫ s in (0 : ℝ)..t, calendarRelation P x r U s (W s)) :
    ∀ t ∈ Icc 0 H, ‖W t‖ ≤
      (‖W₀‖ + calendarRelationM P X R Ub * H) * Real.exp (calendarRelationL N P X R * t) := by
  have hm : 0 ≤ (P.m : ℝ) := by exact_mod_cast P.m_pos.le
  have hM : 0 ≤ calendarRelationM P X R Ub := by unfold calendarRelationM; positivity
  have hL := calendarRelationL_nonneg N P hX hR
  have hF : Continuous (fun s ↦ calendarRelation P x r U s (W s)) :=
    (calendarRelation_continuous P hx hr hU).comp (continuous_id.prodMk hW)
  apply le_mul_exp_of_le_add_integral hL hW.norm (fun _ ↦ norm_nonneg _)
  intro t ht
  have hmono : (∫ s in (0 : ℝ)..t, ‖calendarRelation P x r U s (W s)‖) ≤
      ∫ s in (0 : ℝ)..t, calendarRelationL N P X R * ‖W s‖ + calendarRelationM P X R Ub := by
    apply intervalIntegral.integral_mono_on ht.1 (hF.norm.intervalIntegrable 0 t)
      ((continuous_const.mul hW.norm).add continuous_const |>.intervalIntegrable 0 t)
    intro s hs
    have hsH : s ∈ Icc 0 H := ⟨hs.1, hs.2.trans ht.2⟩
    exact calendarRelation_growth P x r U hX hR hUb (hxB s hsH) (hrB s hsH) (hUB s hsH) (W s)
  have hLI : IntervalIntegrable (fun s ↦ calendarRelationL N P X R * ‖W s‖) volume 0 t :=
    (continuous_const.mul hW.norm).intervalIntegrable 0 t
  rw [intervalIntegral.integral_add (f := fun s ↦ calendarRelationL N P X R * ‖W s‖)
    (g := fun _ ↦ calendarRelationM P X R Ub) hLI
    intervalIntegrable_const, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const] at hmono
  simp only [sub_zero, smul_eq_mul] at hmono
  calc
    ‖W t‖ = ‖W₀ + ∫ s in (0 : ℝ)..t, calendarRelation P x r U s (W s)‖ := congrArg norm (heq t ht)
    _ ≤ ‖W₀‖ + ‖∫ s in (0 : ℝ)..t, calendarRelation P x r U s (W s)‖ := norm_add_le _ _
    _ ≤ ‖W₀‖ + ∫ s in (0 : ℝ)..t, ‖calendarRelation P x r U s (W s)‖ :=
      add_le_add le_rfl (intervalIntegral.norm_integral_le_integral_norm ht.1)
    _ ≤ ‖W₀‖ + (calendarRelationL N P X R * (∫ s in (0 : ℝ)..t, ‖W s‖) +
        t * calendarRelationM P X R Ub) := add_le_add le_rfl hmono
    _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_right ht.2 hM]

/-- The full calendar equation carries the actual bank through an
arbitrary later ramp or gap. No reset or omitted prediction term enters. -/
theorem calendar_bank_increment (P : Parameters) {H a t : ℝ}
    (x r U : ℝ → Fin N → ℝ) (hx : Continuous x) (hr : Continuous r)
    (hU : Continuous U) (W : ℝ → RelationBank N) (hW : Continuous W) (W₀ : RelationBank N)
    (heq : ∀ t ∈ Icc 0 H, W t = W₀ + ∫ s in (0 : ℝ)..t, calendarRelation P x r U s (W s))
    (ha : a ∈ Icc 0 H) (ht : t ∈ Icc a H) :
    W t - W a = ∫ s in a..t, calendarRelation P x r U s (W s) := by
  have hc : Continuous (fun s ↦ calendarRelation P x r U s (W s)) :=
    (calendarRelation_continuous P hx hr hU).comp (continuous_id.prodMk hW)
  have hi := intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable 0 a (μ := volume)) (hc.intervalIntegrable a t (μ := volume))
  rw [heq t ⟨ha.1.trans ht.1, ht.2⟩, heq a ha, ← hi]
  abel

/-- Every finite transition has its full two-writer cost bounded by
duration times the complete drift bill. The box K can be the preceding
proved Grönwall bound; this lemma does not declare it a native certificate. -/
theorem calendar_transition_bound (P : Parameters) {H a t X R Ub K : ℝ}
    (hX : 0 ≤ X) (hR : 0 ≤ R) (hUb : 0 ≤ Ub)
    (x r U : ℝ → Fin N → ℝ) (hx : Continuous x) (hr : Continuous r)
    (hU : Continuous U) (W : ℝ → RelationBank N) (hW : Continuous W) (W₀ : RelationBank N)
    (hxB : ∀ s ∈ Icc a t, ∀ i, |x s i| ≤ X)
    (hrB : ∀ s ∈ Icc a t, ∀ i, |r s i| ≤ R)
    (hUB : ∀ s ∈ Icc a t, ∀ i, |U s i| ≤ Ub) (hWB : ∀ s ∈ Icc a t, ‖W s‖ ≤ K)
    (heq : ∀ t ∈ Icc 0 H, W t = W₀ + ∫ s in (0 : ℝ)..t, calendarRelation P x r U s (W s))
    (ha : a ∈ Icc 0 H) (ht : t ∈ Icc a H) :
    ‖W t - W a‖ ≤ (t - a) *
      (calendarRelationL N P X R * K + calendarRelationM P X R Ub) := by
  rw [calendar_bank_increment P x r U hx hr hU W hW W₀ heq ha ht]
  apply (intervalIntegral.norm_integral_le_integral_norm ht.1).trans
  have hF : Continuous (fun s ↦ calendarRelation P x r U s (W s)) :=
    (calendarRelation_continuous P hx hr hU).comp (continuous_id.prodMk hW)
  have hi : (∫ s in a..t, ‖calendarRelation P x r U s (W s)‖) ≤
      ∫ _ in a..t, calendarRelationL N P X R * K + calendarRelationM P X R Ub :=
    intervalIntegral.integral_mono_on ht.1 (hF.norm.intervalIntegrable a t)
    (intervalIntegrable_const (c := calendarRelationL N P X R * K + calendarRelationM P X R Ub))
    (fun s hs ↦ (calendarRelation_growth P x r U hX hR hUb
      (hxB s hs) (hrB s hs) (hUB s hs) (W s)).trans
        (add_le_add (mul_le_mul_of_nonneg_left (hWB s hs)
          (calendarRelationL_nonneg N P hX hR)) le_rfl))
  simpa only [intervalIntegral.integral_const, smul_eq_mul] using hi

end
end MindFormal.ConceptPreparation
