import MindFormal.Example.A705SupportPrograms.ReturnGaussian
import MindFormal.Example.ResponsiveSearch.QuarterMargin
import MindFormal.Example.ResponsiveSearch.Probability
import MindFormal.Run.A705SupportPrograms.BoxPath

set_option linter.style.header false
set_option linter.style.longLine false
set_option backward.isDefEq.respectTransparency false

/-! The deterministic reply's outcomes. The fixed reply at one quarter is useful
exactly when the actual first act is strictly before `t*`; on the coefficient box
a useful reply gives awareness by one and a competing reply excludes it. The
zero-driver reference acts exactly at `t*`, receives the competing reply and is
never aware. -/
namespace MindFormal.A705SupportPrograms.Return
noncomputable section
open Set MeasureTheory ResponsiveSearch
open scoped NNReal
attribute [local instance] Classical.propDecidable

variable {Ω : Type*} [MeasurableSpace Ω] (G : EquationGround Ω Coord) (hG : CompletedEquationGround G)

/-- The actual input, read from the actual first act. -/
theorem actual_input (χ : ℝ) (hχ : 0 < χ) (ω : Ω)
    (hgood : (expR G hG χ hχ).own.data.toPhysicalNoiseData.Good ω) {τ : ℝ} (hτ : τ < 1 / 4)
    (hev : ∀ H : ℝ≥0, τ ≤ H →
      ((((expR G hG χ hχ).supportHistory ω).native H false).search 0).event = some (τ, 1))
    (t : ℝ) (ht : 0 ≤ t) :
    ((expR G hG χ hχ).supportHistory ω).input t =
      presentation (if 1 / 4 ≤ t then (if τ < C.tstar then 1 else 2) else 0) := by
  let E := expR G hG χ hχ
  rw [physicalGlobal_input_eq (E.supportHistory ω) t.toNNReal t ⟨ht, Real.le_coe_toNNReal t⟩]
  unfold PhysicalWorld.input
  rw [max_eq_left ht]
  change (if E.own.data.toPhysicalNoiseData.Good ω then
    presentation (discontinuousSelect C.tstar t (actionPast t _)) else 0) = _
  rw [ite_eq_left hgood]
  by_cases hq : 1 / 4 ≤ t
  · have hτt : τ ≤ t.toNNReal := by rw [Real.coe_toNNReal _ ht]; linarith
    have hf : (((E.supportHistory ω).toFinite t.toNNReal).coupledHistory false).val.val 0 = (τ, Sum.inl 1) := by
      rw [ResponsivePerturbation.history_slot, hev _ hτt]; rfl
    have hq' : (4 : ℝ)⁻¹ ≤ t := by norm_num at hq ⊢; exact hq
    have hlt : τ < t := by linarith
    unfold discontinuousSelect
    dsimp only [actionPast]
    simp only [hf]
    simp [hlt, hq']
  · have hq' : ¬ (4 : ℝ)⁻¹ ≤ t := by norm_num at hq ⊢; exact hq
    simp [discontinuousSelect, hq']

/-- The reference input: the competing reply from one quarter. -/
theorem reference_input (t : ℝ) (ht : 0 ≤ t) :
    (refRun C.a C.tstar).input t = presentation (if 1 / 4 ≤ t then 2 else 0) := by
  let R := refRun C.a C.tstar
  rw [physicalGlobal_input_eq R t.toNNReal t ⟨ht, Real.le_coe_toNNReal t⟩]
  unfold PhysicalWorld.input
  rw [max_eq_left ht]
  change presentation (discontinuousSelect C.tstar t (actionPast t _)) = _
  by_cases hq : 1 / 4 ≤ t
  · have h1 := tstar_lt
    have hτt : C.tstar ≤ t.toNNReal := by rw [Real.coe_toNNReal _ ht]; linarith
    have hf : ((R.toFinite t.toNNReal).coupledHistory false).val.val 0 = (C.tstar, Sum.inl 1) := by
      rw [ResponsivePerturbation.history_slot, ref_first_act _ hτt]; rfl
    have hq' : (4 : ℝ)⁻¹ ≤ t := by norm_num at hq ⊢; exact hq
    have hlt : C.tstar < t := by linarith
    unfold discontinuousSelect
    dsimp only [actionPast]
    simp only [hf]
    simp [hlt, hq']
  · have hq' : ¬ (4 : ℝ)⁻¹ ≤ t := by norm_num at hq ⊢; exact hq
    simp [discontinuousSelect, hq']

/-- The zero-driver reference is never aware through one. -/
theorem reference_miss : ∀ t ∈ Icc (0 : ℝ) 1, mindActivity ((refRun C.a C.tstar).state t) 0 ≤ 24 / 1000 := by
  let R := refRun C.a C.tstar
  have hb := reference_box C.a (3 / 10) (by norm_num) (discontinuousSelect C.tstar)
    (discontinuousSelect_measurable C.tstar)
  have hn : ∀ t ∈ Icc (0 : ℝ) 1, ∀ c, |R.driver t.toNNReal c| ≤ 1 / 1000 := by
    intros
    norm_num [R, refRun, referenceData]
  have hu (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : R.input t ∈ inputRange := by
    rw [reference_input t ht.1]; exact presentation_mem _
  intro t ht
  apply no_hit_prefix R (3 / 10) (physicalGlobal_state_zero R) hn t ht
  intro s hs
  have hs1 : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1, hs.2.trans ht.2⟩
  obtain ⟨hx, hr, hW, _⟩ := box_coefficients (3 / 10) _ (hb s hs1)
  have h0 : R.input s 0 = 0 := by
    by_cases hq : 1 / 4 ≤ s
    · rw [reference_input s hs1.1, ite_eq_left hq]; simp [presentation]
    · rw [reference_input s hs1.1, ite_eq_right hq]; simp [presentation]
  have hh := zero_target 1 C.a _ hx hr hW _ _ (hu s hs1) (R.pulse_mem s) 0 h0
  convert hh using 1
  norm_num [PhysicalGlobalData.target, R, refRun, referenceData, mind, EquationInstance.drift,
    RationalMind.toInstance, data]

/-- On the coefficient box, the deterministic reply decides awareness by one from
whether the actual first act precedes `t*`. -/
theorem actual_outcome (χ : ℝ) (hχ : 0 < χ) (ω : Ω)
    (hgood : (expR G hG χ hχ).own.data.toPhysicalNoiseData.Good ω) {τ : ℝ} (hτ : τ < 1 / 4)
    (hev : ∀ H : ℝ≥0, τ ≤ H →
      ((((expR G hG χ hχ).supportHistory ω).native H false).search 0).event = some (τ, 1))
    (hb : ∀ t ∈ Icc (0 : ℝ) 1, InCorridorBox (start (3 / 10)).val 1 1 (9 / 1000) (4 / 5)
      (((expR G hG χ hχ).supportHistory ω).state t))
    (hn : ∀ t ∈ Icc (0 : ℝ) 1, ∀ c, |((expR G hG χ hχ).supportHistory ω).driver t.toNNReal c| ≤ 1 / 1000) :
    (τ < C.tstar → 30 / 100 < mindActivity (((expR G hG χ hχ).supportHistory ω).state 1) 0) ∧
    (C.tstar ≤ τ → ∀ t ∈ Icc (0 : ℝ) 1, mindActivity (((expR G hG χ hχ).supportHistory ω).state t) 0 ≤ 24 / 1000) := by
  let R := (expR G hG χ hχ).supportHistory ω
  have hdata : R.data = (mind χ C.a).drift := rfl
  have hi (t : ℝ) (ht : 0 ≤ t) := actual_input G hG χ hχ ω hgood hτ hev t ht
  have hu (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : R.input t ∈ inputRange := by
    rw [hi t ht.1]; exact presentation_mem _
  refine ⟨fun hlt ↦ ?_, fun hge ↦ ?_⟩
  · apply quarter_hit_of_input R χ C.a hdata hn (3 / 10) hb hu
    intro t ht
    rw [hi t (by linarith [ht.1]), ite_eq_left ht.1, ite_eq_left hlt]
    simp [presentation]
  · intro t ht
    apply no_hit_prefix R (3 / 10) (actual_start χ hχ C.a (3 / 10) G hG _ ω) hn t ht
    intro s hs
    have hs1 : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1, hs.2.trans ht.2⟩
    obtain ⟨hx, hr, hW, _⟩ := box_coefficients (3 / 10) _ (hb s hs1)
    have h0 : R.input s 0 = 0 := by
      have : ¬ τ < C.tstar := not_lt.mpr hge
      by_cases hq : 1 / 4 ≤ s
      · rw [hi s hs1.1, ite_eq_left hq, ite_eq_right this]; simp [presentation]
      · rw [hi s hs1.1, ite_eq_right hq]; simp [presentation]
    have hh := zero_target χ C.a _ hx hr hW _ _ (hu s hs1) (R.pulse_mem s) 0 h0
    simpa only [PhysicalGlobalData.target, hdata, mind, EquationInstance.drift,
      RationalMind.toInstance, data, Rat.cast_one, Rat.cast_div, Rat.cast_ofNat] using hh

/-- The same outcome as membership of the awareness event. -/
theorem hit_iff_early (χ : ℝ) (hχ : 0 < χ) (ω : Ω)
    (hgood : (expR G hG χ hχ).own.data.toPhysicalNoiseData.Good ω) {τ : ℝ} (hτ : τ < 1 / 4)
    (hev : ∀ H : ℝ≥0, τ ≤ H →
      ((((expR G hG χ hχ).supportHistory ω).native H false).search 0).event = some (τ, 1))
    (hb : ∀ t ∈ Icc (0 : ℝ) 1, InCorridorBox (start (3 / 10)).val 1 1 (9 / 1000) (4 / 5)
      (((expR G hG χ hχ).supportHistory ω).state t))
    (hn : ∀ t ∈ Icc (0 : ℝ) 1, ∀ c, |((expR G hG χ hχ).supportHistory ω).driver t.toNNReal c| ≤ 1 / 1000) :
    ω ∈ hit (expR G hG χ hχ) ↔ τ < C.tstar := by
  obtain ⟨h1, h2⟩ := actual_outcome G hG χ hχ ω hgood hτ hev hb hn
  rw [hit_iff]
  constructor
  · rintro ⟨t, ht, hx⟩
    by_contra hge
    have := h2 (not_lt.mp hge) t ht
    linarith
  · intro hlt
    exact ⟨1, ⟨by norm_num, le_rfl⟩, by linarith [h1 hlt]⟩

end
end MindFormal.A705SupportPrograms.Return
