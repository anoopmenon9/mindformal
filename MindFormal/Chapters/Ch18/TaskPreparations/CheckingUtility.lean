import MindFormal.Chapters.Ch18.TaskPreparations.CheckingReports
import MindFormal.Example.TaskPreparations.ReturnSemantics
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

/-! MT18.3's utility scale is the signed integrated extra primary delivery
on the actual ten-unit post-act window. The two baseline deliveries cancel. -/
namespace MindFormal.TaskPreparations
noncomputable section
open Set MeasureTheory
open scoped NNReal

variable {Ω : Type*} [MeasurableSpace Ω]
variable (strength : ℚ) (G : EquationGround Ω (Coord 8)) (hG : CompletedEquationGround G)
  (χ : Ω → ℝ) (hχ : ∀ ω, χ ω ∈ Icc (0 : ℝ) (1 / 7))
  (hF0 : Measurable[G.filtration 0] χ)

theorem checking_return_input (ω : Ω)
    (hgood : (checkingExperiment strength G hG χ hχ hF0).own.data.toPhysicalNoiseData.Good ω)
    (t : ℝ) (i : Fin 8)
    (he : (checkingExperiment strength G hG χ hχ hF0).supportRecord 10 false 0 ω =
      (t, Sum.inl i)) (u : ℝ) (hu : u ∈ Ioo t (t + 10)) :
    ((checkingExperiment strength G hG χ hχ hF0).supportHistory ω).input u =
      fun j ↦ checkingReceived (χ ω) j + bonus 6 checkingCode (Sum.inl i) j := by
  let E := checkingExperiment strength G hG χ hχ hF0
  have hev := (E.support_record_event_iff 10 false 0 ω t i).mp he
  have ht0 : 0 ≤ t := by
    simpa using native_event_time_lower ((E.supportHistory ω).native 10 false) 0 t i hev
  have hu0 : 0 ≤ u := ht0.trans hu.1.le
  have hp := actual_return_mark E ω 10 0 t i he 10 u (by change (10 : ℝ) ≤ 20; norm_num) hu
  have hinput := constructed_input_formula E.own.data.toPhysicalNoiseData u.toNNReal ω
  rw [ite_eq_left hgood] at hinput
  let h := (((E.supportHistory ω).toFinite u.toNNReal).coupledHistory false).val
  change (E.supportHistory ω).input u.toNNReal = strictPastInput E.world.world u.toNNReal h ω
    at hinput
  have hinput' : (E.supportHistory ω).input u = strictPastInput E.world.world u h ω := by
    simpa only [Real.coe_toNNReal u hu0] using hinput
  rw [hinput', checking_world_eq]
  change returned 6 (checkingReceived (χ ω)) 10 checkingCode u (actionPast u h) = _
  unfold returned
  rw [hp]

theorem checking_return_utility (ω : Ω)
    (hgood : (checkingExperiment strength G hG χ hχ hF0).own.data.toPhysicalNoiseData.Good ω)
    (t : ℝ) (i : Fin 8)
    (he : (checkingExperiment strength G hG χ hχ hF0).supportRecord 10 false 0 ω =
      (t, Sum.inl i)) :
    (∫ u in Ioo t (t + 10),
      (((((checkingExperiment strength G hG χ hχ hF0).supportHistory ω).input u 6 - tiny) / tiny -
        ((((checkingExperiment strength G hG χ hχ hF0).supportHistory ω).input u 7 - tiny / 2) /
          tiny)) / (10 * tiny))) = 2 * checkingCode i - 3 := by
  have heq : (∫ u in Ioo t (t + 10),
      (((((checkingExperiment strength G hG χ hχ hF0).supportHistory ω).input u 6 - tiny) / tiny -
        ((((checkingExperiment strength G hG χ hχ hF0).supportHistory ω).input u 7 - tiny / 2) /
          tiny)) / (10 * tiny))) =
      ∫ _ in Ioo t (t + 10), (2 * checkingCode i - 3) / 10 := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    rw [checking_return_input strength G hG χ hχ hF0 ω hgood t i he u hu]
    norm_num [checkingReceived, bonus, plus, minus]
    field_simp [ne_of_gt tiny_pos]
    ring
  rw [heq, integral_const]
  simp only [Measure.real, Measure.restrict_apply_univ, smul_eq_mul]
  change volume.real (Ioo t (t + 10)) * ((2 * checkingCode i - 3) / 10) = _
  rw [Real.volume_real_Ioo_of_le (by linarith)]
  ring

/-- The menu is realized by the existing returned-input process almost surely,
for every native first answer and its full post-act outcome window. -/
theorem checking_realized_utility :
    let E := checkingExperiment strength G hG χ hχ hF0
    ∀ᵐ ω ∂G.μ, ∀ t i, E.supportRecord 10 false 0 ω = (t, Sum.inl i) →
      (∫ u in Ioo t (t + 10),
        ((((E.supportHistory ω).input u 6 - tiny) / tiny -
          ((E.supportHistory ω).input u 7 - tiny / 2) / tiny) / (10 * tiny))) =
        2 * checkingCode i - 3 := by
  let E := checkingExperiment strength G hG χ hχ hF0
  filter_upwards [physicalBrownian_good_ae E.own.data.toPhysicalNoiseData] with ω hω
  exact fun t i he ↦ checking_return_utility strength G hG χ hχ hF0 ω hω t i he

theorem checking_utility_menu :
    (2 * checkingCode 3 - 3 = 0) ∧ (2 * checkingCode 4 - 3 = 1) ∧
      FourReads.maximizers ({3, 4} : Finset (Fin 8)) (fun i ↦ 2 * checkingCode i - 3) = {4} := by
  norm_num [checkingCode, FourReads.maximizers]
  ext i
  fin_cases i <;> norm_num [checkingCode]

end
end MindFormal.TaskPreparations
