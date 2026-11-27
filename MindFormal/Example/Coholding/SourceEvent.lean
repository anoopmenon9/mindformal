import MindFormal.Example.Coholding.SourceBudget
set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false

/-! L85: apply the arbitrary-forcing first-exit theorem to the source's
constructed own-noise runs. Their original drivers and every full-state
coordinate remain in the conclusion; the two-arm intersection uses no independence. -/
namespace MindFormal.CoholdingSource
noncomputable section
open Set MeasureTheory
open scoped BigOperators NNReal
attribute [local instance] Classical.decEq Classical.propDecidable
variable {Ω : Type*} [MeasurableSpace Ω]

theorem own_reference_event (joint : Bool) (e : ℝ) (he : 0 < e)
    (G : EquationGround Ω Sources) (hG : CompletedEquationGround G) :
    ∃ good : Set Ω, MeasurableSet good ∧
      1-min 1 (30*Real.exp (-(noiseAllowance^2/(2*e^2*shortHorizon)))) ≤ G.μ.real good ∧
      ∀ ω ∈ good, (experiment joint e he G hG).own.data.toPhysicalNoiseData.Good ω ∧
        (∀ t : HorizonTime (shortHorizon : ℝ),
          ‖((experiment joint e he G hG).supportHistory ω).state t-
            (reference joint epsilon epsilon_positive.le epsilon_small).path t‖ ≤ errorCap) ∧
        ∀ t : ℝ≥0, t ≤ shortHorizon → ∀ c,
          |((experiment joint e he G hG).supportHistory ω).driver t c| < noiseAllowance := by
  let E := experiment joint e he G hG
  let stream : Set Ω := {ω | E.own.data.toPhysicalNoiseData.Good ω}
  obtain ⟨good,hm,_hs,hp,hgood⟩ := E.residual_reference_event shortHorizon le_rfl
    (fun _ ↦ reference joint epsilon epsilon_positive.le epsilon_small) stream allowances
      (rowLoading e) (fun _ _ ↦ 1000000*(epsilon : ℝ)^2)
      (d0 := 0) (L := 1000000) (delta := mismatchBudget) (clearance := 1/5)
      (fun _ ↦ allowance_positive) (stream_measurable joint e he G hG)
      (failure := 0) (by
        change 1-0 ≤ G.μ.real {ω | (experiment joint e he G hG).own.data.toPhysicalNoiseData.Good ω}
        rw [stream_mass joint e he G hG]
        norm_num)
      (by intro ω _; change ‖(start joint epsilon).val-(start joint epsilon).val‖ ≤ 0; simp)
      (by norm_num) (by norm_num) (by unfold mismatchBudget; positivity)
      (by intro _ _; exact intervalIntegrable_const)
      (by
        intro _ _ t
        rw [intervalIntegral.integral_const]
        change ((t : ℝ)-0)*(1000000*(epsilon : ℝ)^2) ≤ mismatchBudget
        unfold mismatchBudget
        nlinarith [mul_le_mul_of_nonneg_right t.property.2
          (show 0 ≤ 1000000*(epsilon : ℝ)^2 by positivity)])
      (by
        intro ω hω t z hz hclose
        rw [actual_input joint e he G hG ω hω t t.property.1]
        apply local_complete_residual joint e _ _ t z hz hclose
        intro i
        rcases (show ((E.supportHistory ω).pulse t i = 0 ∨ (E.supportHistory ω).pulse t i = 1) by
          simpa using (E.supportHistory ω).pulse_mem t i) with hi | hi <;> simp [hi])
      (by
        intro _ _ _ _ _ _ c
        exact (squared_row joint e _ c).le)
      transfer_error_bound.2.2
  rw [zero_add,row_price e he] at hp
  refine ⟨good,hm,hp,fun ω hω ↦ ?_⟩
  have hh := hgood ω hω
  exact ⟨hh.1,fun t ↦ (hh.2.1 t).1.trans transfer_error_bound.1,hh.2.2⟩

/-- A single measurable event for both constructed arms has probability
at least 1-zeta. The two row sums are added without an independence premise. -/
theorem paired_reference_event {ζ : ℝ} (hζ : 0 < ζ) (hζ1 : ζ < 1)
    (G : EquationGround Ω Sources) (hG : CompletedEquationGround G) :
    ∃ good : Set Ω, MeasurableSet good ∧ 1-ζ ≤ G.μ.real good ∧
      ∀ ω ∈ good, ∀ joint,
        (experiment joint (noiseSize ζ) (noise_size_positive hζ hζ1) G hG).own.data.toPhysicalNoiseData.Good ω ∧
        (∀ t : HorizonTime (shortHorizon : ℝ),
          ‖((experiment joint (noiseSize ζ) (noise_size_positive hζ hζ1) G hG).supportHistory ω).state t-
            (reference joint epsilon epsilon_positive.le epsilon_small).path t‖ ≤ errorCap) ∧
        ∀ t : ℝ≥0, t ≤ shortHorizon → ∀ c,
          |((experiment joint (noiseSize ζ) (noise_size_positive hζ hζ1) G hG).supportHistory ω).driver t c| <
            noiseAllowance := by
  have : IsProbabilityMeasure G.μ := G.probability
  obtain ⟨a,ha,hpa,hga⟩ := own_reference_event false (noiseSize ζ) (noise_size_positive hζ hζ1) G hG
  obtain ⟨b,hb,hpb,hgb⟩ := own_reference_event true (noiseSize ζ) (noise_size_positive hζ hζ1) G hG
  have hcal := paired_calibration hζ hζ1
  have hprice : 30*Real.exp (-(noiseAllowance^2/(2*(noiseSize ζ)^2*shortHorizon))) = ζ/2 := by
    linarith
  rw [hprice,min_eq_right (by linarith : ζ/2 ≤ 1)] at hpa hpb
  refine ⟨a∩b,ha.inter hb,?_,?_⟩
  · have hi := measureReal_union_add_inter (μ := G.μ) (s := a) hb
    have hu : G.μ.real (a∪b) ≤ 1 := measureReal_le_one
    linarith
  · intro ω hω joint
    cases joint
    · exact hga ω hω.1
    · exact hgb ω hω.2

end
end MindFormal.CoholdingSource
