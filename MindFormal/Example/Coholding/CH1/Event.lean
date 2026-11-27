import MindFormal.Example.Coholding.CH1.Budget
set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false

/-! Own-noise comparison of the two fully specified native CH1 runs.
The event retains all original drivers and uses no independence between
the two conditions. No native schedule or successful behavior is input. -/
namespace MindFormal.CoholdingCH1
noncomputable section
open Set MeasureTheory
open scoped BigOperators NNReal
attribute [local instance] Classical.decEq Classical.propDecidable
variable {Ω : Type*} [MeasurableSpace Ω]

abbrev run (joint : Bool) (e : ℝ) (he : 0 < e) (G : EquationGround Ω Sources)
    (hG : CompletedEquationGround G) :=
  experiment joint epsilon epsilon_positive epsilon_admissible e he G hG

theorem own_reference_event (joint : Bool) (e : ℝ) (he : 0 < e)
    (G : EquationGround Ω Sources) (hG : CompletedEquationGround G) :
    ∃ good : Set Ω, MeasurableSet good ∧
      1-min 1 (36*Real.exp (-(noiseAllowance^2/(2*e^2*finiteHorizon)))) ≤ G.μ.real good ∧
      ∀ ω ∈ good, (run joint e he G hG).own.data.toPhysicalNoiseData.Good ω ∧
        (∀ t : HorizonTime (finiteHorizon:ℝ),
          ‖((run joint e he G hG).supportHistory ω).state t-(reference joint).path t‖ ≤ errorCap) ∧
        ∀ t : ℝ≥0, t ≤ finiteHorizon → ∀ c,
          |((run joint e he G hG).supportHistory ω).driver t c| < noiseAllowance := by
  let E := run joint e he G hG
  let stream : Set Ω := {ω | E.own.data.toPhysicalNoiseData.Good ω}
  obtain ⟨good,hm,_hs,hp,hgood⟩ := E.residual_reference_event finiteHorizon le_rfl
    (fun _ ↦ reference joint) stream allowances (rowLoading e)
      (fun _ _ ↦ 2*(10:ℝ)^25*(epsilon:ℝ)^2)
      (d0 := 0) (L := (10:ℝ)^25) (delta := mismatchBudget) (clearance := 1/5)
      (fun _ ↦ allowance_positive)
      (stream_measurable joint epsilon epsilon_positive epsilon_admissible e he G hG)
      (failure := 0) (by
        change 1-0 ≤ G.μ.real {ω | (run joint e he G hG).own.data.toPhysicalNoiseData.Good ω}
        rw [stream_mass joint epsilon epsilon_positive epsilon_admissible e he G hG]
        norm_num)
      (by intro ω _; change ‖(start joint epsilon).val-(start joint epsilon).val‖ ≤ 0; simp)
      (by norm_num) (by positivity) (by unfold mismatchBudget; positivity)
      (by intro _ _; exact intervalIntegrable_const)
      (by
        intro _ _ t
        rw [intervalIntegral.integral_const]
        change ((t:ℝ)-0)*(2*(10:ℝ)^25*(epsilon:ℝ)^2) ≤ mismatchBudget
        unfold mismatchBudget
        nlinarith [mul_le_mul_of_nonneg_right t.property.2
          (show 0 ≤ 2*(10:ℝ)^25*(epsilon:ℝ)^2 by positivity)])
      (by intro ω hω t z hz hclose; exact native_local_residual joint e he G hG ω hω t z hz hclose)
      (by
        intro ω _ t z _ _ c
        change (∑ j, (mind joint epsilon epsilon_positive epsilon_admissible e).amplitude
          (z,(E.supportHistory ω).input t,(E.supportHistory ω).pulse t) c j ^ 2) ≤ rowLoading e c ^ 2
        rw [squared_row]
        rcases c with ij | (i | (iba | il)) <;> simp [rowLoading])
      transfer_error_bound.2.2
  rw [zero_add,row_price e he] at hp
  refine ⟨good,hm,hp,fun ω hω ↦ ?_⟩
  have hh := hgood ω hω
  exact ⟨hh.1,fun t ↦ (hh.2.1 t).1.trans transfer_error_bound.1,hh.2.2⟩

theorem paired_reference_event {ζ : ℝ} (hζ : 0 < ζ) (hζ1 : ζ < 1)
    (G : EquationGround Ω Sources) (hG : CompletedEquationGround G) :
    ∃ good : Set Ω, MeasurableSet good ∧ 1-ζ ≤ G.μ.real good ∧
      ∀ ω ∈ good, ∀ joint,
        (run joint (noiseSize ζ) (noise_size_positive hζ hζ1) G hG).own.data.toPhysicalNoiseData.Good ω ∧
        (∀ t : HorizonTime (finiteHorizon:ℝ),
          ‖((run joint (noiseSize ζ) (noise_size_positive hζ hζ1) G hG).supportHistory ω).state t-
            (reference joint).path t‖ ≤ errorCap) ∧
        ∀ t : ℝ≥0, t ≤ finiteHorizon → ∀ c,
          |((run joint (noiseSize ζ) (noise_size_positive hζ hζ1) G hG).supportHistory ω).driver t c| <
            noiseAllowance := by
  have : IsProbabilityMeasure G.μ := G.probability
  obtain ⟨a,ha,hpa,hga⟩ := own_reference_event false (noiseSize ζ) (noise_size_positive hζ hζ1) G hG
  obtain ⟨b,hb,hpb,hgb⟩ := own_reference_event true (noiseSize ζ) (noise_size_positive hζ hζ1) G hG
  have hcal := paired_calibration hζ hζ1
  have hprice : 36*Real.exp (-(noiseAllowance^2/(2*(noiseSize ζ)^2*finiteHorizon))) = ζ/2 := by linarith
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
end MindFormal.CoholdingCH1
