import MindFormal.Example.Coholding.CH1.Family
set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false

/-! The independent additive subclass used for CH1.14 has eighteen
original scalar innovations in each comparison. Independence across the
two comparisons is an explicit choice within the source's allowed joint
ground, and supplies a joint open tube for the two different controls. -/
namespace MindFormal.CoholdingCH1.Controls
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal
variable {Ω : Type*} [MeasurableSpace Ω]

abbrev PairSources := Bool × Sources

def arm (G : EquationGround Ω PairSources) (joint : Bool) : EquationGround Ω Sources where
  μ := G.μ
  probability := G.probability
  filtration := G.filtration
  brownian := fun j ↦ G.brownian (joint,j)
  isBrownian := fun j ↦ G.isBrownian (joint,j)
  adapted := fun j ↦ G.adapted (joint,j)
  joint_independent := G.joint_independent.precomp (fun _ _ h ↦ (Prod.mk.inj h).2)
  future_independent := by
    intro s
    apply (Indep_iff _ _ _).mpr
    intro a b ha hb
    apply (Indep_iff _ _ _).mp (G.future_independent s) a b ha
    rcases hb with ⟨v,hv,rfl⟩
    let select : (PairSources × ℝ≥0 → ℝ) → (Sources × ℝ≥0 → ℝ) :=
      fun f p ↦ f ((joint,p.1),p.2)
    have hm : Measurable select := Measurable.of_eval fun p ↦ measurable_pi_apply _
    exact ⟨select ⁻¹' v,hv.preimage hm,rfl⟩

theorem completed (G : EquationGround Ω PairSources) (hG : CompletedEquationGround G)
    (joint : Bool) : CompletedEquationGround (arm G joint) := hG

theorem pair_source_count : Fintype.card PairSources = 36 := by decide +kernel

abbrev pairedRun (e : ℝ) (he : 0 < e) (G : EquationGround Ω PairSources)
    (hG : CompletedEquationGround G) (joint : Bool) :=
  run joint e he (arm G joint) (completed G hG joint)

theorem crossing_reference_event {ζ : ℝ} (hζ : 0 < ζ) (hζ1 : ζ < 1)
    (G : EquationGround Ω PairSources) (hG : CompletedEquationGround G) :
    ∃ good : Set Ω, MeasurableSet good ∧ 1-ζ ≤ G.μ.real good ∧
      ∀ ω ∈ good, ∀ joint,
        (pairedRun (noiseSize ζ) (noise_size_positive hζ hζ1) G hG joint).own.data.toPhysicalNoiseData.Good ω ∧
        ∀ t : HorizonTime (finiteHorizon:ℝ),
          ‖((pairedRun (noiseSize ζ) (noise_size_positive hζ hζ1) G hG joint).supportHistory ω).state t-
            (reference joint).path t‖ ≤ errorCap := by
  have : IsProbabilityMeasure G.μ := G.probability
  obtain ⟨a,ha,hpa,hga⟩ := own_reference_event false (noiseSize ζ)
    (noise_size_positive hζ hζ1) (arm G false) (completed G hG false)
  obtain ⟨b,hb,hpb,hgb⟩ := own_reference_event true (noiseSize ζ)
    (noise_size_positive hζ hζ1) (arm G true) (completed G hG true)
  have hcal := paired_calibration hζ hζ1
  have hprice : 36*Real.exp (-(noiseAllowance^2/(2*(noiseSize ζ)^2*finiteHorizon))) = ζ/2 := by linarith
  change 1-min 1 _ ≤ G.μ.real a at hpa
  change 1-min 1 _ ≤ G.μ.real b at hpb
  rw [hprice,min_eq_right (by linarith : ζ/2 ≤ 1)] at hpa hpb
  refine ⟨a∩b,ha.inter hb,?_,?_⟩
  · have hi := measureReal_union_add_inter (μ := G.μ) (s := a) hb
    have hu : G.μ.real (a∪b) ≤ 1 := measureReal_le_one
    linarith
  · intro ω hω joint
    cases joint
    · exact ⟨(hga ω hω.1).1,(hga ω hω.1).2.1⟩
    · exact ⟨(hgb ω hω.2).1,(hgb ω hω.2).2.1⟩

end
end MindFormal.CoholdingCH1.Controls
