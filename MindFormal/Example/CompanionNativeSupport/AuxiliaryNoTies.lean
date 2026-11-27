import MindFormal.Example.CompanionNativeSupport.PrivateValue
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.CompanionNativeSupport.ReleaseDeadline
noncomputable section
open Set MeasureTheory ProbabilityTheory A695LearningValue A773ChangeOfMeasure A699Shared
open AccessibleOutcome A705SupportPrograms DeterministicBrownianShift.Joint
open scoped NNReal ENNReal

def auxHit (race : Bool) (c : CouplingParameter)
    (w : SourcePathBank horizon (Bool × Coord)) : ℝ≥0∞ :=
  compactFirstHit horizon.coe_nonneg (raceBar race) (auxScore race (coupledNoisyPaths c w))

theorem auxHit_measurable (race : Bool) (c : CouplingParameter) :
    Measurable (auxHit race c) :=
  (compactFirstHit_measurable _ _).comp
    ((auxScore_measurable race).comp (coupledNoisyPaths_continuous c).measurable)

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The private positive-value innovation separates the two action
first-hit times at every interior coupling, before any good-event restriction. -/
theorem auxiliary_action_no_ties (G : EquationGround Ω (Bool × Coord))
    (c : CouplingParameter) (hc : -1 < c.val ∧ c.val < 1) :
    G.μ {ω | auxHit false identicalParameter (sourcePaths (groundBrownian G) horizon ω) =
      auxHit false c (sourcePaths (groundBrownian G) horizon ω) ∧
      auxHit false identicalParameter
        (sourcePaths (groundBrownian G) horizon ω) ≤ horizon} = 0 := by
  let := G.probability
  let hB := groundBrownian G
  let hV := one_source_ground hB privateValue
  let R : Ω → OtherPaths := fun ω ↦ complementPaths (sourcePaths hB horizon ω)
  let g : OtherPaths → C(HorizonTime (horizon : ℝ), ℝ) :=
    fun w ↦ auxScore false (coupledNoisyPaths identicalParameter (fillComplement w))
  let f : OtherPaths → C(HorizonTime (horizon : ℝ), ℝ) :=
    fun w ↦ auxScore false (coupledNoisyPaths c (fillComplement w))
  have hmR : Measurable R := complementPaths_measurable.comp (sourcePaths_measurable hB horizon)
  have hmg : Measurable g := (auxScore_measurable false).comp
    ((coupledNoisyPaths_continuous identicalParameter).measurable.comp fillComplement_measurable)
  have hmf : Measurable f := (auxScore_measurable false).comp
    ((coupledNoisyPaths_continuous c).measurable.comp fillComplement_measurable)
  have hp := one_source_paths hB privateValue horizon
  have hind : IndepFun R (fun ω ↦ sourcePaths hV horizon ω ()) G.μ :=
    (other_source_independent hB horizon privateValue).congr Filter.EventuallyEq.rfl hp.symm
  have hpos : 0 < Shared.amplitude * couplingSine c :=
    mul_pos (by norm_num [Shared.amplitude]) (couplingSine_pos c hc)
  have hz := independent_affine_hits hV horizon R hmR hind g f hmg hmf
    (raceBar false) (fun w ↦ by rw [auxScore_initial]; norm_num [raceBar])
    (fun w ↦ by rw [auxScore_initial]; norm_num [raceBar]) hpos
  apply (measure_congr ?_).trans hz
  filter_upwards [hp] with ω hp
  have hg : auxScore false (coupledNoisyPaths identicalParameter (sourcePaths hB horizon ω)) =
      g (R ω) := aux_action_first_private _
  have hf : auxScore false (coupledNoisyPaths c (sourcePaths hB horizon ω)) =
      f (R ω) + loadedCompactPath (Shared.amplitude * couplingSine c) horizon
        (sourcePaths hV horizon ω ()) := by
    rw [hp]
    exact aux_action_private c _
  simp only [auxHit,hg,hf]

theorem loaded_linear (c s : ℝ) (v w : C(Icc (0 : ℝ≥0) horizon, ℝ)) :
    loadedCompactPath Shared.amplitude horizon (c • v+s • w) =
      loadedCompactPath (Shared.amplitude*c) horizon v +
        loadedCompactPath (Shared.amplitude*s) horizon w := by
  ext t
  simp only [loadedCompactPath,ContinuousMap.coe_mk,ContinuousMap.add_apply,
    ContinuousMap.smul_apply,smul_eq_mul]
  ring

/-- The two reflected activity clocks cannot share their first positive
threshold hit, using their actual independent private activity innovations. -/
theorem auxiliary_focus_no_ties (G : EquationGround Ω (Bool × Coord))
    (c : CouplingParameter) (hc : -1 < c.val ∧ c.val < 1) :
    G.μ {ω | auxHit true identicalParameter (sourcePaths (groundBrownian G) horizon ω) =
      auxHit true c (sourcePaths (groundBrownian G) horizon ω) ∧
      auxHit true identicalParameter (sourcePaths (groundBrownian G) horizon ω) ≤ horizon} = 0 := by
  let := G.probability
  let hB := groundBrownian G
  let f : Bool → Bool × Coord := fun b ↦ (b,noisyIndex activityRow)
  have hf : Function.Injective f := fun _ _ h ↦ congrArg Prod.fst h
  let hW := subsource_ground hB f hf
  have hp := subsource_paths hB f hf horizon
  have hz := polar_pair hW (ν := (100 : ℝ≥0)) (by norm_num) horizon
    (G₁ := Shared.amplitude) (G₂ := Shared.amplitude * couplingSine c)
    (mul_pos (by norm_num [Shared.amplitude]) (couplingSine_pos c hc))
    (Shared.amplitude*c.val) (x₁ := 0) (x₂ := 0) (α := 1/5)
    le_rfl le_rfl (by norm_num) (by norm_num)
  apply (measure_congr ?_).trans hz
  filter_upwards [hp] with ω hp
  have hbase : coupledNoisyPaths identicalParameter (sourcePaths hB horizon ω) activityRow =
      sourcePaths hW horizon ω true := by
    rw [hp]
    simp [coupledNoisyPaths,identicalParameter,couplingSine,f]
  have hsecond : coupledNoisyPaths c (sourcePaths hB horizon ω) activityRow =
      c.val • sourcePaths hW horizon ω true + couplingSine c • sourcePaths hW horizon ω false := by
    rw [hp]
    rfl
  simp only [auxHit,auxScore,ite_true,auxActivity,raceBar,hbase,hsecond,loaded_linear]

theorem auxiliary_no_ties (G : EquationGround Ω (Bool × Coord))
    (c : CouplingParameter) (hc : -1 < c.val ∧ c.val < 1) (race : Bool) :
    G.μ {ω | auxHit race identicalParameter (sourcePaths (groundBrownian G) horizon ω) =
      auxHit race c (sourcePaths (groundBrownian G) horizon ω) ∧
      auxHit race identicalParameter (sourcePaths (groundBrownian G) horizon ω) ≤ horizon} = 0 := by
  cases race
  · exact auxiliary_action_no_ties G c hc
  · exact auxiliary_focus_no_ties G c hc

end
end MindFormal.CompanionNativeSupport.ReleaseDeadline
