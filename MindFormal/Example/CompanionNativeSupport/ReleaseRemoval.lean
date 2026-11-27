import MindFormal.Example.CompanionNativeSupport.ReleaseLimit
import MindFormal.Run.CompanionNativeSupport.RemoveDrift
import MindFormal.Run.A695LearningValue.ProgressivePulse
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.CompanionNativeSupport.ReleaseDeadline
noncomputable section
open Set MeasureTheory ProbabilityTheory A695LearningValue A773ChangeOfMeasure
open AccessibleOutcome A705SupportPrograms
open DeterministicBrownianShift.Joint
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

abbrev NoiseRows := Noisy 6 2 Unit

def originalLoading : (NoiseRows → ℝ) ≃L[ℝ] (NoiseRows → ℝ) :=
  (LinearEquiv.smulOfNeZero ℝ (NoiseRows → ℝ) Shared.amplitude
    Shared.amplitude_pos.ne').toContinuousLinearEquiv

/-- The unused trace source columns are projected out, while every one
of the original 54 noisy coordinates and every D4 state is retained. -/
def originalNoisySystem : FinitePathSystem 6 2 Unit Unit NoiseRows where
  data := originalPathSystem.data
  regular := originalPathSystem.regular
  rate_nonneg := originalPathSystem.rate_nonneg
  start := originalPathSystem.start
  program := originalPathSystem.program
  pause := originalPathSystem.pause
  pause_pos := originalPathSystem.pause_pos
  reads := originalPathSystem.reads
  matrix c j := if c = noisyIndex j then Shared.amplitude else 0
  trace_zero := by intro i l j; cases j with
    | inl ij => simp [noisyIndex]
    | inr k => cases k <;> simp [noisyIndex]

theorem original_noisy_loading (z : NoiseRows → ℝ) (c : Coord) :
    ∑ j, originalNoisySystem.matrix c j * z j = fullLoading originalLoading z c := by
  rcases c with ij | (i | (iba | il))
  all_goals simp [originalNoisySystem,noisyIndex,fullLoading,noisyInclusion,originalLoading,
    LinearEquiv.smulOfNeZero]
  all_goals rfl

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The complete drift-removal control is read along the actual native
state and moving focus, with bounded coefficient arguments. -/
def singleControl (B : EquationGround Ω Coord) (hB : CompletedEquationGround B)
    (t : ℝ≥0) (ω : Ω) : NoiseRows → ℝ :=
  let R := (experiment B hB).supportHistory ω
  addControl originalNoisySystem.data originalLoading 600 5 cue (R.pulse t) (R.path t).val

def singleControlBound : ℝ≥0 :=
  addControlBound originalNoisySystem.data originalNoisySystem.regular originalLoading 600 5

theorem singleControl_bound (B : EquationGround Ω Coord) (hB : CompletedEquationGround B)
    (t : ℝ≥0) (ω : Ω) : ‖singleControl B hB t ω‖ ≤ singleControlBound :=
  addControlBound_spec originalNoisySystem.data originalNoisySystem.regular originalLoading
    600 5 cue _ _

theorem singleControl_progressive (B : EquationGround Ω Coord)
    (hB : CompletedEquationGround B) : Progressive B.filtration (singleControl B hB) :=
  addControl_progressive B.filtration originalNoisySystem.data originalNoisySystem.regular
    originalLoading 600 5 (fun _ ↦ cue) measurable_const _ _
    (physical_pulse_progressive (experiment B hB).own.data.toPhysicalNoiseData)
    (physical_state_progressive (experiment B hB).own.data.toPhysicalNoiseData)

/-- The two-copy control is expressed in the original independent source
banks. Its first loaded marginal is minus the first run's added drift;
its declared coupled marginal is minus the second run's added drift. -/
def pairControlMap (c : CouplingParameter) :
    ((NoiseRows → ℝ) × (NoiseRows → ℝ)) → (Bool × Coord → ℝ) := fun a p ↦
  if p.1 then -(noisyInclusion a.1) p.2 else
    (-(noisyInclusion a.2) p.2 + c.val * (noisyInclusion a.1) p.2) / couplingSine c

theorem pairControlMap_continuous (c : CouplingParameter) : Continuous (pairControlMap c) := by
  apply continuous_pi
  intro p
  unfold pairControlMap
  split_ifs <;> fun_prop

theorem pairControlMap_bound (c : CouplingParameter) (a b : NoiseRows → ℝ)
    (ha : ‖a‖ ≤ singleControlBound) (hb : ‖b‖ ≤ singleControlBound) :
    ‖pairControlMap c (a,b)‖ ≤
      max (singleControlBound : ℝ)
        ((singleControlBound + |c.val| * singleControlBound) / |couplingSine c|) := by
  have h0 := (inclusion_norm_le (Λ := Unit) a).trans ha
  have h1 := (inclusion_norm_le (Λ := Unit) b).trans hb
  apply (pi_norm_le_iff_of_nonneg (le_trans singleControlBound.coe_nonneg (le_max_left _ _))).mpr
  intro p
  simp only [pairControlMap,Real.norm_eq_abs]
  split_ifs
  · simpa only [abs_neg,Real.norm_eq_abs] using
      (norm_le_pi_norm (noisyInclusion (Λ := Unit) a) p.2).trans
        (h0.trans (le_max_left _ _))
  · rw [abs_div]
    have hba : |(noisyInclusion (Λ := Unit) a) p.2| ≤ singleControlBound :=
      (norm_le_pi_norm (noisyInclusion a) p.2).trans h0
    have hbb : |(noisyInclusion (Λ := Unit) b) p.2| ≤ singleControlBound :=
      (norm_le_pi_norm (noisyInclusion b) p.2).trans h1
    have hbc : |c.val * (noisyInclusion (Λ := Unit) a) p.2| ≤
        |c.val| * singleControlBound := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left hba (abs_nonneg _)
    have hnum := (abs_add_le (-(noisyInclusion (Λ := Unit) b) p.2)
      (c.val * (noisyInclusion (Λ := Unit) a) p.2)).trans
        (add_le_add (by simpa only [abs_neg] using hbb) hbc)
    exact (div_le_div_of_nonneg_right hnum (abs_nonneg _)).trans (le_max_right _ _)

def pairControl (G : EquationGround Ω (Bool × Coord)) (hG : CompletedEquationGround G)
    (c : CouplingParameter) (t : ℝ≥0) (ω : Ω) : Bool × Coord → ℝ :=
  pairControlMap c
    (singleControl (coupledGround G identicalParameter)
      (coupledGround_completed G hG identicalParameter) t ω,
      singleControl (coupledGround G c) (coupledGround_completed G hG c) t ω)

theorem pairControl_progressive (G : EquationGround Ω (Bool × Coord))
    (hG : CompletedEquationGround G) (c : CouplingParameter) :
    Progressive G.filtration (pairControl G hG c) := by
  intro H
  exact (pairControlMap_continuous c).comp_stronglyMeasurable
    ((singleControl_progressive (coupledGround G identicalParameter)
      (coupledGround_completed G hG identicalParameter) H).prodMk
      (singleControl_progressive (coupledGround G c) (coupledGround_completed G hG c) H))

def pairControlBound (c : CouplingParameter) : ℝ≥0 :=
  ⟨max (singleControlBound : ℝ)
    ((singleControlBound + |c.val| * singleControlBound) / |couplingSine c|),
    singleControlBound.coe_nonneg.trans (le_max_left _ _)⟩

theorem pairControl_bound (G : EquationGround Ω (Bool × Coord))
    (hG : CompletedEquationGround G) (c : CouplingParameter) (t : ℝ≥0) (ω : Ω) :
    ‖pairControl G hG c t ω‖ ≤ pairControlBound c :=
  pairControlMap_bound c _ _ (singleControl_bound _ _ _ _) (singleControl_bound _ _ _ _)

theorem couplingSine_pos (c : CouplingParameter) (hc : c.val ∈ Ioo (-1 : ℝ) 1) :
    0 < couplingSine c := by
  apply Real.sqrt_pos.mpr
  nlinarith [hc.1,hc.2]

theorem original_driver_noisy (B : EquationGround Ω Coord) (hB : CompletedEquationGround B) :
    ∀ᵐ ω ∂B.μ, ∀ t ≤ horizon,
      ((experiment B hB).supportHistory ω).driver t =
        fullLoading originalLoading (fun j ↦ B.brownian (noisyIndex j) t ω) := by
  filter_upwards [original_driver B hB] with ω hd t ht
  ext c
  rw [hd t ht c]
  rcases c with ij | (i | (iba | il))
  all_goals simp [originalPathSystem,Shared.constantNoise,A617PaperConsumers.Formation.loading,
    fullLoading,noisyInclusion,originalLoading,LinearEquiv.smulOfNeZero,noisyIndex,apply_ite]
  all_goals rfl

/-- At a nonidentical coupling, the same equivalent probability measure
removes the drifts of both original native runs. Its corrected joint bank
has the original complete compact Brownian law. -/
theorem pair_corrected_sources (G : EquationGround Ω (Bool × Coord))
    (hG : CompletedEquationGround G) (c : CouplingParameter) :
    ∃ Q : Measure Ω, IsProbabilityMeasure Q ∧ (Q ≪ G.μ ∧ G.μ ≪ Q) ∧
      ∃ W : Ω → SourcePathBank horizon (Bool × Coord),
        Measurable W ∧ IdentDistrib W (sourcePaths (groundBrownian G) horizon) Q G.μ ∧
        ∀ᵐ ω ∂G.μ, ∀ j t, W ω j t = G.brownian j t ω -
          ∫ s in Ioc 0 (t : ℝ≥0), pairControl G hG c s ω j
            ∂MathFin.ItoIntegralL2.timeMeasure := by
  have := G.probability
  obtain ⟨Q,hQ,he,W,hm,hl,hw,_⟩ := progressive_change_price (groundBrownian G)
    (pairControl_progressive G hG c) (pairControlBound c) (pairControl_bound G hG c)
    horizon univ MeasurableSet.univ (by simp)
  exact ⟨Q,hQ,he,W,hm,hl,hw⟩

end
end MindFormal.CompanionNativeSupport.ReleaseDeadline
