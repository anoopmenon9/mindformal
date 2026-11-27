import MindFormal.Example.A617Settling.EmpiricalRegime
import MindFormal.Example.A617Settling.ContinuousMixture
import MindFormal.Tools.A617Settling.ContinuousComponents
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 256

/-! An actual stationary ergodic native path regime at every real time,
with continuous-time empirical full-state and complete marked-window reads. -/
namespace MindFormal.A617Settling
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal
attribute [local instance] Classical.decEq Classical.propDecidable
variable {A : Type} [Fintype A] [Nonempty A]
variable {Ω : Type*} [MeasurableSpace Ω]

local instance : Nonempty (NativeSample A) :=
  ⟨((fun _ ↦ emptyCurrentMind 1 2 Unit Unit, fun _ ↦ false), fun _ ↦ 0)⟩
local instance : Nonempty (A595Continuing.GroupState A) :=
  ⟨(fun _ ↦ emptyCurrentMind 1 2 Unit Unit, fun _ ↦ false)⟩

def EmpiricalRegime.continuousComponent {ε : ℝ} {hε : 0 < ε}
    {G : EquationGround Ω (A × UnconfinedLearning.Coord)} {complete : CompletedEquationGround G}
    (R : EmpiricalRegime ε hε G complete) : ProbabilityMeasure (NativeSample A) :=
  ⟨FlowAverage.phaseLaw (nativeShift ε hε G complete) R.component,
    FlowAverage.phaseLaw_probability (nativeShift_joint_measurable ε hε G complete)⟩

def ContinuingSample (ε : ℝ) (hε : 0 < ε)
    (G : EquationGround Ω (A × UnconfinedLearning.Coord)) (complete : CompletedEquationGround G)
    (p : NativeSample A) : Prop :=
  ∀ a : A,
    (∀ δ : ℝ≥0, 0 < δ → ∃ t : ℝ≥0, 0 < t ∧ t < δ ∧
      sampleGain ε hε G complete a t p ≠ sampleGain ε hε G complete a 0 p) ∧
    (∀ (c : Bool) (deadline : ℝ), ∃ (H : ℝ≥0) (j : ℕ) (t : ℝ) (i : Fin 1),
      deadline ≤ t ∧ (((residualSegment ε hε G complete H p.1 p.2).observe
        (residualSegment ε hε G complete H p.1 p.2).path (a,c)).search j).event = some (t,i))

theorem LearningSample.continues (ε : ℝ) (hε : 0 < ε)
    (G : EquationGround Ω (A × UnconfinedLearning.Coord)) (complete : CompletedEquationGround G)
    {p : NativeSample A} (hp : LearningSample ε hε G complete p) :
    ContinuingSample ε hε G complete p :=
  fun a ↦ ⟨fun δ hδ ↦ hp.gain_varies ε hε G complete a δ hδ,
    fun c d ↦ hp.recurrence ε hε G complete a c d⟩

namespace EmpiricalRegime
variable {ε : ℝ} {hε : 0 < ε}
variable {G : EquationGround Ω (A × UnconfinedLearning.Coord)}
variable {complete : CompletedEquationGround G}
variable (R : EmpiricalRegime ε hε G complete)

theorem continuous_ergodic : FlowAverage.ErgodicFlow (nativeShift ε hε G complete)
    (R.continuousComponent : Measure (NativeSample A)) :=
  FlowAverage.phaseLaw_ergodic (nativeShift_joint_measurable ε hε G complete)
    (nativeShift_add ε hε G complete) R.ergodic

theorem continuous_learning : ∀ᵐ p ∂(R.continuousComponent : Measure (NativeSample A)),
    LearningSample ε hε G complete p := by
  have hs : MeasurableSet {p : ℝ × NativeSample A |
      LearningSample ε hε G complete (nativeShift ε hε G complete p.1.toNNReal p.2)} :=
    (learningSample_measurable ε hε G complete).preimage
      (FlowAverage.phase_map_measurable (nativeShift_joint_measurable ε hε G complete))
  apply (ae_map_iff
    (FlowAverage.phase_map_measurable (nativeShift_joint_measurable ε hε G complete)).aemeasurable
    (learningSample_measurable ε hε G complete)).mpr
  apply (Measure.ae_prod_iff_ae_ae hs).mpr
  exact (Measure.ae_ae_comm (μ := FlowAverage.unitPhase)
    (ν := (R.component : Measure (NativeSample A)))
    (p := fun (t : ℝ) (p : NativeSample A) ↦ LearningSample ε hε G complete
      (nativeShift ε hε G complete t.toNNReal p)) hs).mpr R.phaseLearning

theorem continuous_read (f : NativeSample A → ℝ) (hf : Measurable f)
    {C : ℝ} (hC : 0 ≤ C) (hb : ∀ p, |f p| ≤ C) :
    ∀ᵐ p ∂(R.continuousComponent : Measure (NativeSample A)),
      Tendsto (fun T : ℝ ↦ FlowAverage.timeAverage (nativeShift ε hε G complete) f T p)
        atTop (𝓝 (∫ q, f q ∂(R.continuousComponent : Measure (NativeSample A)))) :=
  FlowAverage.continuous_pointwise (nativeShift_joint_measurable ε hε G complete)
    (nativeShift_add ε hε G complete) R.ergodic hf hC hb

theorem continuous_conditional_read (f : NativeSample A → ℝ) (hf : Measurable f)
    {C : ℝ} (hC : 0 ≤ C) (hb : ∀ p, |f p| ≤ C) :
    ∀ᵐ s ∂(R.continuousComponent : Measure (NativeSample A)).map Prod.fst,
      ∀ᵐ p ∂condDistrib id Prod.fst
        (R.continuousComponent : Measure (NativeSample A)) s,
        p.1 = s ∧ ContinuingSample ε hε G complete p ∧
        Tendsto (fun T : ℝ ↦ FlowAverage.timeAverage (nativeShift ε hε G complete) f T p)
          atTop (𝓝 (∫ q, f q ∂(R.continuousComponent : Measure (NativeSample A)))) := by
  have hh := (R.continuous_learning.mono fun p hp ↦ hp.continues ε hε G complete).and
    (R.continuous_read f hf hC hb)
  have hm := condDistrib_comp_map
    (μ := (R.continuousComponent : Measure (NativeSample A)))
    measurable_fst.aemeasurable measurable_id.aemeasurable
  simp only [Measure.map_id] at hm
  have ha : ∀ᵐ s ∂(R.continuousComponent : Measure (NativeSample A)).map Prod.fst,
      ∀ᵐ p ∂condDistrib id Prod.fst
        (R.continuousComponent : Measure (NativeSample A)) s,
        ContinuingSample ε hε G complete p ∧
        Tendsto (fun T : ℝ ↦ FlowAverage.timeAverage (nativeShift ε hε G complete) f T p)
          atTop (𝓝 (∫ q, f q ∂(R.continuousComponent : Measure (NativeSample A)))) := by
    apply Measure.ae_ae_of_ae_comp
    rwa [hm]
  filter_upwards [ha, ErgodicComponents.conditional_factor
    (μ := (R.continuousComponent : Measure (NativeSample A))) measurable_fst] with s hs he
  exact he.and hs

end EmpiricalRegime

/-- The complete empirical-law contract. Its component witness is explicitly
constructed from the invariant native law and its ergodic disintegration. -/
structure NativeEmpiricalLaw (ε : ℝ) (hε : 0 < ε)
    (G : EquationGround Ω (A × UnconfinedLearning.Coord))
    (complete : CompletedEquationGround G) (ρ : ProbabilityMeasure (NativeSample A)) : Prop where
  constructed : ∃ R : EmpiricalRegime ε hε G complete, ρ = R.continuousComponent ∧
    continuousComponentKernel ε hε G complete R.law ∘ₘ
      (stationarySampleLaw ε hε G complete R.law).map
        (ErgodicComponents.factor (nativeShift ε hε G complete 1)) =
      stationarySampleLaw ε hε G complete R.law
  ergodic : FlowAverage.ErgodicFlow (nativeShift ε hε G complete) (ρ : Measure (NativeSample A))
  learning : ∀ᵐ p ∂(ρ : Measure (NativeSample A)), ContinuingSample ε hε G complete p
  actReturn : ∀ s : A595Continuing.GroupState A, Residual.Continues ε hε G complete s
  read : ∀ (f : NativeSample A → ℝ), Measurable f → ∀ C : ℝ, 0 ≤ C →
    (∀ p, |f p| ≤ C) → ∀ᵐ p ∂(ρ : Measure (NativeSample A)),
      Tendsto (fun T : ℝ ↦ FlowAverage.timeAverage (nativeShift ε hε G complete) f T p)
        atTop (𝓝 (∫ q, f q ∂(ρ : Measure (NativeSample A))))
  conditional : ∀ (f : NativeSample A → ℝ), Measurable f → ∀ C : ℝ, 0 ≤ C →
    (∀ p, |f p| ≤ C) → ∀ᵐ s ∂(ρ : Measure (NativeSample A)).map Prod.fst,
      ∀ᵐ p ∂condDistrib id Prod.fst (ρ : Measure (NativeSample A)) s,
        p.1 = s ∧ ContinuingSample ε hε G complete p ∧
        Tendsto (fun T : ℝ ↦ FlowAverage.timeAverage (nativeShift ε hε G complete) f T p)
          atTop (𝓝 (∫ q, f q ∂(ρ : Measure (NativeSample A))))

theorem exists_nativeEmpiricalLaw (ε : ℝ) (hε : 0 < ε)
    (G : EquationGround Ω (A × UnconfinedLearning.Coord)) (complete : CompletedEquationGround G) :
    ∃ ρ : ProbabilityMeasure (NativeSample A), NativeEmpiricalLaw ε hε G complete ρ := by
  obtain ⟨R⟩ := exists_empiricalRegime ε hε G complete
  refine ⟨R.continuousComponent, ⟨⟨R,rfl,
    continuousComponentKernel_mixture ε hε G complete R.law R.invariant⟩, R.continuous_ergodic,
    R.continuous_learning.mono (fun p hp ↦ hp.continues ε hε G complete),
    Residual.native_continues ε hε G complete, ?_, ?_⟩⟩
  · exact fun f hf _ hC hb ↦ R.continuous_read f hf hC hb
  · exact fun f hf _ hC hb ↦ R.continuous_conditional_read f hf hC hb

end
end MindFormal.A617Settling
