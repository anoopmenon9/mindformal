import MindFormal.Example.A617Settling.LearningConsequences
import MindFormal.Example.A617Settling.WindowCounts
import MindFormal.Example.A617Settling.SampleBorel
import MindFormal.Tools.A617Settling.ConditionalComponents
import MindFormal.Tools.A617Settling.PhaseStationary
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 256

/-! A constructed ergodic component of the stationary native window process. -/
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

abbrev stationarySampleLaw (ε : ℝ) (hε : 0 < ε)
    (G : EquationGround Ω (A × UnconfinedLearning.Coord)) (complete : CompletedEquationGround G)
    (π : ProbabilityMeasure (A595Continuing.GroupState A)) :=
  (π : Measure (A595Continuing.GroupState A)).prod
    (A595Continuing.groupFreshLaw .settling ε hε G complete)

abbrev componentKernel (ε : ℝ) (hε : 0 < ε)
    (G : EquationGround Ω (A × UnconfinedLearning.Coord)) (complete : CompletedEquationGround G)
    (π : ProbabilityMeasure (A595Continuing.GroupState A)) :=
  condDistrib id (ErgodicComponents.factor (nativeShift ε hε G complete 1))
    (stationarySampleLaw ε hε G complete π)

structure EmpiricalRegime (ε : ℝ) (hε : 0 < ε)
    (G : EquationGround Ω (A × UnconfinedLearning.Coord))
    (complete : CompletedEquationGround G) where
  law : ProbabilityMeasure (A595Continuing.GroupState A)
  invariant : FullStateInvariant ε hε G complete law
  index : Finset ℕ → ℝ
  ergodic : Ergodic (nativeShift ε hε G complete 1) (componentKernel ε hε G complete law index)
  learning : ∀ᵐ p ∂componentKernel ε hε G complete law index,
    LearningSample ε hε G complete p
  phaseLearning : ∀ᵐ p ∂componentKernel ε hε G complete law index,
    ∀ᵐ t ∂FlowAverage.unitPhase,
      LearningSample ε hε G complete (nativeShift ε hε G complete t.toNNReal p)

def EmpiricalRegime.component {ε : ℝ} {hε : 0 < ε}
    {G : EquationGround Ω (A × UnconfinedLearning.Coord)} {complete : CompletedEquationGround G}
    (R : EmpiricalRegime ε hε G complete) : ProbabilityMeasure (NativeSample A) :=
  ⟨componentKernel ε hε G complete R.law R.index, inferInstance⟩

theorem componentKernel_mixture (ε : ℝ) (hε : 0 < ε)
    (G : EquationGround Ω (A × UnconfinedLearning.Coord)) (complete : CompletedEquationGround G)
    (π : ProbabilityMeasure (A595Continuing.GroupState A)) :
    componentKernel ε hε G complete π ∘ₘ
      (stationarySampleLaw ε hε G complete π).map
        (ErgodicComponents.factor (nativeShift ε hε G complete 1)) =
      stationarySampleLaw ε hε G complete π :=
  ErgodicComponents.component_mixture (nativeShift_measurable ε hε G complete 1)

theorem exists_empiricalRegime (ε : ℝ) (hε : 0 < ε)
    (G : EquationGround Ω (A × UnconfinedLearning.Coord)) (complete : CompletedEquationGround G) :
    Nonempty (EmpiricalRegime ε hε G complete) := by
  obtain ⟨π, hπ⟩ := exists_fullState_invariant ε hε G complete
  have hp : ∀ᵐ p ∂stationarySampleLaw ε hε G complete π,
      ∀ᵐ t ∂FlowAverage.unitPhase,
        LearningSample ε hε G complete (nativeShift ε hε G complete t.toNNReal p) := by
    have hs : MeasurableSet {p : ℝ × NativeSample A |
        LearningSample ε hε G complete (nativeShift ε hε G complete p.1.toNNReal p.2)} :=
      (learningSample_measurable ε hε G complete).preimage
        (FlowAverage.phase_map_measurable (nativeShift_joint_measurable ε hε G complete))
    apply (Measure.ae_ae_comm (μ := FlowAverage.unitPhase)
      (ν := stationarySampleLaw ε hε G complete π)
      (p := fun t p ↦ LearningSample ε hε G complete
        (nativeShift ε hε G complete t.toNNReal p)) hs).mp
    exact .of_forall fun t ↦ by
      have hF := nativeShift_preserves ε hε G complete π hπ t.toNNReal
      apply ae_of_ae_map hF.measurable.aemeasurable
      rw [hF.map_eq]
      exact learningSample_stationary_ae ε hε G complete π
  obtain ⟨y, hy, hlearn⟩ := ErgodicComponents.exists_ergodic_component_index
    (nativeShift_preserves ε hε G complete π hπ 1)
    ((learningSample_stationary_ae ε hε G complete π).and hp)
  exact ⟨⟨π,hπ,y,hy,hlearn.mono fun _ h ↦ h.1,hlearn.mono fun _ h ↦ h.2⟩⟩

theorem nativeShift_iterate_succ (ε : ℝ) (hε : 0 < ε)
    (G : EquationGround Ω (A × UnconfinedLearning.Coord)) (complete : CompletedEquationGround G)
    (n : ℕ) (p : NativeSample A) :
    (nativeShift ε hε G complete 1)^[n+1] p =
      nativeShift ε hε G complete (n+1) p := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, nativeShift_add]
    congr 1
    norm_cast

namespace EmpiricalRegime
variable {ε : ℝ} {hε : 0 < ε}
variable {G : EquationGround Ω (A × UnconfinedLearning.Coord)}
variable {complete : CompletedEquationGround G}
variable (R : EmpiricalRegime ε hε G complete)

theorem bounded_read (f : NativeSample A → ℝ) (hf : Measurable f)
    {C : ℝ} (hC : 0 ≤ C) (hb : ∀ p, |f p| ≤ C) :
    ∀ᵐ p ∂(R.component : Measure (NativeSample A)),
      Tendsto (fun n ↦ birkhoffAverage ℝ (nativeShift ε hε G complete 1) f n p) atTop
        (𝓝 (∫ p, f p ∂(R.component : Measure (NativeSample A)))) :=
  A617Market.ErgodicAverage.bounded_pointwise R.ergodic hf hC hb

theorem state_read (f : A595Continuing.GroupState A → ℝ) (hf : Measurable f)
    {C : ℝ} (hC : 0 ≤ C) (hb : ∀ s, |f s| ≤ C) :
    ∀ᵐ p ∂(R.component : Measure (NativeSample A)),
      Tendsto (fun n ↦ birkhoffAverage ℝ (nativeShift ε hε G complete 1)
        (fun p ↦ f p.1) n p) atTop
        (𝓝 (∫ p, f p.1 ∂(R.component : Measure (NativeSample A)))) :=
  R.bounded_read _ (hf.comp measurable_fst) hC (fun p ↦ hb p.1)

theorem window_read (H : ℝ≥0)
    (f : (A595Continuing.groupProgram .settling ε hε G complete H).Record → ℝ)
    (hf : Measurable f) {C : ℝ} (hC : 0 ≤ C) (hb : ∀ r, |f r| ≤ C) :
    ∀ᵐ p ∂(R.component : Measure (NativeSample A)),
      Tendsto (fun n ↦ birkhoffAverage ℝ (nativeShift ε hε G complete 1)
        (f ∘ (A595Continuing.groupProgram .settling ε hε G complete H).record) n p) atTop
        (𝓝 (∫ p, f ((A595Continuing.groupProgram .settling ε hε G complete H).record p)
          ∂(R.component : Measure (NativeSample A)))) :=
  R.bounded_read _ (hf.comp (CurrentSegmentProgram.record_measurable _)) hC (fun _ ↦ hb _)

theorem marked_frequencies (H : ℝ≥0) {M : Type*} [Finite M] [MeasurableSpace M]
    [MeasurableSingletonClass M]
    (mark : (A595Continuing.groupProgram .settling ε hε G complete H).Record → M)
    (hm : Measurable mark) :
    ∀ᵐ p ∂(R.component : Measure (NativeSample A)), ∀ m : M,
      Tendsto (fun n ↦ birkhoffAverage ℝ (nativeShift ε hε G complete 1)
        (fun q ↦ if mark ((A595Continuing.groupProgram .settling ε hε G complete H).record q) = m
          then (1 : ℝ) else 0) n p) atTop
        (𝓝 (∫ q, (if mark ((A595Continuing.groupProgram .settling ε hε G complete H).record q) = m
          then (1 : ℝ) else 0) ∂(R.component : Measure (NativeSample A)))) := by
  apply ae_all_iff.mpr
  intro m
  refine R.bounded_read _ ?_ zero_le_one ?_
  · exact Measurable.ite (measurableSet_eq_fun
      (hm.comp (CurrentSegmentProgram.record_measurable _)) measurable_const)
      measurable_const measurable_const
  · intro p
    split_ifs <;> norm_num

theorem count_rates (H : ℝ≥0) (a : A) (c : Bool) :
    ∀ᵐ p ∂(R.component : Measure (NativeSample A)),
      Tendsto (fun n ↦ birkhoffAverage ℝ (nativeShift ε hε G complete 1)
        (windowCount ε hε G complete H a c) n p) atTop
        (𝓝 (∫ p, windowCount ε hε G complete H a c p
          ∂(R.component : Measure (NativeSample A)))) :=
  R.bounded_read _ (windowCount_measurable ε hε G complete H a c)
    (Nat.cast_nonneg _) (fun p ↦ (windowCount_bounds ε hε G complete H a c p).2)

/-- Disintegrating the chosen component by its entering full state gives
the source's almost-every-finite-preparation conclusion. -/
theorem conditional_read (f : NativeSample A → ℝ) (hf : Measurable f)
    {C : ℝ} (hC : 0 ≤ C) (hb : ∀ p, |f p| ≤ C) :
    ∀ᵐ s ∂(R.component : Measure (NativeSample A)).map Prod.fst,
      ∀ᵐ p ∂condDistrib id Prod.fst (R.component : Measure (NativeSample A)) s,
        p.1 = s ∧ LearningSample ε hε G complete p ∧
        Tendsto (fun n ↦ birkhoffAverage ℝ (nativeShift ε hε G complete 1) f n p) atTop
          (𝓝 (∫ q, f q ∂(R.component : Measure (NativeSample A)))) := by
  have hh : ∀ᵐ p ∂(R.component : Measure (NativeSample A)),
      LearningSample ε hε G complete p ∧
      Tendsto (fun n ↦ birkhoffAverage ℝ (nativeShift ε hε G complete 1) f n p) atTop
        (𝓝 (∫ q, f q ∂(R.component : Measure (NativeSample A)))) :=
    R.learning.and (R.bounded_read f hf hC hb)
  have hm := condDistrib_comp_map (μ := (R.component : Measure (NativeSample A)))
    measurable_fst.aemeasurable measurable_id.aemeasurable
  simp only [Measure.map_id] at hm
  have ha : ∀ᵐ s ∂(R.component : Measure (NativeSample A)).map Prod.fst,
      ∀ᵐ p ∂condDistrib id Prod.fst (R.component : Measure (NativeSample A)) s,
        LearningSample ε hε G complete p ∧
        Tendsto (fun n ↦ birkhoffAverage ℝ (nativeShift ε hε G complete 1) f n p) atTop
          (𝓝 (∫ q, f q ∂(R.component : Measure (NativeSample A)))) := by
    apply Measure.ae_ae_of_ae_comp
    rwa [hm]
  filter_upwards [ha, ErgodicComponents.conditional_factor
    (μ := (R.component : Measure (NativeSample A))) measurable_fst] with s hs he
  exact he.and hs

end EmpiricalRegime
end
end MindFormal.A617Settling
