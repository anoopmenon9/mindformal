import MindFormal.Example.A617Settling.ContinuousRegime
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 256

/-! Full-state observables, complete native marked windows and refractory-bounded
IV/V count rates are actual reads of the constructed continuous ergodic component. -/
namespace MindFormal.A617Settling.NativeEmpiricalLaw
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal
attribute [local instance] Classical.decEq Classical.propDecidable
variable {A : Type} [Fintype A] [Nonempty A]
variable {Ω : Type*} [MeasurableSpace Ω]
variable {ε : ℝ} {hε : 0 < ε}
variable {G : EquationGround Ω (A × UnconfinedLearning.Coord)}
variable {complete : CompletedEquationGround G}
variable {ρ : ProbabilityMeasure (NativeSample A)}
variable (h : NativeEmpiricalLaw ε hε G complete ρ)
include h

local instance : Nonempty (NativeSample A) :=
  ⟨((fun _ ↦ emptyCurrentMind 1 2 Unit Unit, fun _ ↦ false), fun _ ↦ 0)⟩
local instance : Nonempty (A595Continuing.GroupState A) :=
  ⟨(fun _ ↦ emptyCurrentMind 1 2 Unit Unit, fun _ ↦ false)⟩

theorem state_read (f : A595Continuing.GroupState A → ℝ) (hf : Measurable f)
    {C : ℝ} (hC : 0 ≤ C) (hb : ∀ s, |f s| ≤ C) :
    ∀ᵐ p ∂(ρ : Measure (NativeSample A)),
      Tendsto (fun T : ℝ ↦ FlowAverage.timeAverage (nativeShift ε hε G complete)
        (fun p ↦ f p.1) T p) atTop
        (𝓝 (∫ q, f q.1 ∂(ρ : Measure (NativeSample A)))) :=
  h.read _ (hf.comp measurable_fst) C hC (fun p ↦ hb p.1)

theorem window_read (H : ℝ≥0)
    (f : (A595Continuing.groupProgram .settling ε hε G complete H).Record → ℝ)
    (hf : Measurable f) {C : ℝ} (hC : 0 ≤ C) (hb : ∀ r, |f r| ≤ C) :
    ∀ᵐ p ∂(ρ : Measure (NativeSample A)),
      Tendsto (fun T : ℝ ↦ FlowAverage.timeAverage (nativeShift ε hε G complete)
        (f ∘ (A595Continuing.groupProgram .settling ε hε G complete H).record) T p)
        atTop (𝓝 (∫ q, f ((A595Continuing.groupProgram .settling ε hε G complete H).record q)
          ∂(ρ : Measure (NativeSample A)))) :=
  h.read _ (hf.comp (CurrentSegmentProgram.record_measurable _)) C hC (fun _ ↦ hb _)

theorem marked_frequencies (H : ℝ≥0) {M : Type*} [Finite M] [MeasurableSpace M]
    [MeasurableSingletonClass M]
    (mark : (A595Continuing.groupProgram .settling ε hε G complete H).Record → M)
    (hm : Measurable mark) :
    ∀ᵐ p ∂(ρ : Measure (NativeSample A)), ∀ m : M,
      Tendsto (fun T : ℝ ↦ FlowAverage.timeAverage (nativeShift ε hε G complete)
        (fun q ↦ if mark ((A595Continuing.groupProgram .settling ε hε G complete H).record q) = m
          then (1 : ℝ) else 0) T p) atTop
        (𝓝 (∫ q, (if mark ((A595Continuing.groupProgram .settling ε hε G complete H).record q) = m
          then (1 : ℝ) else 0) ∂(ρ : Measure (NativeSample A)))) := by
  apply ae_all_iff.mpr
  intro m
  refine h.read _ ?_ 1 zero_le_one ?_
  · exact Measurable.ite (measurableSet_eq_fun
      (hm.comp (CurrentSegmentProgram.record_measurable _)) measurable_const)
      measurable_const measurable_const
  · intro p
    split_ifs <;> norm_num

theorem count_rates (H : ℝ≥0) (a : A) (c : Bool) :
    Integrable (windowCount ε hε G complete H a c) (ρ : Measure (NativeSample A)) ∧
    ∀ᵐ p ∂(ρ : Measure (NativeSample A)),
      Tendsto (fun T : ℝ ↦ FlowAverage.timeAverage (nativeShift ε hε G complete)
        (windowCount ε hε G complete H a c) T p) atTop
        (𝓝 (∫ q, windowCount ε hε G complete H a c q ∂(ρ : Measure (NativeSample A)))) :=
  ⟨windowCount_integrable ε hε G complete H a c ρ,
    h.read _ (windowCount_measurable ε hε G complete H a c) (countCap H c)
      (Nat.cast_nonneg _) (fun p ↦ (windowCount_bounds ε hε G complete H a c p).2)⟩

theorem conditional_window_read (H : ℝ≥0)
    (f : (A595Continuing.groupProgram .settling ε hε G complete H).Record → ℝ)
    (hf : Measurable f) {C : ℝ} (hC : 0 ≤ C) (hb : ∀ r, |f r| ≤ C) :
    ∀ᵐ s ∂(ρ : Measure (NativeSample A)).map Prod.fst,
      ∀ᵐ p ∂condDistrib id Prod.fst (ρ : Measure (NativeSample A)) s,
        p.1 = s ∧ ContinuingSample ε hε G complete p ∧
        Tendsto (fun T : ℝ ↦ FlowAverage.timeAverage (nativeShift ε hε G complete)
          (f ∘ (A595Continuing.groupProgram .settling ε hε G complete H).record) T p)
          atTop (𝓝 (∫ q, f ((A595Continuing.groupProgram .settling ε hε G complete H).record q)
            ∂(ρ : Measure (NativeSample A)))) :=
  h.conditional _ (hf.comp (CurrentSegmentProgram.record_measurable _)) C hC (fun _ ↦ hb _)

end
end MindFormal.A617Settling.NativeEmpiricalLaw
