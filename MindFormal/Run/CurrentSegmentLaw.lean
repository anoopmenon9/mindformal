import MindFormal.Run.CurrentSegment
import MindFormal.Run.EncounterKernel
import Mathlib.Probability.Kernel.Composition.MeasureComp
set_option linter.style.header false

namespace MindFormal
noncomputable section
open Set MeasureTheory ProbabilityTheory

variable {A : Type*} [Fintype A] [Nonempty A] {H : ℝ} {N n : A → ℕ}
  {T Λ : A → Type*} [∀ a, Fintype (T a)] [∀ a, Fintype (Λ a)]
  {Memory Source : Type*} [MeasurableSpace Memory] [MeasurableSpace Source]

namespace CurrentSegmentProgram

/-- Kernel composition is the actual source-driven update law. -/
theorem kernel_comp (P : CurrentSegmentProgram A H N n T Λ Memory Source)
    (ν : Measure Source) [SFinite ν] (π : Measure P.State) [SFinite π] :
    P.kernel ν ∘ₘ π = (π.prod ν).map P.update := by
  rw [kernel, ← Measure.map_comp _ _ P.update_measurable, ← Measure.compProd_eq_comp_prod]
  rw [Measure.compProd_const]

/-- Invariance is a property of the constructed kernel. Existence of a
probability satisfying it is not asserted by defining this property. -/
def Invariant (P : CurrentSegmentProgram A H N n T Λ Memory Source)
    (ν : Measure Source) (π : Measure P.State) : Prop := P.kernel ν ∘ₘ π = π

theorem invariant_update (P : CurrentSegmentProgram A H N n T Λ Memory Source)
    (ν : Measure Source) [SFinite ν] (π : Measure P.State) [SFinite π]
    (hπ : P.Invariant ν π) : (π.prod ν).map P.update = π :=
  (P.kernel_comp ν π).symm.trans hπ

/-- The segment's physical path and complete future timed records are
observable outputs. Their presence here does not add them to the state. -/
abbrev Record (P : CurrentSegmentProgram A H N n T Λ Memory Source) :=
  (P.State × P.State) × FiniteClocks.Histories (A × Bool) (fun c ↦ N c.1)

def record (P : CurrentSegmentProgram A H N n T Λ Memory Source)
    (p : P.State × Source) : P.Record :=
  ((p.1, P.update p), (P.residual p).history)

theorem record_measurable (P : CurrentSegmentProgram A H N n T Λ Memory Source) :
    Measurable P.record :=
  (measurable_fst.prodMk P.update_measurable).prodMk P.constructed_measurable.1

/-- A finite instrument reads the built native segment, retaining joint
dependence. The entering measure is explicit, not silently called settled. -/
def markedLaw (P : CurrentSegmentProgram A H N n T Λ Memory Source)
    (ν : Measure Source) [IsProbabilityMeasure ν] (π : Measure P.State)
    [IsProbabilityMeasure π] {R : Type*} [Fintype R] [MeasurableSpace R]
    [MeasurableSingletonClass R] (mark : P.Record → R) (hm : Measurable mark) : MarkedMass R :=
  MarkedMass.ofLaw (π.prod ν) (mark ∘ P.record) (hm.comp P.record_measurable)

/-- Time occupation of a physical-state read on a positive fixed segment.
An invariant entering distribution would make this the usual renewal reward
occupation; stationarity of the spliced process is not asserted here. -/
def timeOccupation (P : CurrentSegmentProgram A H N n T Λ Memory Source)
    (ν : Measure Source) (π : Measure P.State)
    (f : ((a : A) → PhysicalState (N a) (n a) (T a) (Λ a)) → ℝ) : ℝ :=
  (∫ p, (∫ t in (0 : ℝ)..H,
    f (((P.residual p).response (P.residual p).history).IccExtend P.horizon_nonneg t))
      ∂(π.prod ν)) / H

theorem timeOccupation_one (P : CurrentSegmentProgram A H N n T Λ Memory Source)
    (ν : Measure Source) [IsProbabilityMeasure ν] (π : Measure P.State)
    [IsProbabilityMeasure π] (hH : 0 < H) : P.timeOccupation ν π (fun _ ↦ 1) = 1 := by
  simp [timeOccupation, hH.ne']

end CurrentSegmentProgram
end
end MindFormal
