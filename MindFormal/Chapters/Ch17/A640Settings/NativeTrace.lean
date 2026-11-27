import MindFormal.Example.A640Settings.TraceFinite
import MindTag

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A640Settings.Native
noncomputable section
open Set
variable {Ω : Type*} [MeasurableSpace Ω] (B : EquationGround Ω Coord)
  (hB : CompletedEquationGround B)

/-- MS6.2a and MS6.2b: for every positive failure allowance, the two
different prepared tasks each have a finite native comparison with positive
original noise and the specified initial focus, action and consequent input.
The old-goal comparison uses one legitimate common midpoint awareness bar
and has opposite actual awareness reads. The new-goal comparison keeps
alpha=1/10. Only the trace rate changes within each pair. -/
@[clause "19.69" 1]
theorem result_19_69_1_L646 : ∀ fresh : Bool,∀ p>0,TraceExperimentClaim B hB fresh p :=
  fun fresh _ hp ↦ finite_trace_comparison B hB fresh hp

/-- Both complete smooth-mode comparisons, including every rival's exact
entering acceleration gap and the jointly certified finite noisy reads and
events. The extension is used only to express the entering derivative;
the finite comparisons themselves use the original physical continuations. -/
@[clause "19.69" 5]
theorem result_19_69_5_L646 :
    (∀ fresh : Bool,∀ p>0,TraceExperimentClaim B hB fresh p) ∧
    ∀ (fresh : Bool) (a : ℝ) (ha : 0≤a) (ha1 : a≤1/4) (j : Fin 3),
      HasDerivAt (fun t ↦
        assembledDrift (reference (traceMode fresh) true a ha).data
          (after (traceMode fresh)) (focus (traceMode fresh))
          (extended (traceMode fresh) true a ha ha1 t) (.inr (.inl j))-
        assembledDrift (reference (traceMode fresh) false a ha).data
          (after (traceMode fresh)) (focus (traceMode fresh))
          (extended (traceMode fresh) false a ha ha1 t) (.inr (.inl j)))
        (if fresh then (if j=0 then -21/361 else 15/722)
          else ![57/484,-15/484,-15/242] j) 0 :=
  ⟨result_19_69_1_L646 B hB,trace_drift_tangent⟩

end
end MindFormal.A640Settings.Native
