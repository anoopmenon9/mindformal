import MindFormal.Example.A640SharedReports.Primitives
import MindFormal.Run.A640SharedReports.FanoutWorld
import MindFormal.Run.A640SharedReports.BoundedNative
import MindFormal.Tools.A640SharedReports.GaussianEvent

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A640SharedReports.Source.Fanout
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld ItoFiltration
open scoped NNReal
attribute [local instance] Classical.decEq Classical.propDecidable

variable {Ω:Type*} {A:Type} [mΩ:MeasurableSpace Ω] [Fintype A]
  {μ:Measure Ω} [IsProbabilityMeasure μ] {ℱ:Filtration ℝ≥0 mΩ}

/-- Uniform finite population, one q-role and all remaining p-roles. All
members begin at zero, and all innovations are original positive sources. -/
def group (source designated:A) (D:Bool) {epsilon noise:ℝ}
    (he:0 < epsilon) (hn:0 < noise):
    PrimitiveGroup μ ℱ A (fun _ ↦ 3) (fun _ ↦ 2) (fun _ ↦ Unit) (fun _ ↦ Unit) (A×Sources) where
  member a:=mind a false (decide (a=source)) true
    (if a=source then epsilon else epsilon/2) noise
  admission a:=hsAdmissionOfConstant (admitted a false (decide (a=source)) true
    (epsilon:=if a=source then epsilon else epsilon/2)
    (by split_ifs <;> positivity) hn)
      (constantNoise (A:=A) a false (decide (a=source)) true
        (if a=source then epsilon else epsilon/2) noise)
  start:=fun _ _ ↦ 0
  start_measurable:=fun _ ↦ stronglyMeasurable_const
  start_physical:=fun _ ↦ .of_forall fun _ ↦ zeroStart.property
  release:=fun _ _ _ ↦ 0
  release_measurable:=fun _ ↦ measurable_const
  pulseRemaining:=fun _ _ _ ↦ 0
  pulse_measurable:=fun _ ↦ measurable_const
  world:=by
    change PrimitiveWorld (A:=A) (N:=fun _ ↦ 3) μ ℱ (fun _ ↦ Finset.univ)
    exact A640SharedReports.Fanout.world μ ℱ source designated D

variable {source designated:A} {D:Bool} {epsilon noise:ℝ}
  {he:0 < epsilon} {hn:0 < noise}
  {B:(A×Sources)→ℝ≥0→Ω→ℝ} {hB:BrownianFiltration μ ℱ B}
  {r:PrimitiveGroup.NativeContinuation (group (μ:=μ) (ℱ:=ℱ) source designated D he hn) hB}

/-- The actual continuous process receives only the prescribed private cue
and one copied strict-past source word at the fixed delivery time. -/
theorem actual_stream (t H:ℝ≥0) (ht:t ≤ H) (ω:Ω):
    r.rawInput t ω=A640SharedReports.Fanout.stream source designated D t
      (fun a ↦ actionPast t (r.records H ω a false).val):=
  by simpa only [group,A640SharedReports.Fanout.world,PrimitiveWorld.read,id_eq] using
    r.rawInput_horizon ht ω

theorem actual_input_bound (t:ℝ≥0) (ω:Ω) (a:A):‖r.rawInput t ω a‖ ≤ (1:ℝ≥0):=by
  rw [actual_stream t t le_rfl ω]
  apply (pi_norm_le_iff_of_nonneg (by norm_num)).mpr
  intro i
  have hb:=A640SharedReports.Fanout.stream_bounds source designated D t
    (fun a ↦ actionPast t (r.records t ω a false).val) a i
  rw [Real.norm_eq_abs,abs_of_nonneg hb.1]
  exact hb.2.trans (by norm_num)

def complete [ℱ.IsRightContinuous] (L:r.Regulator):
    CompleteExperiment (A:=A) (N:=fun _ ↦ 3) (n:=fun _ ↦ 2)
      (V:=fun _ ↦ Unit) (Λ:=fun _ ↦ Unit) hB:=
  BoundedNative.complete L 1 (fun _ _ ↦ by rfl)
    (fun t ω a ↦ by simpa only [Nat.cast_one,NNReal.coe_one] using
      actual_input_bound (r:=r) t ω a)

/-- The admitted primitive construction, with complete original equations
and both original clocks, exists without a successful outcome premise. -/
theorem exists_complete [ℱ.IsRightContinuous]
    (source designated:A) (D:Bool) {epsilon noise:ℝ} (he:0 < epsilon) (hn:0 < noise)
    (B:(A×Sources)→ℝ≥0→Ω→ℝ) (hB:BrownianFiltration μ ℱ B)
    (hnull:∀ s:Set Ω,μ s=0 → MeasurableSet[ℱ 0] s):
    ∃ (r:PrimitiveGroup.NativeContinuation (group (μ:=μ) (ℱ:=ℱ) source designated D he hn) hB)
      (_L:r.Regulator),Nonempty (CompleteExperiment (A:=A) (N:=fun _ ↦ 3) (n:=fun _ ↦ 2)
        (V:=fun _ ↦ Unit) (Λ:=fun _ ↦ Unit) hB):=by
  obtain ⟨r⟩:=PrimitiveGroup.exists_native_continuation (group source designated D he hn) hB hnull
  obtain ⟨L⟩:=r.exists_regulator hnull
  exact ⟨r,L,⟨complete L⟩⟩

end
end MindFormal.A640SharedReports.Source.Fanout
