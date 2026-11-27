import MindFormal.Example.A640SharedReports.PairQuiet
import MindFormal.Example.A640SharedReports.PairCaps
import MindFormal.Example.A640SharedReports.NativeReads
import MindFormal.Run.A640SharedReports.WindowRace

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A640SharedReports.Source.Pair
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

variable {Ω:Type*} [mΩ:MeasurableSpace Ω] {μ:Measure Ω} [IsProbabilityMeasure μ]
  {ℱ:Filtration ℝ≥0 mΩ} [ℱ.IsRightContinuous]
  {floors:Fin 2→Bool} {P Q:Bool} {epsilon noise:ℝ} {he:0<epsilon} {hn:0<noise}
  {B:(Fin 2×Sources)→ℝ≥0→Ω→ℝ} {hB:BrownianFiltration μ ℱ B}
  {r:PrimitiveGroup.NativeContinuation (group (μ:=μ) (ℱ:=ℱ) floors P Q he hn) hB}

def sentP (ω:Ω) (a:Fin 2):Bool:=decide (A640SharedReports.Pair.pSent (r.records deadline ω a false).val)
def sentQ (ω:Ω) (a:Fin 2):Bool:=decide (A640SharedReports.Pair.qSent (r.records deadline ω a false).val)

structure Certified (L:r.Regulator) (ω:Ω):Prop where
  physical:∀ a t,PhysicalMindState (r.path a t ω)
  error:∀ a (t:HorizonTime (deadline:ℝ)),
    ‖r.path a ⟨t,t.property.1⟩ ω-(ref L a ω).path t‖ ≤ 1/200000000

theorem certified (L:r.Regulator) (hm:epsilon ≤ perturbation):
    ∀ᵐ ω ∂μ,ω∈primitiveGood B deadline noise budget → Certified L ω:=by
  filter_upwards [enclosure L hm,r.physical] with ω hh hp hg
  exact ⟨hp,hh hg⟩

namespace Certified
variable {L:r.Regulator} {ω:Ω} (C:Certified L ω) (he1:epsilon ≤ 1/1000000000000)
include C

theorem error_at (a:Fin 2) (floor:Bool) (hf:floors a=floor) {t:ℝ}
    (ht:t∈Icc (0:ℝ) deadline):
    ‖r.path a t.toNNReal ω-refState (reference L floor a ω) t‖ ≤ 1/200000000:=by
  have hh:=C.error a ⟨t,ht⟩
  have htt:(⟨t,ht.1⟩:ℝ≥0)=t.toNNReal:=by ext;exact (Real.coe_toNNReal _ ht.1).symm
  rw [htt] at hh
  rw [←refState_at (ref L a ω) ht] at hh
  subst floor
  exact hh

include he1

theorem guard_error (a:Fin 2) (floor:Bool) (hf:floors a=floor) {t:ℝ}
    (ht:t∈Icc (0:ℝ) deadline) (i:Fin 3) (hi:i≠2):
    |(complete L).observed.nativeGuard deadline ω a false t i-
      (refX (reference L floor a ω) t i-9/50)| ≤ 6/1000000000:=by
  rw [native_action_guard (complete L) a floor false false epsilon noise
    (by simp only [complete,BoundedNative.complete,PrimitiveGroup.NativeContinuation.Regulator.observed,
        group,hf]) deadline ω ht (C.physical a _) i,ite_eq_left hi]
  have hh:=action_output_error he.le he1 _ _ (fun j b ↦ by
    have hz:=congrFun (comparison_values_zero (reference L floor a ω) rfl ht) (j,b)
    exact hz) (C.error_at a floor hf ht) i
  change |(mindActivity (r.path a t.toNNReal ω) i + epsilon *
    (mindValue (r.path a t.toNNReal ω) i 0 ()-mindValue (r.path a t.toNNReal ω) i 1 ())-9/50)-
      (refX (reference L floor a ω) t i-9/50)| ≤ _
  rw [sub_sub_sub_cancel_right]
  exact hh

theorem guard_negative (a:Fin 2) (floor:Bool) (hf:floors a=floor) {t:ℝ}
    (ht:t∈Icc (0:ℝ) deadline) (i:Fin 3)
    (hx:refX (reference L floor a ω) t i ≤ 179/1000):
    (complete L).observed.nativeGuard deadline ω a false t i<0:=by
  by_cases hi:i=2
  · rw [native_action_guard (complete L) a (floors a) false false epsilon noise rfl
      deadline ω ht (C.physical a _) i]
    simp only [hi,ne_eq,not_true_eq_false,ite_false]
    norm_num
  · have hh:=C.guard_error he1 a floor hf ht i hi
    linarith [(abs_le.mp hh).2]

theorem guard_positive (a:Fin 2) (floor:Bool) (hf:floors a=floor) {t:ℝ}
    (ht:t∈Icc (0:ℝ) deadline) (i:Fin 3) (hi:i≠2)
    (hx:181/1000 ≤ refX (reference L floor a ω) t i):
    0 ≤ (complete L).observed.nativeGuard deadline ω a false t i:=by
  have hh:=C.guard_error he1 a floor hf ht i hi
  linarith [(abs_le.mp hh).1]

omit he1 in
theorem guard_h {t:ℝ} (ht:t∈Icc (0:ℝ) deadline) (a:Fin 2):
    (complete L).observed.nativeGuard deadline ω a false t 2<0:=by
  rw [native_action_guard (complete L) a (floors a) false false epsilon noise rfl
    deadline ω ht (C.physical a _) 2]
  norm_num

theorem quiet_cut (a:Fin 2) {t:ℝ} (ht:t∈Icc (1+1/10000:ℝ) prepareEnd) (i:Fin 3):
    (complete L).observed.nativeGuard deadline ω a false t i<0:=by
  apply C.guard_negative he1 a (floors a) rfl
    ⟨by linarith [ht.1],by
      change t ≤ (100028/100000:ℝ)
      dsimp [prepareEnd] at ht
      linarith [ht.2]⟩ i
  exact (quiet_before L (floors a) a ω t ht i).le.trans (by norm_num)

end Certified
end
end MindFormal.A640SharedReports.Source.Pair
