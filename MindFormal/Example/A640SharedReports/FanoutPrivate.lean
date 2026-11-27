import MindFormal.Example.A640SharedReports.FanoutBounds
import MindFormal.Example.A640SharedReports.PrivateWord
import MindFormal.Example.A640SharedReports.QuietBlank
import MindFormal.Example.A640SharedReports.NativeReads
import MindFormal.Run.A640SharedReports.RecordGuard

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A640SharedReports.Source.Fanout
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

def privateRight {A:Type} (source a:A):Fin 3:=if a=source then 1 else 0
def privateActive {A:Type} (source:A) (D:Bool) (a:A):Bool:=if a=source then D else true

variable {Ω:Type*} {A:Type} [mΩ:MeasurableSpace Ω] [Fintype A]
  {μ:Measure Ω} [IsProbabilityMeasure μ] {ℱ:Filtration ℝ≥0 mΩ} [ℱ.IsRightContinuous]
  {source designated:A} {D:Bool} {epsilon noise:ℝ} {he:0<epsilon} {hn:0<noise}
  {B:(A×Sources)→ℝ≥0→Ω→ℝ} {hB:BrownianFiltration μ ℱ B}
  {r:PrimitiveGroup.NativeContinuation (group (μ:=μ) (ℱ:=ℱ) source designated D he hn) hB}

theorem private_input (L:r.Regulator) (a:A) (ω:Ω) {t:ℝ}
    (ht:t∈Ioo prepareEnd (prepareEnd+1/500000)):
    (ref L a ω).input t=privateWord (privateRight source a) (privateActive source D a):=by
  rw [ref_input,actual_stream t.toNNReal t.toNNReal le_rfl ω]
  have ht0:0≤t:=by
    have hp:0<prepareEnd:=by norm_num [prepareEnd]
    linarith [ht.1]
  rw [Real.coe_toNNReal t ht0]
  have ht1:¬t<1:=by dsimp [prepareEnd] at ht;linarith [ht.1]
  have hte:¬t<A640SharedReports.Fanout.queryEntry:=not_lt.mpr ht.1.le
  have htd:¬A640SharedReports.Fanout.deliveryTime≤t:=by
    dsimp [A640SharedReports.Fanout.deliveryTime,A640SharedReports.Fanout.queryEntry,prepareEnd] at *
    linarith [ht.2]
  funext i
  simp only [A640SharedReports.Fanout.stream,ht1,hte,htd,ite_false,add_zero]
  by_cases ha:a=source <;> cases D <;>
    simp [A640SharedReports.Fanout.cue,privateWord,privateRight,privateActive,ha]

theorem private_bounds (L:r.Regulator) (a:A) (ω:Ω):
    (∀ t∈Icc (0:ℝ) (1/500000),∀ i,
      (i≠privateRight source a ∨ privateActive source D a=false) →
      refX (ref L a ω) (prepareEnd+t) i≤361/1000000) ∧
    (privateActive source D a=true →
      7/100<refX (ref L a ω) (prepareEnd+1/500000) (privateRight source a)):=by
  apply private_reference (ref L a ω) rfl (by norm_num [prepareEnd])
    (by change prepareEnd+1/500000≤A640SharedReports.Fanout.readTime
        norm_num [prepareEnd,A640SharedReports.Fanout.readTime,A640SharedReports.Fanout.queryEntry])
    (privateRight source a) (privateActive source D a)
    (fun i ↦ (preparation L a ω).2 i |>.1.le) (fun _ ht ↦ private_input L a ω ht)
  intro s hs i j
  exact query_bank_cap L a ω s ⟨hs.1.le,by linarith [hs.2]⟩ i j

theorem quiet_before (L:r.Regulator) (a:A) (ω:Ω):
    ∀ t∈Icc (1+1/10000:ℝ) prepareEnd,∀ i,refX (ref L a ω) t i<(1:ℝ)/10^12:=by
  let R:=ref L a ω
  have hH1:1≤(deadline:ℝ):=by
    change 1≤A640SharedReports.Fanout.readTime
    norm_num [A640SharedReports.Fanout.readTime,A640SharedReports.Fanout.queryEntry]
  have bank:=acquisition_training R rfl hH1 (fun t ht ↦ training_input L a ω ht)
  have bounds:=stopped_training_bounds R rfl hH1 (fun t ht ↦ training_input L a ω ht)
    (t:=1) ⟨by norm_num,le_rfl⟩ (fun s hs i j ↦ (bank.1 s hs i j).le)
  apply late_blank_quiet R rfl
    (by change prepareEnd≤A640SharedReports.Fanout.readTime
        norm_num [prepareEnd,A640SharedReports.Fanout.readTime,A640SharedReports.Fanout.queryEntry])
    (fun i ↦ (le_abs_self _).trans (bounds.1 1 ⟨by norm_num,le_rfl⟩ i).1)
    (fun i ↦ (le_abs_self _).trans (bounds.1 1 ⟨by norm_num,le_rfl⟩ i).2)
    (by
      intro i j
      have hh:=abs_add_le (refW R 1 i j-1/100000) (1/100000:ℝ)
      rw [sub_add_cancel] at hh
      norm_num at hh
      linarith [bank.2.2 i j])
    (fun _ ht ↦ blank_input L a ω ht)

structure Certified (L:r.Regulator) (ω:Ω):Prop where
  physical:∀ a t,PhysicalMindState (r.path a t ω)
  error:∀ a (t:HorizonTime (deadline:ℝ)),
    ‖r.path a ⟨t,t.property.1⟩ ω-(ref L a ω).path t‖≤1/200000000

theorem certified (L:r.Regulator)
    (hemax:epsilon≤perturbationScale (1/100000000) 100000000 100000000 deadline):
    ∀ᵐ ω ∂μ,ω∈primitiveGood B deadline noise
      (innovationScale (1/100000000) 100000000 deadline) → Certified L ω:=by
  filter_upwards [enclosure L hemax,r.physical] with ω hh hp hg
  exact ⟨hp,hh hg⟩

namespace Certified
variable {L:r.Regulator} {ω:Ω} (C:Certified L ω)
include C

theorem error_at (a:A) {t:ℝ} (ht:t∈Icc (0:ℝ) deadline):
    ‖r.path a t.toNNReal ω-refState (ref L a ω) t‖≤1/200000000:=by
  have hh:=C.error a ⟨t,ht⟩
  have htt:(⟨t,ht.1⟩:ℝ≥0)=t.toNNReal:=by ext;exact (Real.coe_toNNReal _ ht.1).symm
  rw [htt] at hh
  rwa [refState_at (ref L a ω) ht]

theorem guard_error (he1:epsilon≤1/1000000000000) (a:A) (H:ℝ≥0)
    (hHd:H≤deadline) {t:ℝ} (ht:t∈Icc (0:ℝ) H) (i:Fin 3) (hi:i≠2):
    |(complete L).observed.nativeGuard H ω a false t i-
      (refX (ref L a ω) t i-1/20)|≤6/1000000000:=by
  rw [native_action_guard (complete L) a false (decide (a=source)) true
    (if a=source then epsilon else epsilon/2) noise rfl H ω ht (C.physical a _) i,
    ite_eq_left hi]
  have hh:=action_output_error
    (show 0≤(if a=source then epsilon else epsilon/2) by split_ifs <;> positivity)
    (show (if a=source then epsilon else epsilon/2)≤1/1000000000000 by split_ifs <;> linarith)
    _ _ (fun j b ↦ by
      have hz:=congrFun (comparison_values_zero (ref L a ω) rfl ⟨ht.1,ht.2.trans (by exact_mod_cast hHd)⟩) (j,b)
      exact hz)
    (C.error_at a ⟨ht.1,ht.2.trans (by exact_mod_cast hHd)⟩) i
  simpa only [refX,ite_true,sub_sub_sub_cancel_right,complete,BoundedNative.complete,
    PrimitiveGroup.NativeContinuation.Regulator.observed] using hh

end Certified

end
end MindFormal.A640SharedReports.Source.Fanout
