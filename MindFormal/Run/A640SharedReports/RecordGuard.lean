import MindFormal.Run.GroupsWorld.NativeMargins
import MindFormal.Run.A617PaperConsumers.FirstAfterCut

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A640SharedReports
noncomputable section
open Set MeasureTheory GroupsWorld
open scoped NNReal

variable {Ω A J:Type*} [mΩ:MeasurableSpace Ω] [Fintype A]
  {N n:A→ℕ} {V Λ:A→Type*} [∀ a,Fintype (V a)] [∀ a,Fintype (Λ a)]
  {μ:Measure Ω} {ℱ:Filtration ℝ≥0 mΩ}
  (E:ObservedContinuation μ ℱ A N n V Λ J)

theorem schedule_slot (H:ℝ≥0) (ω:Ω) (a:A) (c:Bool) (k:ℕ) (t:ℝ) (i:Fin (N a))
    (he:((E.nativeSchedule H ω a c).search k).event=some (t,i)):
    (E.records H ω a c).val.val k=(t,Sum.inl i):=by
  rw [E.native_record_slot]
  change (match ((E.nativeSchedule H ω a c).search k).event with
    | none => emptyActionSlot (Fin (N a)) | some p => (p.1,Sum.inl p.2))=_
  rw [he]

theorem slot_qualified (H:ℝ≥0) (ω:Ω) (a:A) (c:Bool) (k:ℕ) (t:ℝ) (i:Fin (N a))
    (he:(E.records H ω a c).val.val k=(t,Sum.inl i)):
    t∈Icc (0:ℝ) H ∧ 0≤E.nativeGuard H ω a c t i:=by
  rw [E.native_record_slot] at he
  cases hh:(E.nativeSearch H ω a c k).event with
  | none => simp [hh,emptyActionSlot] at he
  | some p =>
    simp only [hh,Prod.mk.injEq,Sum.inl.injEq] at he
    have ht:=(E.nativeSearch H ω a c k).attained p.1 p.2 hh
    rcases he with ⟨rfl,rfl⟩
    exact ⟨⟨(E.release a ω c).coe_nonneg.trans ((le_max_right _ _).trans ht.1),ht.2.1⟩,ht.2.2⟩

end
end MindFormal.A640SharedReports
