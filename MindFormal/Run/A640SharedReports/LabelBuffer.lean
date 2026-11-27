import MindFormal.Run.A640SharedReports.BufferStable

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A640SharedReports.Buffer
noncomputable section
open Set MeasureTheory GroupsWorld
attribute [local instance] Classical.decEq Classical.propDecidable

def marked {C:Type*} (entry deadline:ℝ) (c:C) (h:FiniteActionHistory C):Prop:=
  ∃ k,entry ≤ (h.val k).1 ∧ (h.val k).1 ≤ deadline ∧ (h.val k).2=Sum.inl c

theorem measurable_marked {N:ℕ} (entry deadline:ℝ) (c:Fin N):
    MeasurableSet {h:FiniteActionHistory (Fin N) | marked entry deadline c h}:=by
  change MeasurableSet {h:FiniteActionHistory (Fin N) | ∃ k,
    entry ≤ (h.val k).1 ∧ (h.val k).1 ≤ deadline ∧ (h.val k).2=Sum.inl c}
  simp only [ofPred_exists]
  apply MeasurableSet.iUnion
  intro k
  have hs:Measurable (fun h:FiniteActionHistory (Fin N) ↦ h.val k):=
    (measurable_pi_apply k).comp measurable_subtype_coe
  exact (measurableSet_le measurable_const hs.fst).inter
    ((measurableSet_le hs.fst measurable_const).inter
      (measurableSet_eq_fun hs.snd measurable_const))

theorem marked_past {C:Type*} (entry deadline t:ℝ) (c:C) (h:FiniteActionHistory C)
    (ht:deadline<t):marked entry deadline c (actionPast t h) ↔ marked entry deadline c h:=by
  constructor
  · rintro ⟨k,hk0,hk1,hkc⟩
    have he:(actionPast t h).val k=h.val k:=by
      simp only [actionPast] at hkc ⊢
      split_ifs with hk
      · rfl
      · simp [hk,emptyActionSlot] at hkc
    exact ⟨k,by rwa [he] at hk0,by rwa [he] at hk1,by rwa [he] at hkc⟩
  · rintro ⟨k,hk0,hk1,hkc⟩
    have he:(actionPast t h).val k=h.val k:=by simp [actionPast,lt_of_le_of_lt hk1 ht]
    exact ⟨k,by rwa [he],by rwa [he],by rwa [he]⟩

end
end MindFormal.A640SharedReports.Buffer
