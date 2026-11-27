import MindFormal.Run.GroupsWorld.NativeMargins

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A630GameLearning
noncomputable section
open Set MeasureTheory GroupsWorld
open scoped NNReal

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
    {N n : A→ℕ} {V Λ : A→Type*} [∀ a,Fintype (V a)] [∀ a,Fintype (Λ a)]
    {μ : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    (r : ObservedContinuation μ ℱ A N n V Λ J)

theorem record_time_lower (H : ℝ≥0) (ω : Ω) (a : A) (c : Bool)
    {k : ℕ} {t : ℝ} {i : Fin (N a)}
    (hk : (r.records H ω a c).val.val k = (t,Sum.inl i)) :
    (k:ℝ)*(r.member a).pause c ≤ t := by
  rw [r.native_record_slot] at hk
  cases he : (r.nativeSearch H ω a c k).event with
  | none => simp [he,emptyActionSlot] at hk
  | some p =>
    rw [he] at hk
    have hp : p=(t,i) := Prod.ext (Prod.mk.inj hk).1 (Sum.inl.inj (Prod.mk.inj hk).2)
    subst p
    exact native_event_time_lower (r.nativeSchedule H ω a c) k t i he

/-- The native one-unit refractory interval makes the entire economic
action prefix a single mark. This includes every slot, not just slot one. -/
theorem past_singleton (H : ℝ≥0) (ω : Ω) (a : A)
    (hp : (r.member a).pause false=1) {w : Fin (N a)}
    (h0 : (r.records H ω a false).val.val 0=(0,Sum.inl w))
    {t : ℝ} (ht : t∈Ioc (0:ℝ) 1) (k : ℕ) :
    (actionPast t (r.records H ω a false).val).val k =
      if k=0 then (0,Sum.inl w) else emptyActionSlot (Fin (N a)) := by
  by_cases hk : k=0
  · subst k
    simp only [actionPast,h0,ht.1,ite_true]
  · rw [ite_eq_right hk]
    dsimp only [actionPast]
    cases hl : ((r.records H ω a false).val.val k).2 with
    | inl i =>
      have hs : (r.records H ω a false).val.val k=
          (((r.records H ω a false).val.val k).1,Sum.inl i) := by
        exact Prod.ext rfl hl
      have hh := record_time_lower r H ω a false hs
      rw [hp,mul_one] at hh
      have hk1 : (1:ℝ)≤k := by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hk)
      rw [ite_eq_right (by linarith [ht.2] : ¬((r.records H ω a false).val.val k).1<t)]
    | inr u =>
      cases u
      have hh := (r.records H ω a false).property.2.2.2 k hl
      rw [hh]
      split_ifs <;> rfl

end
end MindFormal.A630GameLearning
