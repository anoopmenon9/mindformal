import MindFormal.Run.FiniteStageLaw
set_option linter.style.header false

namespace MindFormal.StageFlow
noncomputable section
open FiniteDecision
attribute [local instance] Classical.propDecidable
variable {R A C D : Type*} [Fintype R] [Fintype A] [Fintype C]
  [DecidableEq A] [DecidableEq C]
variable (S : StageFlow R A (Option C) D)

/-- Zero free no-act mass, expressed on the finite parent marks. This
is a test on the constructed law, never an assumption about deadlines. -/
def NoActZero : Prop :=
  ∀ r, S.instrument.free r = true → (∃ i, S.instrument.act r i = none) → S.marks.mass r = 0

/-- The original-menu view is usable for labels only with NoActZero.
The fallback makes the finite read total, and the theorem below proves
that it then assigns no additional mass to any menu profile. -/
def originalView (fallback : C) : StageFlow R A C D where
  marks := S.marks
  instrument :=
    { free := S.instrument.free
      act := fun r i ↦ (S.instrument.act r i).getD fallback
      record := S.instrument.record
      nullRecord := S.instrument.nullRecord }
  positive := S.positive

omit [Fintype C] [DecidableEq A] in
/-- With zero no-act mass, the original-menu joint law is exactly the
restriction of the retained native law to profiles of actual acts. -/
theorem original_joint (zero : S.NoActZero) (fallback : C) (s : A → C) :
    (S.originalView fallback).joint s = S.joint (fun i ↦ some (s i)) := by
  unfold joint MarkedMass.price originalView
  congr 1
  apply Finset.sum_congr rfl
  intro r _
  by_cases hf : S.instrument.free r = true
  · by_cases hn : ∃ i, S.instrument.act r i = none
    · simp [zero r hf hn]
    · have he : (fun i ↦ (S.instrument.act r i).getD fallback) = s ↔
          S.instrument.act r = (fun i ↦ some (s i)) := by
        constructor
        · intro h; funext i
          have hh := congrFun h i
          cases ha : S.instrument.act r i with
          | none => exact False.elim (hn ⟨i,ha⟩)
          | some a => simpa [ha] using congrArg some hh
        · intro h; funext i
          simp [congrFun h i]
      simp only [hf, true_and, he]
  · simp [hf]

omit [Fintype C] [DecidableEq A] in
/-- NoActZero really means zero joint probability for every profile
containing an absent act; no absence has been filtered out of the law. -/
theorem noAct_joint_zero (zero : S.NoActZero) (s : A → Option C)
    (missing : ∃ i, s i = none) : S.joint s = 0 := by
  unfold joint MarkedMass.price
  have hz : (∑ r, if S.instrument.free r = true ∧ S.instrument.act r = s
      then S.marks.mass r else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro r _
    split_ifs with h
    · exact zero r h.1 (by simpa only [h.2] using missing)
    · rfl
  rw [hz, zero_div]

omit [Fintype C] [DecidableEq A] in
/-- The original-menu guard is exactly zero native probability on all
no-act profiles, not a stronger pointwise restriction on a run. -/
theorem noActZero_iff : S.NoActZero ↔
    ∀ s : A → Option C, (∃ i, s i = none) → S.joint s = 0 := by
  refine ⟨S.noAct_joint_zero, ?_⟩
  intro h r hf hn
  have hz := h (S.instrument.act r) hn
  change (∑ x, if S.instrument.free x = true ∧ S.instrument.act x = S.instrument.act r
    then S.marks.mass x else 0) / S.marks.accepted S.instrument.free = 0 at hz
  have hnum := (div_eq_zero_iff.mp hz).resolve_right (ne_of_gt S.positive)
  have hle := Finset.single_le_sum (s := Finset.univ) (a := r)
    (f := fun x ↦ if S.instrument.free x = true ∧ S.instrument.act x = S.instrument.act r
      then S.marks.mass x else 0)
    (fun x _ ↦ by split_ifs <;> first | exact S.marks.nonnegative x | exact le_rfl)
    (Finset.mem_univ r)
  simp only [hf, and_self, ite_true, hnum] at hle
  exact le_antisymm hle (S.marks.nonnegative r)

end
end MindFormal.StageFlow
