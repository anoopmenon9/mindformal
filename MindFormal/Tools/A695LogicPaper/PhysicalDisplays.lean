import MindFormal.Tools.A695LogicPaper.FadingDisplay

set_option linter.style.header false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695LogicPaper.Natural
noncomputable section
open Set MeasureTheory
open scoped BigOperators

set_option maxHeartbeats 800000 in
-- The kernel enumerates the complete finite word instrument.
theorem word_indices : ∀ (w : Word) (i : Port),
    (w.list.contains i ↔ ∃ k:Fin w.1.val,w.2 k=i) ∧
    w.list.count i=∑ k:Fin w.1.val,if w.2 k=i then (1:ℕ) else 0 := by
  decide +kernel

attribute [local instance] Classical.propDecidable

def cardSeen (H : ℝ) (w : Word) (t : ℝ) (i : Port) : Prop :=
  ∃ k:Fin w.1.val,w.2 k=i ∧ arrival H w k ≤ t

def retainedSet (H : ℝ) (w : Word) (t : ℝ) (i : Port) : ℝ :=
  if cardSeen H w t i then 1 else 0

def retainedCopies (H : ℝ) (w : Word) (t : ℝ) (i : Port) : ℝ :=
  ∑ k:Fin w.1.val,if w.2 k=i ∧ arrival H w k ≤ t then 1 else 0

def physicalDose (r : Fin 3) (H : ℝ) (w : Word) (t : ℝ) (i : Port) : ℝ :=
  if r=0 then retainedSet H w t i else
    if r=1 then retainedCopies H w t i else fadingDisplay H w t i

theorem retained_set_measurable (H : ℝ) (w : Word) (i : Port) :
    Measurable (fun t ↦ retainedSet H w t i) := by
  unfold retainedSet
  apply Measurable.ite _ measurable_const measurable_const
  simp only [cardSeen,ofPred_exists]
  apply MeasurableSet.iUnion
  intro k
  by_cases hi : w.2 k=i
  · simpa only [hi,true_and] using
      (measurableSet_le measurable_const measurable_id :
        MeasurableSet {t : ℝ | arrival H w k ≤ t})
  · simp [hi]

theorem retained_copy_measurable (H : ℝ) (w : Word) (i : Port) :
    Measurable (fun t ↦ retainedCopies H w t i) := by
  apply Finset.measurable_sum
  intro k _
  apply Measurable.ite _ measurable_const measurable_const
  by_cases hi : w.2 k=i
  · simpa only [hi,true_and] using
      (measurableSet_le measurable_const measurable_id :
        MeasurableSet {t : ℝ | arrival H w k ≤ t})
  · simp [hi]

theorem physical_measurable (r : Fin 3) (H : ℝ) (w : Word) (i : Port) :
    Measurable (fun t ↦ physicalDose r H w t i) := by
  unfold physicalDose
  split_ifs
  · exact retained_set_measurable H w i
  · exact retained_copy_measurable H w i
  · exact display_measurable H w i

theorem physical_bounds (r : Fin 3) (H : ℝ) (w : Word) (t : ℝ) (i : Port) :
    0 ≤ physicalDose r H w t i ∧ physicalDose r H w t i ≤ 4 := by
  unfold physicalDose
  split_ifs
  · unfold retainedSet
    split_ifs <;> norm_num
  · have hterm (k : Fin w.1.val) :
        (0:ℝ) ≤ (if w.2 k=i ∧ arrival H w k ≤ t then 1 else 0 : ℝ) ∧
        (if w.2 k=i ∧ arrival H w k ≤ t then 1 else 0 : ℝ) ≤ 1 := by
      split_ifs <;> norm_num
    constructor
    · exact Finset.sum_nonneg fun k _ ↦ (hterm k).1
    · have hh := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) ↦ (hterm k).2
      have hl : (w.1.val:ℝ) ≤ 3 := by exact_mod_cast (by have h:=w.1.isLt; omega)
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at hh
      exact hh.trans (by linarith)
  · exact display_bounds H w t i

theorem retained_set_final (H : ℝ) (w : Word) {t : ℝ} (ht : H-readWindow ≤ t)
    (i : Port) : retainedSet H w t i=if w.list.contains i then 1 else 0 := by
  have he : cardSeen H w t i ↔ w.list.contains i := by
    rw [(word_indices w i).1]
    constructor
    · rintro ⟨k,hk,_⟩; exact ⟨k,hk⟩
    · rintro ⟨k,hk⟩
      exact ⟨k,hk,(arrival_before H w k).trans ht⟩
  simp only [retainedSet,he]

theorem retained_copies_final (H : ℝ) (w : Word) {t : ℝ} (ht : H-readWindow ≤ t)
    (i : Port) : retainedCopies H w t i=w.list.count i := by
  have hc := congrArg (fun n : ℕ ↦ (n:ℝ)) (word_indices w i).2
  push_cast at hc
  rw [hc]
  unfold retainedCopies
  apply Finset.sum_congr rfl
  intro k _
  have ha := (arrival_before H w k).trans ht
  simp only [ha,and_true]

theorem physical_settling (r : Fin 3) (H : ℝ) (w : Word) {t : ℝ}
    (ht : t ∈ Icc (H-readWindow) H) (i : Port) :
    |physicalDose r H w t i-(wordDose r w.list i : ℝ)| ≤ 3/10^28 := by
  fin_cases r
  · have hb : |retainedSet H w t i-((if w.list.contains i then (1:ℚ) else 0 : ℚ):ℝ)| ≤
        (3/10^28:ℝ) := by
      rw [retained_set_final H w ht.1 i]
      split_ifs <;> norm_num
    simpa [physicalDose,wordDose] using hb
  · have hb : |retainedCopies H w t i-(w.list.count i:ℝ)| ≤ (3/10^28:ℝ) := by
      rw [retained_copies_final H w ht.1 i]
      norm_num
    simpa [physicalDose,wordDose] using hb
  · simpa [physicalDose,wordDose] using settling_error H w ht i

end
end MindFormal.A695LogicPaper.Natural
