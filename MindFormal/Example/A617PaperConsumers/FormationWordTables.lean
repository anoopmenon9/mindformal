import MindFormal.Example.A617PaperConsumers.FormationSmallOffered

set_option linter.style.header false

namespace MindFormal.A617PaperConsumers.Formation
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

def wordList (w : Word) : List (Fin 2) := List.ofFn w.2

def wordVerdict (stage : Fin 3) (w : Word) (i : Fin 2) : Bool :=
  if h : w.1.val = 0 then false else
    if stage = 1 then true else decide (w.2 ⟨w.1.val - 1, Nat.sub_one_lt h⟩ = i)

theorem wordList_last (w : Word) (h : w.1.val ≠ 0) :
    (wordList w).getLast? = some (w.2 ⟨w.1.val - 1, Nat.sub_one_lt h⟩) := by
  have hn : wordList w ≠ [] := by
    intro he
    apply h
    have hh := congrArg List.length he
    simpa [wordList] using hh
  rw [List.getLast?_eq_some_getLast hn]
  exact congrArg some (List.getLast_ofFn hn)

theorem eq_other_of_ne (i k : Fin 2) (h : i ≠ k) : i = other k := by
  apply Fin.ext
  have hn : i.val ≠ k.val := fun he ↦ h (Fin.ext he)
  change i.val = 1 - k.val
  omega

variable {Ω : Type*} [MeasurableSpace Ω]
    {B : EquationGround Ω Coord} {hB : CompletedEquationGround B}
    {stage : Fin 3} {w : Word} {ω : Ω} (Q : Tube B hB stage w ω)
local notation "G" => fixedPath B hB stage w ω
include Q

omit Q in
theorem retained_offered_active (Q1 : Tube B hB 1 w ω) (j : Fin w.1.val) {t : ℝ}
    (ht : t ∈ Icc (aperture j.val + 1 / 20) (aperture j.val + 3 / 10)) :
    209 / 1000 < (fixedPath B hB 1 w ω).x t (letter (w.2 j)) := by
  let P := fixedPath B hB 1 w ω
  have hab := aperture_bounds w j
  have hL : ∀ s ∈ Icc (aperture j.val) (aperture j.val + 3 / 10),
      (0 : ℝ) ≤ P.x s 0 + P.x s 1 := by
    intro s hs
    have hsH : s ∈ Icc (0 : ℝ) horizon :=
      ⟨(by norm_num [ready] : (0 : ℝ) ≤ ready).trans (hab.1.trans hs.1), hs.2.trans hab.2⟩
    exact add_nonneg (Q1.caps s hsH 0).1.1 (Q1.caps s hsH 1).1.1
  have hh := retained_aperture_step Q1 j (c := aperture j.val) (L := 0)
    (la := 2265 / 10000) (lb := 0) le_rfl
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) hL t ht (w.2 j)
  rw [ite_eq_left rfl] at hh
  norm_num [innovationAllowance, deliveryAmplitude] at hh
  linarith only [hh]

theorem offered_active (j : Fin w.1.val) {t : ℝ}
    (ht : t ∈ Icc (aperture j.val + 1 / 20) (aperture j.val + 3 / 10)) :
    209 / 1000 < (G).x t (letter (w.2 j)) := by
  by_cases hs : stage = 1
  · subst stage
    exact retained_offered_active Q j ht
  · exact small_offered_active Q hs j ht

theorem empty_read (h : w.1.val = 0) (i : Fin 2) :
    (G).x (readTime w) (letter i) < 1 / 20 := by
  rw [readTime, ite_eq_left h]
  by_cases hs : stage = 1
  · subst stage
    exact (retained_start_filters Q (letter i) i.isLt).1.trans_lt (by norm_num)
  · exact ((small_prepared_entry Q hs).2 (letter i) i.isLt).1.trans_lt (by norm_num)

/-- The three complete finite response tables are conclusions of the
original-noise event. No successful read or comparison box is a hypothesis. -/
theorem actual_word_table (i : Fin 2) :
    (1 / 20 ≤ (G).x (readTime w) (letter i) ↔ wordVerdict stage w i = true) := by
  by_cases hn : w.1.val = 0
  · simp only [wordVerdict, dite_eq_left hn, Bool.false_eq_true, iff_false]
    exact not_le.mpr (empty_read Q hn i)
  · let j : Fin w.1.val := ⟨w.1.val - 1, Nat.sub_one_lt hn⟩
    have hr : readTime w = aperture j.val + 3 / 10 := by
      simp only [readTime, hn, ite_false, j]
    rw [hr]
    simp only [wordVerdict, dite_eq_right hn]
    by_cases hs : stage = 1
    · subst stage
      rw [ite_eq_left rfl]
      simp only [iff_true]
      exact (by norm_num : (1 / 20 : ℝ) ≤ 9133 / 100000).trans
        (retained_aperture_read Q j i).le
    · rw [ite_eq_right hs, decide_eq_true_eq]
      by_cases hi : w.2 j = i
      · rw [← hi]
        exact ⟨fun _ ↦ rfl, fun _ ↦
          (by norm_num : (1 / 20 : ℝ) ≤ 21 / 100).trans (small_offered_read Q hs j).le⟩
      · have hie : i = other (w.2 j) := eq_other_of_ne i (w.2 j) (Ne.symm hi)
        constructor
        · intro hread
          rw [hie] at hread
          have hh := small_unoffered_activity Q hs j
            (show aperture j.val + 3 / 10 ∈
              Icc (aperture j.val) (aperture j.val + 3 / 10) by
                constructor <;> linarith)
          linarith only [hread, hh]
        · exact False.elim ∘ hi

end
end MindFormal.A617PaperConsumers.Formation
