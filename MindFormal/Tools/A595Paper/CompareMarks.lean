import MindFormal.Tools.A595Paper.UnaryCompare
import MindFormal.Tools.A595Paper.WriteScans

set_option linter.style.header false

namespace MindFormal.A595Paper

def clearMark (c : Cell) : Cell := {c with marked := false}
def setMark (c : Cell) : Cell := {c with marked := true}

@[simp] theorem setMark_progress (f : ℤ → Cell) (a b : ℤ) (i j : ℕ) (z : ℤ) :
    setMark (progress f a b i j z) = setMark (f z) := by
  simp only [progress]
  split <;> rfl

theorem progress_next_a (f : ℤ → Cell) (a b : ℤ) (i j : ℕ) :
    Function.update (progress f a b i j) (a + i + 1)
      (setMark (progress f a b i j (a + i + 1))) = progress f a b (i + 1) j := by
  funext z
  by_cases hz : z = a + i + 1
  · subst z
    simp only [Function.update_self, setMark_progress]
    have hi : a < a + (i : ℤ) + 1 ∧ a + (i : ℤ) + 1 ≤ a + ((i + 1 : ℕ) : ℤ) := by
      omega
    simp [progress, hi, setMark]
  · have he : ((a < z ∧ z ≤ a + ((i + 1 : ℕ) : ℤ)) ∨ (b < z ∧ z ≤ b + j)) ↔
        ((a < z ∧ z ≤ a + (i : ℤ)) ∨ (b < z ∧ z ≤ b + j)) := by omega
    simp only [Function.update_of_ne hz, progress, he]

theorem progress_next_b (f : ℤ → Cell) (a b : ℤ) (i j : ℕ) :
    Function.update (progress f a b i j) (b + j + 1)
      (setMark (progress f a b i j (b + j + 1))) = progress f a b i (j + 1) := by
  funext z
  by_cases hz : z = b + j + 1
  · subst z
    simp only [Function.update_self, setMark_progress]
    have hj : b < b + (j : ℤ) + 1 ∧ b + (j : ℤ) + 1 ≤ b + ((j + 1 : ℕ) : ℤ) := by
      omega
    simp [progress, hj, setMark]
  · have he : ((a < z ∧ z ≤ a + i) ∨ (b < z ∧ z ≤ b + ((j + 1 : ℕ) : ℤ))) ↔
        ((a < z ∧ z ≤ a + i) ∨ (b < z ∧ z ≤ b + (j : ℤ))) := by omega
    simp only [Function.update_of_ne hz, progress, he]

theorem CompareFields.a_marked {f : ℤ → Cell} {a b : ℤ} {na nb i j k : ℕ}
    (_hf : CompareFields f a b na nb) (hk : k < i) :
    (progress f a b i j (a + k + 1)).marked = true := by
  have ha : a < a + (k : ℤ) + 1 ∧ a + (k : ℤ) + 1 ≤ a + i := by omega
  simp [progress, ha]

theorem CompareFields.b_marked {f : ℤ → Cell} {a b : ℤ} {na nb i j k : ℕ}
    (_hf : CompareFields f a b na nb) (hk : k < j) :
    (progress f a b i j (b + k + 1)).marked = true := by
  have hb : b < b + (k : ℤ) + 1 ∧ b + (k : ℤ) + 1 ≤ b + j := by omega
  simp [progress, hb]

theorem CompareFields.a_unmarked {f : ℤ → Cell} {a b : ℤ} {na nb i j : ℕ}
    (hf : CompareFields f a b na nb) (hi : i < na) (hj : j ≤ nb) :
    (progress f a b i j (a + i + 1)).marked = false := by
  have hsep := hf.separated
  have ha : ¬ ((a < a + (i : ℤ) + 1 ∧ a + (i : ℤ) + 1 ≤ a + i) ∨
      (b < a + (i : ℤ) + 1 ∧ a + (i : ℤ) + 1 ≤ b + j)) := by omega
  simp only [progress, ite_eq_right ha]
  exact hf.aClean i hi

theorem CompareFields.b_unmarked {f : ℤ → Cell} {a b : ℤ} {na nb i j : ℕ}
    (hf : CompareFields f a b na nb) (hj : j < nb) :
    (progress f a b i j (b + j + 1)).marked = false := by
  have hsep := hf.separated
  have hb : ¬ ((a < b + (j : ℤ) + 1 ∧ b + (j : ℤ) + 1 ≤ a + i) ∨
      (b < b + (j : ℤ) + 1 ∧ b + (j : ℤ) + 1 ≤ b + j)) := by omega
  simp only [progress, ite_eq_right hb]
  exact hf.bClean j hj

end MindFormal.A595Paper
