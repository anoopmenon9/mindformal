import MindFormal.Tools.A595Paper.CompareMarks

set_option linter.style.header false

namespace MindFormal.A595Paper

@[simp] theorem clearMark_progress (f : ℤ → Cell) (a b : ℤ) (i j : ℕ) (z : ℤ) :
    clearMark (progress f a b i j z) = clearMark (f z) := by
  simp only [progress]
  split <;> rfl

theorem clearMark_eq_self (c : Cell) (h : c.marked = false) : clearMark c = c := by
  cases c
  simp_all [clearMark]

theorem CompareFields.clear_a {f : ℤ → Cell} {a b : ℤ} {na nb i j : ℕ}
    (hf : CompareFields f a b na nb) (hi : i ≤ na) (hj : j ≤ nb) :
    mapSegment (progress f a b i j) (a + 1) na clearMark = progress f a b 0 j := by
  funext z
  have hsep := hf.separated
  by_cases hz : a + 1 ≤ z ∧ z < a + 1 + na
  · have hk : ((z - a - 1).toNat : ℤ) = z - a - 1 := Int.toNat_of_nonneg (by omega)
    have hkn : (z - a - 1).toNat < na := by omega
    have hclean := hf.aClean _ hkn
    have he : a + ((z - a - 1).toNat : ℤ) + 1 = z := by omega
    rw [he] at hclean
    rw [mapSegment, ite_eq_left hz, clearMark_progress, clearMark_eq_self _ hclean]
    have hm : ¬ ((a < z ∧ z ≤ a + (0 : ℕ)) ∨ (b < z ∧ z ≤ b + j)) := by omega
    simp only [progress, ite_eq_right hm]
  · have he : ((a < z ∧ z ≤ a + i) ∨ (b < z ∧ z ≤ b + j)) ↔
        ((a < z ∧ z ≤ a + (0 : ℕ)) ∨ (b < z ∧ z ≤ b + j)) := by omega
    simp only [mapSegment, ite_eq_right hz, progress, he]

theorem CompareFields.clear_b {f : ℤ → Cell} {a b : ℤ} {na nb j : ℕ}
    (hf : CompareFields f a b na nb) (hj : j ≤ nb) :
    mapSegment (progress f a b 0 j) (b + 1) nb clearMark = f := by
  funext z
  by_cases hz : b + 1 ≤ z ∧ z < b + 1 + nb
  · have hk : ((z - b - 1).toNat : ℤ) = z - b - 1 := Int.toNat_of_nonneg (by omega)
    have hkn : (z - b - 1).toNat < nb := by omega
    have hclean := hf.bClean _ hkn
    have he : b + ((z - b - 1).toNat : ℤ) + 1 = z := by omega
    rw [he] at hclean
    rw [mapSegment, ite_eq_left hz, clearMark_progress, clearMark_eq_self _ hclean]
  · have hm : ¬ ((a < z ∧ z ≤ a + (0 : ℕ)) ∨ (b < z ∧ z ≤ b + j)) := by omega
    simp only [mapSegment, ite_eq_right hz, progress, ite_eq_right hm]

abbrev compareConfig (f : ℤ → Cell) (h : ℤ) (q : CompareState) :
    Configuration CompareState Cell := ⟨⟨f, h⟩, q⟩

theorem CompareFields.restore {f : ℤ → Cell} {a b : ℤ} {na nb i j : ℕ}
    (hf : CompareFields f a b na nb) (hi : i ≤ na) (hj : j ≤ nb)
    (equal : Bool) (h : ℤ) (hh : h ≤ a) :
    MachineRun compareTable (compareConfig (progress f a b i j) h (.restoreSeekA equal))
      ((a - h).toNat + 1 + na + 1 + (a + na - b).toNat + 1 + nb + 1)
      (compareConfig f (b + nb + 2) (.finish equal)) := by
  have seekA := seek_right_to compareTable (progress f a b i j) Cell.source
    (.restoreSeekA equal) (.restoreA equal) h a hh
    (by intro z; simpa using hf.source z) (by intro c; rfl)
  have clearA := write_scan compareTable (progress f a b i j) (a + 1)
    (.restoreA equal) na clearMark (by
      intro k hk
      have he : a + 1 + (k : ℤ) = a + k + 1 := by omega
      simp only [he, compareTable, clearMark, progress_atom, hf.aStroke k hk, ↓reduceIte])
  rw [hf.clear_a hi hj] at clearA
  have hae : a + 1 + (na : ℤ) = a + na + 1 := by omega
  rw [hae] at clearA
  have leaveA : MachineRun compareTable
      (compareConfig (progress f a b 0 j) (a + na + 1) (.restoreA equal)) 1
      (compareConfig (progress f a b 0 j) (a + na) (.restoreSeekB equal)) := by
    have hs := MachineRun.single (δ := compareTable)
      (q := .restoreSeekB equal) (s := progress f a b 0 j (a + na + 1)) (right := false)
      (c := compareConfig (progress f a b 0 j) (a + na + 1) (.restoreA equal))
      (by simp only [compareTable, progress_atom, hf.aEnd, ↓reduceIte])
    simpa [step_same_data, compareConfig, direction] using hs
  have hsep := hf.separated
  have seekB := seek_left_to compareTable (progress f a b 0 j) Cell.candidate
    (.restoreSeekB equal) (.restoreB equal) (a + na) b (by omega)
    (by intro z; simpa using hf.candidate z) (by intro c; rfl)
  have clearB := write_scan compareTable (progress f a b 0 j) (b + 1)
    (.restoreB equal) nb clearMark (by
      intro k hk
      have he : b + 1 + (k : ℤ) = b + k + 1 := by omega
      simp only [he, compareTable, clearMark, progress_atom, hf.bStroke k hk, ↓reduceIte])
  rw [hf.clear_b hj] at clearB
  have hbe : b + 1 + (nb : ℤ) = b + nb + 1 := by omega
  rw [hbe] at clearB
  have leaveB : MachineRun compareTable
      (compareConfig f (b + nb + 1) (.restoreB equal)) 1
      (compareConfig f (b + nb + 2) (.finish equal)) := by
    have hs := MachineRun.single (δ := compareTable)
      (q := .finish equal) (s := f (b + nb + 1)) (right := true)
      (c := compareConfig f (b + nb + 1) (.restoreB equal))
      (by simp only [compareTable, hf.bEnd, ↓reduceIte])
    simpa [step_same_data, compareConfig, direction, add_assoc] using hs
  simpa only [Nat.add_assoc] using
    ((((seekA.append clearA).append leaveA).append seekB).append clearB).append leaveB

end MindFormal.A595Paper
