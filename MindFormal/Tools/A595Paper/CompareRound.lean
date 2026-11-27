import MindFormal.Tools.A595Paper.CompareRestore

set_option linter.style.header false

namespace MindFormal.A595Paper

theorem CompareFields.scan_a {f : ℤ → Cell} {a b : ℤ} {na nb i j : ℕ}
    (hf : CompareFields f a b na nb) (hi : i ≤ na) :
    MachineRun compareTable (compareConfig (progress f a b i j) (a + 1) .scanA) i
      (compareConfig (progress f a b i j) (a + i + 1) .scanA) := by
  have hs := scan_right compareTable (progress f a b i j) (a + 1) .scanA i (by
    intro k hk
    have he : a + 1 + (k : ℤ) = a + k + 1 := by omega
    simp only [he, compareTable, progress_atom, hf.aStroke k (hk.trans_le hi),
      hf.a_marked hk, ↓reduceIte])
  simpa only [add_right_comm] using hs

theorem CompareFields.scan_b {f : ℤ → Cell} {a b : ℤ} {na nb i j : ℕ}
    (hf : CompareFields f a b na nb) (hj : j ≤ nb) :
    MachineRun compareTable (compareConfig (progress f a b i j) (b + 1) .scanB) j
      (compareConfig (progress f a b i j) (b + j + 1) .scanB) := by
  have hs := scan_right compareTable (progress f a b i j) (b + 1) .scanB j (by
    intro k hk
    have he : b + 1 + (k : ℤ) = b + k + 1 := by omega
    simp only [he, compareTable, progress_atom, hf.bStroke k (hk.trans_le hj),
      hf.b_marked hk, ↓reduceIte])
  simpa only [add_right_comm] using hs

theorem CompareFields.scan_b_end {f : ℤ → Cell} {a b : ℤ} {na nb i j : ℕ}
    (hf : CompareFields f a b na nb) (hj : j ≤ nb) :
    MachineRun compareTable (compareConfig (progress f a b i j) (b + 1) .scanBEnd) j
      (compareConfig (progress f a b i j) (b + j + 1) .scanBEnd) := by
  have hs := scan_right compareTable (progress f a b i j) (b + 1) .scanBEnd j (by
    intro k hk
    have he : b + 1 + (k : ℤ) = b + k + 1 := by omega
    simp only [he, compareTable, progress_atom, hf.bStroke k (hk.trans_le hj),
      hf.b_marked hk, ↓reduceIte, and_self])
  simpa only [add_right_comm] using hs

theorem CompareFields.mark_a {f : ℤ → Cell} {a b : ℤ} {na nb i j : ℕ}
    (hf : CompareFields f a b na nb) (hi : i < na) (hj : j ≤ nb) :
    MachineRun compareTable (compareConfig (progress f a b i j) (a + i + 1) .scanA) 1
      (compareConfig (progress f a b (i + 1) j) (a + i) .seekB) := by
  have hs := MachineRun.single (δ := compareTable) (q := .seekB)
    (s := setMark (progress f a b i j (a + i + 1))) (right := false)
    (c := compareConfig (progress f a b i j) (a + i + 1) .scanA)
    (by simp only [compareTable, setMark, progress_atom,
          hf.aStroke i hi, hf.a_unmarked hi hj, Bool.false_eq_true, ↓reduceIte])
  simpa only [compareConfig, Configuration.step, progress_next_a, direction,
    Bool.false_eq_true, ↓reduceIte, add_neg_cancel_right] using hs

theorem CompareFields.mark_b {f : ℤ → Cell} {a b : ℤ} {na nb i j : ℕ}
    (hf : CompareFields f a b na nb) (hj : j < nb) :
    MachineRun compareTable (compareConfig (progress f a b i j) (b + j + 1) .scanB) 1
      (compareConfig (progress f a b i (j + 1)) (b + j + 2) .seekA) := by
  have hs := MachineRun.single (δ := compareTable) (q := .seekA)
    (s := setMark (progress f a b i j (b + j + 1))) (right := true)
    (c := compareConfig (progress f a b i j) (b + j + 1) .scanB)
    (by simp only [compareTable, setMark, progress_atom,
          hf.bStroke j hj, hf.b_unmarked hj, Bool.false_eq_true, ↓reduceIte])
  simp only [compareConfig, Configuration.step] at hs
  rw [progress_next_b] at hs
  simpa only [compareConfig, direction, Bool.true_eq, ↓reduceIte, add_assoc,
    Int.reduceAdd] using hs

theorem CompareFields.round {f : ℤ → Cell} {a b : ℤ} {na nb k : ℕ}
    (hf : CompareFields f a b na nb) (ha : k < na) (hb : k < nb) :
    MachineRun compareTable (compareConfig (progress f a b k k) (a + 1) .scanA)
      (k + 1 + ((a + k) - b).toNat + 1 + k + 1 + (a - (b + k + 2)).toNat + 1)
      (compareConfig (progress f a b (k + 1) (k + 1)) (a + 1) .scanA) := by
  have hsep := hf.separated
  have seekB := seek_left_to compareTable (progress f a b (k + 1) k) Cell.candidate
    .seekB .scanB (a + k) b (by omega)
    (by intro z; simpa using hf.candidate z) (by intro c; rfl)
  have seekA := seek_right_to compareTable (progress f a b (k + 1) (k + 1)) Cell.source
    .seekA .scanA (b + k + 2) a (by omega)
    (by intro z; simpa using hf.source z) (by intro c; rfl)
  simpa only [Nat.add_assoc] using
    (((((hf.scan_a (j := k) ha.le).append (hf.mark_a ha hb.le)).append seekB).append
      (hf.scan_b (i := k + 1) hb.le)).append (hf.mark_b hb)).append seekA

end MindFormal.A595Paper
