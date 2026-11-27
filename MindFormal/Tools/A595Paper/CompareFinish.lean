import MindFormal.Tools.A595Paper.CompareRound

set_option linter.style.header false

namespace MindFormal.A595Paper

theorem CompareFields.finish_a {f : ℤ → Cell} {a b : ℤ} {na nb : ℕ}
    (hf : CompareFields f a b na nb) (hab : na ≤ nb) :
    MachineRun compareTable (compareConfig (progress f a b na na) (a + 1) .scanA)
      (na + 1 + (a + na - b).toNat + 1 + na + 1 +
        ((a - (b + na + 2)).toNat + 1 + na + 1 + (a + na - b).toNat + 1 + nb + 1))
      (compareConfig f (b + nb + 2) (.finish (decide (na = nb)))) := by
  have hsep := hf.separated
  have leaveA : MachineRun compareTable
      (compareConfig (progress f a b na na) (a + na + 1) .scanA) 1
      (compareConfig (progress f a b na na) (a + na) .seekBEnd) := by
    have hs := MachineRun.single (δ := compareTable) (q := .seekBEnd)
      (s := progress f a b na na (a + na + 1)) (right := false)
      (c := compareConfig (progress f a b na na) (a + na + 1) .scanA)
      (by simp only [compareTable, progress_atom, hf.aEnd, ↓reduceIte])
    simpa [step_same_data, compareConfig, direction] using hs
  have seekB := seek_left_to compareTable (progress f a b na na) Cell.candidate
    .seekBEnd .scanBEnd (a + na) b (by omega)
    (by intro z; simpa using hf.candidate z) (by intro c; rfl)
  have leaveB : MachineRun compareTable
      (compareConfig (progress f a b na na) (b + na + 1) .scanBEnd) 1
      (compareConfig (progress f a b na na) (b + na + 2)
        (.restoreSeekA (decide (na = nb)))) := by
    have hδ : compareTable .scanBEnd (progress f a b na na (b + na + 1)) =
        some (.restoreSeekA (decide (na = nb)), progress f a b na na (b + na + 1), true) := by
      by_cases he : na = nb
      · subst nb
        simp [compareTable, hf.bEnd]
      · have hlt : na < nb := by omega
        simp [compareTable, hf.bStroke na hlt, hf.b_unmarked (i := na) hlt, he]
    have hs := MachineRun.single
      (c := compareConfig (progress f a b na na) (b + na + 1) .scanBEnd) hδ
    simpa [step_same_data, compareConfig, direction, add_assoc] using hs
  have restore := hf.restore le_rfl hab (decide (na = nb)) (b + na + 2) (by omega)
  simpa only [Nat.add_assoc] using
    ((((hf.scan_a (j := na) le_rfl).append leaveA).append seekB).append
      (hf.scan_b_end (i := na) hab)).append (leaveB.append restore)

theorem CompareFields.finish_b {f : ℤ → Cell} {a b : ℤ} {na nb : ℕ}
    (hf : CompareFields f a b na nb) (hab : nb < na) :
    MachineRun compareTable (compareConfig (progress f a b nb nb) (a + 1) .scanA)
      (nb + 1 + (a + nb - b).toNat + 1 + nb + 1 +
        ((a - (b + nb + 2)).toNat + 1 + na + 1 + (a + na - b).toNat + 1 + nb + 1))
      (compareConfig f (b + nb + 2) (.finish false)) := by
  have hsep := hf.separated
  have seekB := seek_left_to compareTable (progress f a b (nb + 1) nb) Cell.candidate
    .seekB .scanB (a + nb) b (by omega)
    (by intro z; simpa using hf.candidate z) (by intro c; rfl)
  have leaveB : MachineRun compareTable
      (compareConfig (progress f a b (nb + 1) nb) (b + nb + 1) .scanB) 1
      (compareConfig (progress f a b (nb + 1) nb) (b + nb + 2) (.restoreSeekA false)) := by
    have hs := MachineRun.single (δ := compareTable) (q := .restoreSeekA false)
      (s := progress f a b (nb + 1) nb (b + nb + 1)) (right := true)
      (c := compareConfig (progress f a b (nb + 1) nb) (b + nb + 1) .scanB)
      (by simp only [compareTable, progress_atom, hf.bEnd, ↓reduceIte])
    simpa [step_same_data, compareConfig, direction, add_assoc] using hs
  have restore := hf.restore (by omega : nb + 1 ≤ na) le_rfl false (b + nb + 2) (by omega)
  simpa only [Nat.add_assoc] using
    ((((hf.scan_a (j := nb) hab.le).append (hf.mark_a hab le_rfl)).append seekB).append
      (hf.scan_b (i := nb + 1) le_rfl)).append (leaveB.append restore)

end MindFormal.A595Paper
