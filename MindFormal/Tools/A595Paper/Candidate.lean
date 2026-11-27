import MindFormal.Tools.A595Paper.PaperTracks
import MindFormal.Tools.A595Paper.MarkedScans

set_option linter.style.header false

namespace MindFormal.A595Paper

abbrev norConfig (data : ℤ → Atom) (current source candidate : Option ℤ)
    (h : ℤ) (q : NorState) : Configuration NorState Cell :=
  ⟨⟨paperCells data current source candidate, h⟩, q⟩

theorem mark_candidate (data : ℤ → Atom) (current : Option ℤ) (a b : ℤ) (access : Access)
    (hreg : data b = .register) :
    MachineRun norTable (norConfig data current (some a) none b (.nextCandidate access)) 1
      (norConfig data current (some a) (some b) (b + 1) (.seekSource access)) := by
  have hs := MachineRun.single (δ := norTable) (q := .seekSource access)
    (s := {(paperCells data current (some a) none b) with candidate := true}) (right := true)
    (c := norConfig data current (some a) none b (.nextCandidate access))
    (by simp only [norTable, paperCells_atom, hreg, ↓reduceIte])
  simp only [norConfig, Configuration.step] at hs
  rw [paperCells_set_candidate] at hs
  exact hs

theorem candidate_compare {data : ℤ → Atom} (current : Option ℤ) {a b : ℤ} {na nb L : ℕ}
    (access : Access) (ha : UnaryField data a na) (hb : UnaryField data b nb)
    (hreg : data b = .register) (hsep : b + nb + 1 < a)
    (hb0 : 0 ≤ b) (hL : a + na + 2 ≤ L) :
    ∃ n, n ≤ 8 * (L + 1)^2 + L + 2 ∧
      MachineRun norTable (norConfig data current (some a) none b (.nextCandidate access)) n
        (norConfig data current (some a) (some b) (b + nb + 2)
          (.compare access (.finish (decide (na = nb))))) := by
  have mark := mark_candidate data current a b access hreg
  have seek := seek_right_to norTable (paperCells data current (some a) (some b)) Cell.source
    (.seekSource access) (.compare access .scanA) (b + 1) a (by omega)
    (fun z ↦ paperCells_source _ _ _ _ _) (by intro c; rfl)
  obtain ⟨n, hn, run⟩ := nor_compare_correct
    (paper_compare_fields current ha hb hsep) hb0 hL access
  refine ⟨_, ?_, (mark.append seek).append run⟩
  have hd : ((a - (b + 1)).toNat : ℤ) = a - (b + 1) :=
    Int.toNat_of_nonneg (by omega)
  omega

theorem reject_candidate (data : ℤ → Atom) (current : Option ℤ) (a b : ℤ) (nb : ℕ)
    (access : Access) :
    MachineRun norTable
      (norConfig data current (some a) (some b) (b + nb + 2) (.compare access (.finish false)))
      (nb + 3)
      (norConfig data current (some a) none (b + 1) (.nextCandidate access)) := by
  have first : MachineRun norTable
      (norConfig data current (some a) (some b) (b + nb + 2) (.compare access (.finish false))) 1
      (norConfig data current (some a) (some b) (b + nb + 1) (.rejectBack access)) := by
    have hs := MachineRun.single (δ := norTable) (q := .rejectBack access)
      (s := paperCells data current (some a) (some b) (b + nb + 2)) (right := false)
      (c := norConfig data current (some a) (some b) (b + nb + 2)
        (.compare access (.finish false))) rfl
    simpa [norConfig, step_same_data, direction, add_assoc] using hs
  have back := scan_to_left norTable (paperCells data current (some a) (some b)) Cell.candidate
    (.rejectBack access) (b + nb + 1) b (by omega)
    (fun z ↦ paperCells_candidate _ _ _ _ _) (by intro c hc; simp [norTable, hc])
  have clear : MachineRun norTable
      (norConfig data current (some a) (some b) b (.rejectBack access)) 1
      (norConfig data current (some a) none (b + 1) (.nextCandidate access)) := by
    have hs := MachineRun.single (δ := norTable) (q := .nextCandidate access)
      (s := {(paperCells data current (some a) (some b) b) with candidate := false}) (right := true)
      (c := norConfig data current (some a) (some b) b (.rejectBack access))
      (by simp [norTable])
    simp only [norConfig, Configuration.step] at hs
    rw [paperCells_clear_candidate] at hs
    exact hs
  have run := (first.append back).append clear
  have hd : (b + (nb : ℤ) + 1 - b).toNat = nb + 1 := by omega
  simpa only [hd, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using run

end MindFormal.A595Paper
