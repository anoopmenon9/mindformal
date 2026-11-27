import MindFormal.Tools.A595Paper.Candidate

set_option linter.style.header false

namespace MindFormal.A595Paper

/-- Data conditions for a bank of unary register records. In particular,
the gaps contain no extra register or instruction delimiter. These are
encoding conditions, not a supplied interpreter or successful execution. -/
structure RegisterChain (data : ℤ → Atom) (pos : ℕ → ℤ) (R : ℕ) : Prop where
  nonnegative : ∀ r < R, 0 ≤ pos r
  register : ∀ r < R, data (pos r) = .register
  field : ∀ r < R, UnaryField data (pos r) r
  ordered : ∀ r, r + 1 < R → pos r + 1 ≤ pos (r + 1)
  gap : ∀ r, r + 1 < R → ∀ z, pos r < z → z < pos (r + 1) →
    data z ≠ .register ∧ data z ≠ .instruction

theorem RegisterChain.advance_candidate {data : ℤ → Atom} {pos : ℕ → ℤ} {R : ℕ}
    (bank : RegisterChain data pos R) (current : Option ℤ) (a : ℤ) (access : Access)
    (r : ℕ) (hr : r + 1 < R) :
    MachineRun norTable
      (norConfig data current (some a) none (pos r + 1) (.nextCandidate access))
      (pos (r + 1) - (pos r + 1)).toNat
      (norConfig data current (some a) none (pos (r + 1)) (.nextCandidate access)) := by
  have hord := bank.ordered r hr
  have hd : ((pos (r + 1) - (pos r + 1)).toNat : ℤ) = pos (r + 1) - (pos r + 1) :=
    Int.toNat_of_nonneg (by omega)
  have run := scan_right norTable (paperCells data current (some a) none) (pos r + 1)
    (.nextCandidate access) (pos (r + 1) - (pos r + 1)).toNat (by
      intro k hk
      obtain ⟨hg, hi⟩ := bank.gap r hr (pos r + 1 + k) (by omega) (by omega)
      simp only [norTable, paperCells_atom, hg, hi, ↓reduceIte])
  have he : pos r + 1 + ((pos (r + 1) - (pos r + 1)).toNat : ℤ) = pos (r + 1) := by omega
  simpa only [he] using run

theorem RegisterChain.search_prefix {data : ℤ → Atom} {pos : ℕ → ℤ} {R : ℕ}
    (bank : RegisterChain data pos R) (current : Option ℤ) {a : ℤ} {m L : ℕ}
    (access : Access) (source : UnaryField data a m) (hm : m < R)
    (hsep : ∀ r < R, pos r + r + 1 < a) (hL : a + m + 2 ≤ L)
    (k : ℕ) (hk : k ≤ m) :
    ∃ n, n ≤ k * (12 * (L + 1)^2) ∧
      MachineRun norTable
        (norConfig data current (some a) none (pos 0) (.nextCandidate access)) n
        (norConfig data current (some a) none (pos k) (.nextCandidate access)) := by
  induction k with
  | zero => exact ⟨0, by simp, .nil _⟩
  | succ k ih =>
    obtain ⟨n, hn, run⟩ := ih (by omega)
    have hkR : k < R := by omega
    have hnext : k + 1 < R := by omega
    obtain ⟨j, hj, compare⟩ := candidate_compare current access source (bank.field k hkR)
      (bank.register k hkR) (hsep k hkR) (bank.nonnegative k hkR) hL
    have hne : m ≠ k := by omega
    simp only [hne, decide_false] at compare
    have reject := reject_candidate data current a (pos k) k access
    have next := bank.advance_candidate current a access k hnext
    have hb0 := bank.nonnegative k hkR
    have hnext0 := bank.nonnegative (k + 1) hnext
    have hsep0 := hsep k hkR
    have hsep1 := hsep (k + 1) hnext
    have hord := bank.ordered k hnext
    have hd : ((pos (k + 1) - (pos k + 1)).toNat : ℤ) =
        pos (k + 1) - (pos k + 1) := Int.toNat_of_nonneg (by omega)
    have hgap : (pos (k + 1) - (pos k + 1)).toNat ≤ L := by omega
    have hkL : k ≤ L := by omega
    refine ⟨_, ?_, ((run.append compare).append reject).append next⟩
    nlinarith

/-- Search visits each candidate in order, restores both address fields
after each comparison, and reaches the requested register. -/
theorem RegisterChain.search {data : ℤ → Atom} {pos : ℕ → ℤ} {R : ℕ}
    (bank : RegisterChain data pos R) (current : Option ℤ) {a : ℤ} {m L : ℕ}
    (access : Access) (source : UnaryField data a m) (hm : m < R)
    (hsep : ∀ r < R, pos r + r + 1 < a) (hL : a + m + 2 ≤ L) :
    ∃ n, n ≤ (m + 1) * (12 * (L + 1)^2) ∧
      MachineRun norTable
        (norConfig data current (some a) none (pos 0) (.nextCandidate access)) n
        (norConfig data current (some a) (some (pos m)) (pos m + m + 2)
          (.compare access (.finish true))) := by
  obtain ⟨n, hn, run⟩ := bank.search_prefix current access source hm hsep hL m le_rfl
  obtain ⟨j, hj, compare⟩ := candidate_compare current access source (bank.field m hm)
    (bank.register m hm) (hsep m hm) (bank.nonnegative m hm) hL
  simp only [decide_true] at compare
  refine ⟨_, ?_, run.append compare⟩
  nlinarith

end MindFormal.A595Paper
