import MindFormal.Tools.A595Paper.CompareFinish

set_option linter.style.header false

/-! A comparison of two unary address fields uses a fixed finite table,
restores the entire paper, returns their actual equality, and takes at most
`20 * (L + 1)^2` single-square tape transitions. No address is held by the
control or interpreted by the physical world. -/
namespace MindFormal.A595Paper

theorem CompareFields.round_bound {f : ℤ → Cell} {a b : ℤ} {na nb k L : ℕ}
    (hf : CompareFields f a b na nb) (hb : 0 ≤ b) (hL : a + na + 2 ≤ L)
    (ha : k < na) (hk : k < nb) :
    k + 1 + ((a + k) - b).toNat + 1 + k + 1 + (a - (b + k + 2)).toNat + 1 ≤
      4 * (L + 1) := by
  have hsep := hf.separated
  have h1 : ((a + k - b).toNat : ℤ) = a + k - b := Int.toNat_of_nonneg (by omega)
  have h2 : ((a - (b + k + 2)).toNat : ℤ) = a - (b + k + 2) :=
    Int.toNat_of_nonneg (by omega)
  omega

theorem CompareFields.rounds {f : ℤ → Cell} {a b : ℤ} {na nb L : ℕ}
    (hf : CompareFields f a b na nb) (hb : 0 ≤ b) (hL : a + na + 2 ≤ L)
    (k : ℕ) (ha : k ≤ na) (hk : k ≤ nb) :
    ∃ n, n ≤ k * (4 * (L + 1)) ∧
      MachineRun compareTable (compareConfig f (a + 1) .scanA) n
        (compareConfig (progress f a b k k) (a + 1) .scanA) := by
  induction k with
  | zero =>
    exact ⟨0, by simp, by
      simpa using MachineRun.nil (δ := compareTable) (compareConfig f (a + 1) .scanA)⟩
  | succ k ih =>
    obtain ⟨n, hn, run⟩ := ih (by omega) (by omega)
    have hka : k < na := by omega
    have hkb : k < nb := by omega
    have tail := hf.round hka hkb
    have bill := hf.round_bound hb hL hka hkb
    refine ⟨_, ?_, run.append tail⟩
    nlinarith

theorem CompareFields.finish_bound {f : ℤ → Cell} {a b : ℤ} {na nb k L : ℕ}
    (hf : CompareFields f a b na nb) (hb : 0 ≤ b) (hL : a + na + 2 ≤ L)
    (hka : k ≤ na) (hkb : k ≤ nb) :
    k + 1 + (a + k - b).toNat + 1 + k + 1 +
      ((a - (b + k + 2)).toNat + 1 + na + 1 + (a + na - b).toNat + 1 + nb + 1) ≤
        8 * (L + 1) := by
  have hsep := hf.separated
  have h1 : ((a + k - b).toNat : ℤ) = a + k - b := Int.toNat_of_nonneg (by omega)
  have h2 : ((a - (b + k + 2)).toNat : ℤ) = a - (b + k + 2) :=
    Int.toNat_of_nonneg (by omega)
  have h3 : ((a + na - b).toNat : ℤ) = a + na - b := Int.toNat_of_nonneg (by omega)
  omega

/-- The ordinary unary address comparator is an algorithm proved here,
not an interpreter assumption handed to the physical template. -/
theorem compare_correct {f : ℤ → Cell} {a b : ℤ} {na nb L : ℕ}
    (hf : CompareFields f a b na nb) (hb : 0 ≤ b) (hL : a + na + 2 ≤ L) :
    ∃ n, n ≤ 8 * (L + 1)^2 ∧
      MachineRun compareTable (compareConfig f (a + 1) .scanA) n
        (compareConfig f (b + nb + 2) (.finish (decide (na = nb)))) := by
  have hsep := hf.separated
  have haL : na ≤ L := by omega
  have hbL : nb ≤ L := by omega
  by_cases hab : na ≤ nb
  · obtain ⟨n, hn, run⟩ := hf.rounds hb hL na le_rfl hab
    have tail := hf.finish_a hab
    have bill := hf.finish_bound hb hL le_rfl hab
    refine ⟨_, ?_, run.append tail⟩
    have hmul := Nat.mul_le_mul_right (4 * (L + 1)) haL
    nlinarith
  · have hba : nb < na := by omega
    obtain ⟨n, hn, run⟩ := hf.rounds hb hL nb hba.le le_rfl
    have tail := hf.finish_b hba
    have bill := hf.finish_bound hb hL hba.le le_rfl
    have hne : na ≠ nb := by omega
    have hrun := run.append tail
    simp only [show decide (na = nb) = false by simp [hne]]
    refine ⟨_, ?_, hrun⟩
    · have hmul := Nat.mul_le_mul_right (4 * (L + 1)) hbL
      nlinarith

end MindFormal.A595Paper
