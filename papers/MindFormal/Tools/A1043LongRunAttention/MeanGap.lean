/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/
import MindFormal.Tools.A1043LongRunAttention.Reference
set_option linter.style.header false

/-! Paper 2, long-run attention, (27): the mean gap does not decide retention. With
`e^{−νρ} = 1/2`, `T_off = 0`, `T_att = 1/2`, `x₀ = 1/2`, `x_need = 1/8`, an item visited at
`0, 2ρ, 4ρ, …` (word `1212…`) and an item visited at `0, ρ, 4ρ, 5ρ, 8ρ, …` (word `11221122…`)
both receive two visits in every period `4ρ`, so the same mean gap `2ρ`; the first reference never
falls below `1/6`, the second is `13/128 < 1/8` at `8ρ`. -/

namespace MindFormal.A1043LongRunAttention
noncomputable section
open Set

/-- Visits on the grid `kρ` are at least `ρ` apart. -/
theorem grid_separated {ρ : ℝ} (hρ : 0 < ρ) {V : Set ℝ} (hV : ∀ υ ∈ V, ∃ k : ℕ, υ = k * ρ) :
    ∀ υ ∈ V, ∀ υ' ∈ V, υ ≠ υ' → ρ ≤ |υ - υ'| := by
  intro υ hυ υ' hυ' hne
  obtain ⟨a, rfl⟩ := hV υ hυ
  obtain ⟨b, rfl⟩ := hV υ' hυ'
  have hab : a ≠ b := fun h ↦ hne (by rw [h])
  rw [← sub_mul, abs_mul, abs_of_pos hρ]
  have : (1 : ℝ) ≤ |(a : ℝ) - b| := by
    rcases lt_or_gt_of_ne hab with h | h
    · have : (a : ℝ) + 1 ≤ b := by exact_mod_cast h
      rw [abs_sub_comm, abs_of_pos (by linarith)]; linarith
    · have : (b : ℝ) + 1 ≤ a := by exact_mod_cast h
      rw [abs_of_pos (by linarith)]; linarith
  nlinarith

/-- The balanced visits `2jρ`. -/
def balVisits (ρ : ℝ) : Set ℝ := Set.range fun j : ℕ ↦ ((2 * j : ℕ) : ℝ) * ρ

/-- The burst visits `4jρ` and `(4j + 1)ρ`. -/
def burVisits (ρ : ℝ) : Set ℝ :=
  Set.range (fun j : ℕ ↦ ((4 * j : ℕ) : ℝ) * ρ) ∪ Set.range fun j : ℕ ↦ ((4 * j + 1 : ℕ) : ℝ) * ρ

theorem balVisits_grid (ρ : ℝ) : ∀ υ ∈ balVisits ρ, ∃ k : ℕ, υ = k * ρ := by
  rintro _ ⟨j, rfl⟩; exact ⟨2 * j, rfl⟩

theorem burVisits_grid (ρ : ℝ) : ∀ υ ∈ burVisits ρ, ∃ k : ℕ, υ = k * ρ := by
  rintro _ (⟨j, rfl⟩ | ⟨j, rfl⟩)
  · exact ⟨4 * j, rfl⟩
  · exact ⟨4 * j + 1, rfl⟩

/-- A grid point `kρ` is a balanced visit exactly when `k` is even. -/
theorem mem_balVisits {ρ : ℝ} (hρ : 0 < ρ) (k : ℕ) : (k : ℝ) * ρ ∈ balVisits ρ ↔ k % 2 = 0 := by
  constructor
  · rintro ⟨j, hj⟩
    have : ((2 * j : ℕ) : ℝ) = k := mul_right_cancel₀ hρ.ne' hj
    have : 2 * j = k := by exact_mod_cast this
    omega
  · intro h; exact ⟨k / 2, by simp only; rw [show 2 * (k / 2) = k by omega]⟩

/-- A grid point `kρ` is a burst visit exactly when `k mod 4 < 2`. -/
theorem mem_burVisits {ρ : ℝ} (hρ : 0 < ρ) (k : ℕ) : (k : ℝ) * ρ ∈ burVisits ρ ↔ k % 4 < 2 := by
  constructor
  · rintro (⟨j, hj⟩ | ⟨j, hj⟩)
    · have : ((4 * j : ℕ) : ℝ) = k := mul_right_cancel₀ hρ.ne' hj
      have : 4 * j = k := by exact_mod_cast this
      omega
    · have : ((4 * j + 1 : ℕ) : ℝ) = k := mul_right_cancel₀ hρ.ne' hj
      have : 4 * j + 1 = k := by exact_mod_cast this
      omega
  · intro h
    rcases Nat.lt_succ_iff_lt_or_eq.mp h with h0 | h1
    · left; exact ⟨k / 4, by simp only; rw [show 4 * (k / 4) = k by omega]⟩
    · right; exact ⟨k / 4, by simp only; rw [show 4 * (k / 4) + 1 = k by omega]⟩

/-- **Equal visit rates.** Both visit sets repeat with period `4ρ`, and each has exactly the two
visits `0, 2ρ` (balanced) or `0, ρ` (burst) among the grid points of `[0, 4ρ)`. -/
theorem visit_rates {ρ : ℝ} (hρ : 0 < ρ) :
    (∀ k : ℕ, ((k : ℝ) * ρ ∈ balVisits ρ ↔ ((k + 4 : ℕ) : ℝ) * ρ ∈ balVisits ρ) ∧
      ((k : ℝ) * ρ ∈ burVisits ρ ↔ ((k + 4 : ℕ) : ℝ) * ρ ∈ burVisits ρ)) ∧
    (∀ k : ℕ, k < 4 → ((k : ℝ) * ρ ∈ balVisits ρ ↔ k = 0 ∨ k = 2) ∧
      ((k : ℝ) * ρ ∈ burVisits ρ ↔ k = 0 ∨ k = 1)) := by
  refine ⟨fun k ↦ ?_, fun k hk ↦ ?_⟩
  · rw [mem_balVisits hρ, mem_balVisits hρ, mem_burVisits hρ, mem_burVisits hρ]
    omega
  · rw [mem_balVisits hρ, mem_burVisits hρ]
    omega

/-- No grid point strictly between two grid points `aρ < bρ` with every index between failing. -/
theorem none_between {ρ : ℝ} (hρ : 0 < ρ) {V : Set ℝ} (hV : ∀ υ ∈ V, ∃ k : ℕ, υ = k * ρ)
    {a b : ℕ} (hgap : ∀ k : ℕ, a < k → k < b → (k : ℝ) * ρ ∉ V) :
    ∀ w ∈ V, w ∉ Ioo ((a : ℝ) * ρ) ((b : ℝ) * ρ) := by
  intro w hw hwI
  obtain ⟨k, rfl⟩ := hV w hw
  have h1 : (a : ℝ) < k := lt_of_mul_lt_mul_right hwI.1 hρ.le
  have h2 : (k : ℝ) < b := lt_of_mul_lt_mul_right hwI.2 hρ.le
  exact hgap k (by exact_mod_cast h1) (by exact_mod_cast h2) hw

variable {ν ρ : ℝ}

/-- **The balanced item is kept:** its reference never falls below `1/6 > 1/8`. -/
theorem balanced_kept (hν : 0 < ν) (hρ : 0 < ρ) (hhalf : Real.exp (-ν * ρ) = 1 / 2) :
    ∀ t, 0 ≤ t → 1 / 6 ≤ refRet ν 0 (1 / 2) (1 / 2) (visitPulse ρ (balVisits ρ)) t := by
  set V := balVisits ρ
  set x := refRet ν 0 (1 / 2) (1 / 2) (visitPulse ρ V)
  have hsep := grid_separated hρ (balVisits_grid ρ)
  have hV := separated_countable hρ hsep
  have he2 : Real.exp (ν * ρ) = 2 := by
    have := Real.exp_neg (ν * ρ); rw [show -(ν * ρ) = -ν * ρ by ring, hhalf] at this
    have h := (inv_eq_iff_eq_inv.mp this.symm); norm_num at h; linarith
  have hvis : ∀ j : ℕ, 1 / 6 ≤ x (((2 * j : ℕ) : ℝ) * ρ) := by
    intro j
    induction j with
    | zero => simp [x, refRet, expConv_zero]; norm_num
    | succ j ih =>
      have hg := refRet_gap (Toff := 0) (Tatt := 1 / 2) (x₀ := 1 / 2) hν hρ hV hsep
        (υ := ((2 * j : ℕ) : ℝ) * ρ) (υ' := ((2 * (j + 1) : ℕ) : ℝ) * ρ) ⟨j, rfl⟩ ⟨j + 1, rfl⟩
        (by push_cast; nlinarith) (none_between hρ (balVisits_grid ρ) (fun k hk1 hk2 ↦ by
          rw [mem_balVisits hρ]; omega))
      have hd : ((2 * (j + 1) : ℕ) : ℝ) * ρ - ((2 * j : ℕ) : ℝ) * ρ = 2 * ρ := by push_cast; ring
      have hexp : Real.exp (-ν * (2 * ρ)) = 1 / 4 := by
        rw [show -ν * (2 * ρ) = -ν * ρ + -ν * ρ by ring, Real.exp_add, hhalf]; norm_num
      rw [hd, hexp, he2] at hg
      change x _ - 0 = _ at hg
      have : x (((2 * (j + 1) : ℕ) : ℝ) * ρ) = 1 / 4 * (x (((2 * j : ℕ) : ℝ) * ρ) + 1 / 2) := by
        linarith
      rw [this]; linarith
  intro t ht
  set j := ⌊t / (2 * ρ)⌋₊
  have hj1 : ((2 * j : ℕ) : ℝ) * ρ ≤ t := by
    have := Nat.floor_le (div_nonneg ht (by positivity : (0 : ℝ) ≤ 2 * ρ))
    rw [le_div_iff₀ (by positivity)] at this
    push_cast; linarith
  have hj2 : t < ((2 * (j + 1) : ℕ) : ℝ) * ρ := by
    have := Nat.lt_floor_add_one (t / (2 * ρ))
    rw [div_lt_iff₀ (by positivity)] at this
    push_cast; linarith
  by_cases hon : t < ((2 * j : ℕ) : ℝ) * ρ + ρ
  · have h := refRet_on_ge (Toff := 0) (Tatt := 1 / 2) (x₀ := 1 / 2) hν hV ⟨j, rfl⟩ hj1 hon
    exact le_trans (le_min (hvis j) (by norm_num)) h
  · have h := refRet_off_ge (ρ := ρ) (V := V) (Toff := 0) (Tatt := 1 / 2) (x₀ := 1 / 2) hν hV
      (by norm_num) (by norm_num) ht hj2.le (fun u hu ↦ by
        unfold visitPulse
        simp only [ite_eq_right_iff, one_ne_zero, imp_false]
        rintro ⟨w, ⟨i, rfl⟩, hwu, huw⟩
        have hi1 : (i : ℝ) * (2 * ρ) ≤ u := by push_cast at hwu; linarith
        have hu1 : u < ((j : ℝ) + 1) * (2 * ρ) := by push_cast at hu; linarith [hu.2]
        have hu2 : (j : ℝ) * (2 * ρ) + ρ ≤ u := by push_cast at hon; linarith [hu.1]
        have huw' : u < (i : ℝ) * (2 * ρ) + ρ := by push_cast at huw; linarith
        have hij : i < j + 1 := by
          have : (i : ℝ) < j + 1 := lt_of_mul_lt_mul_right (hi1.trans_lt hu1) (by positivity)
          exact_mod_cast this
        have hji : j < i + 1 := by
          have : (j : ℝ) < i + 1 := by
            have : (j : ℝ) * (2 * ρ) < (i : ℝ) * (2 * ρ) := by linarith
            have := lt_of_mul_lt_mul_right this (by positivity)
            linarith
          exact_mod_cast this
        have hij' : i = j := by omega
        subst hij'
        linarith)
    exact (hvis (j + 1)).trans h

/-- **The burst item is lost:** at `8ρ` its reference is `13/128 < 1/8`. -/
theorem burst_lost (hν : 0 < ν) (hρ : 0 < ρ) (hhalf : Real.exp (-ν * ρ) = 1 / 2) :
    refRet ν 0 (1 / 2) (1 / 2) (visitPulse ρ (burVisits ρ)) ((8 : ℕ) * ρ) = 13 / 128 := by
  set V := burVisits ρ
  set x := refRet ν 0 (1 / 2) (1 / 2) (visitPulse ρ V)
  have hsep := grid_separated hρ (burVisits_grid ρ)
  have hV := separated_countable hρ hsep
  have he2 : Real.exp (ν * ρ) = 2 := by
    have := Real.exp_neg (ν * ρ); rw [show -(ν * ρ) = -ν * ρ by ring, hhalf] at this
    have h := (inv_eq_iff_eq_inv.mp this.symm); norm_num at h; linarith
  have hmem : ∀ k : ℕ, k % 4 < 2 → (k : ℝ) * ρ ∈ V := fun k hk ↦ (mem_burVisits hρ k).mpr hk
  have step : ∀ a b : ℕ, a < b → a % 4 < 2 → b % 4 < 2 →
      (∀ k : ℕ, a < k → k < b → ¬ k % 4 < 2) →
      x ((b : ℕ) * ρ) = Real.exp (-ν * ρ) ^ (b - a) * (x ((a : ℕ) * ρ) + 1 / 2) := by
    intro a b hab ha hb hgap
    have hab' : (a : ℝ) < b := by exact_mod_cast hab
    have hg := refRet_gap (Toff := 0) (Tatt := 1 / 2) (x₀ := 1 / 2) hν hρ hV hsep
      (hmem a ha) (hmem b hb) (by nlinarith)
      (none_between hρ (burVisits_grid ρ) (fun k hk1 hk2 hk ↦ hgap k hk1 hk2
        ((mem_burVisits hρ k).mp hk)))
    rw [he2] at hg
    have hd : (b : ℝ) * ρ - a * ρ = ((b - a : ℕ) : ℝ) * ρ := by
      rw [Nat.cast_sub hab.le]; ring
    rw [hd, show -ν * (((b - a : ℕ) : ℝ) * ρ) = ((b - a : ℕ) : ℝ) * (-ν * ρ) by ring,
      Real.exp_nat_mul] at hg
    change x _ - 0 = _ at hg
    linarith
  have h0 : x ((0 : ℕ) * ρ) = 1 / 2 := by simp [x, refRet, expConv_zero]
  have h1 := step 0 1 (by norm_num) (by norm_num) (by norm_num) (by intro k; omega)
  have h4 := step 1 4 (by norm_num) (by norm_num) (by norm_num) (by intro k; omega)
  have h5 := step 4 5 (by norm_num) (by norm_num) (by norm_num) (by intro k; omega)
  have h8 := step 5 8 (by norm_num) (by norm_num) (by norm_num) (by intro k; omega)
  rw [hhalf] at h1 h4 h5 h8
  norm_num at h0 h1 h4 h5 h8 ⊢
  rw [h8, h5, h4, h1, h0]
  norm_num

end
end MindFormal.A1043LongRunAttention
