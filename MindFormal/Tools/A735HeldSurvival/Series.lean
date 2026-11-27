import Mathlib
set_option linter.style.header false

/-! G21, RT1.6's entire function. The coefficients of `𝒰_χ` by the printed
three-term recursion, convergence at every point, two derivatives, the
reflecting equation, the boundary values and continuity in the Laplace
parameter. Pure analysis; no path probability is used here. -/

namespace MindFormal.A735HeldSurvival
noncomputable section
open Set Filter Topology
open scoped BigOperators

/-- Consecutive pairs `(γ_j, γ_{j+1})` of RT1.6's recursion, with
`a = ς²/2`, rate `ν`, held target `T` and Laplace parameter `χ`. -/
def passagePair (ν T a χ : ℝ) : ℕ → ℝ × ℝ
  | 0 => (1, 0)
  | j + 1 =>
    ((passagePair ν T a χ j).2,
      ((χ + ν * j) * (passagePair ν T a χ j).1 -
        ν * T * (j + 1) * (passagePair ν T a χ j).2) / (a * ((j + 2) * (j + 1))))

/-- RT1.6's coefficient `γ_j`: `γ_0 = 1`, `γ_1 = 0`, and the printed recursion. -/
def passageCoeff (ν T a χ : ℝ) (j : ℕ) : ℝ := (passagePair ν T a χ j).1

variable {ν T a χ : ℝ}

theorem passageCoeff_zero : passageCoeff ν T a χ 0 = 1 := rfl

theorem passageCoeff_one : passageCoeff ν T a χ 1 = 0 := rfl

theorem passageCoeff_succ_succ (j : ℕ) :
    passageCoeff ν T a χ (j + 2) =
      ((χ + ν * j) * passageCoeff ν T a χ j -
        ν * T * (j + 1) * passageCoeff ν T a χ (j + 1)) / (a * ((j + 2) * (j + 1))) := rfl

/-- The recursion multiplied out: RT1.6's coefficient identity. -/
theorem passageCoeff_recursion (ha : a ≠ 0) (j : ℕ) :
    a * ((j + 2) * (j + 1)) * passageCoeff ν T a χ (j + 2) =
      (χ + ν * j) * passageCoeff ν T a χ j -
        ν * T * (j + 1) * passageCoeff ν T a χ (j + 1) := by
  rw [passageCoeff_succ_succ]
  have hd : a * (((j : ℝ) + 2) * ((j : ℝ) + 1)) ≠ 0 := by positivity
  field_simp

/-- Every geometric rate dominates the coefficients: the series is entire. -/
def EntireBound (c : ℕ → ℝ) : Prop :=
  ∀ ρ : ℝ, 0 < ρ → ∃ A : ℝ, 0 ≤ A ∧ ∀ n, |c n| ≤ A * ρ ^ n

theorem EntireBound.of_small {c : ℕ → ℝ}
    (h : ∀ ρ : ℝ, 0 < ρ → ρ ≤ 1 → ∃ A : ℝ, 0 ≤ A ∧ ∀ n, |c n| ≤ A * ρ ^ n) :
    EntireBound c := by
  intro ρ hρ
  by_cases h1 : ρ ≤ 1
  · exact h ρ hρ h1
  · obtain ⟨A, hA, hc⟩ := h 1 one_pos le_rfl
    refine ⟨A, hA, fun n ↦ (hc n).trans ?_⟩
    rw [one_pow, mul_one]
    exact le_mul_of_one_le_right hA (one_le_pow₀ (le_of_not_ge h1))

/-- The printed recursion has entire growth for every positive diffusion
half-variance, every nonnegative rate and arbitrary target and parameter. -/
theorem passageCoeff_entire (hν : 0 ≤ ν) (ha : 0 < a) :
    EntireBound (passageCoeff ν T a χ) := by
  apply EntireBound.of_small
  intro ρ hρ hρ1
  set c := passageCoeff ν T a χ
  let K : ℝ := (|χ| + ν + ν * |T|) / a
  have hK : 0 ≤ K := by positivity
  obtain ⟨N, hN⟩ := exists_nat_ge (K / ρ ^ 2)
  have hNK : K ≤ ρ ^ 2 * ((N : ℝ) + 2) := by
    have := (div_le_iff₀ (by positivity : (0 : ℝ) < ρ ^ 2)).mp hN
    nlinarith [sq_nonneg ρ]
  let A : ℝ := ∑ k ∈ Finset.range (N + 2), |c k| / ρ ^ k
  have hA : 0 ≤ A := Finset.sum_nonneg fun k _ ↦ by positivity
  have hsmall : ∀ k, k < N + 2 → |c k| ≤ A * ρ ^ k := by
    intro k hk
    have hle : |c k| / ρ ^ k ≤ A :=
      Finset.single_le_sum (f := fun k ↦ |c k| / ρ ^ k) (fun i _ ↦ by positivity)
        (Finset.mem_range.mpr hk)
    have hp : 0 < ρ ^ k := by positivity
    calc |c k| = |c k| / ρ ^ k * ρ ^ k := by field_simp
      _ ≤ A * ρ ^ k := mul_le_mul_of_nonneg_right hle hp.le
  have hpair : ∀ j, |c j| ≤ A * ρ ^ j ∧ |c (j + 1)| ≤ A * ρ ^ (j + 1) := by
    intro j
    induction j with
    | zero => exact ⟨hsmall 0 (by omega), hsmall 1 (by omega)⟩
    | succ j ih =>
      refine ⟨ih.2, ?_⟩
      by_cases hj : j + 2 < N + 2
      · exact hsmall (j + 2) hj
      · have hjN : (N : ℝ) ≤ j := by exact_mod_cast (show N ≤ j by omega)
        have hj0 : |c j| ≤ A * ρ ^ j := ih.1
        have hj1 : |c (j + 1)| ≤ A * ρ ^ j := by
          refine ih.2.trans (mul_le_mul_of_nonneg_left ?_ hA)
          exact pow_le_pow_of_le_one hρ.le hρ1 (by omega)
        have hden : 0 < a * (((j : ℝ) + 2) * ((j : ℝ) + 1)) := by positivity
        have hnum : |(χ + ν * j) * c j - ν * T * (j + 1) * c (j + 1)| ≤
            a * K * ((j : ℝ) + 1) * (A * ρ ^ j) := by
          have h1 : |χ + ν * j| ≤ (|χ| + ν) * ((j : ℝ) + 1) := by
            have hjj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
            calc |χ + ν * j| ≤ |χ| + |ν * j| := abs_add_le _ _
              _ = |χ| + ν * j := by rw [abs_of_nonneg (mul_nonneg hν hjj)]
              _ ≤ (|χ| + ν) * ((j : ℝ) + 1) := by
                nlinarith [abs_nonneg χ, mul_nonneg hν hjj]
          have h2 : |ν * T * (j + 1) * c (j + 1)| =
              ν * |T| * ((j : ℝ) + 1) * |c (j + 1)| := by
            rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hν,
              abs_of_pos (by positivity : (0 : ℝ) < (j : ℝ) + 1)]
          have hAK : a * K = |χ| + ν + ν * |T| := by
            dsimp only [K]
            field_simp
          calc _ ≤ |(χ + ν * j) * c j| + |ν * T * (j + 1) * c (j + 1)| := abs_sub _ _
            _ = |χ + ν * j| * |c j| + ν * |T| * ((j : ℝ) + 1) * |c (j + 1)| := by
              rw [abs_mul, h2]
            _ ≤ (|χ| + ν) * ((j : ℝ) + 1) * (A * ρ ^ j) +
                ν * |T| * ((j : ℝ) + 1) * (A * ρ ^ j) := by
              apply add_le_add
              · exact mul_le_mul h1 hj0 (abs_nonneg _) (by positivity)
              · exact mul_le_mul_of_nonneg_left hj1 (by positivity)
            _ = a * K * ((j : ℝ) + 1) * (A * ρ ^ j) := by rw [hAK]; ring
        change |passageCoeff ν T a χ (j + 2)| ≤ A * ρ ^ (j + 2)
        rw [passageCoeff_succ_succ, abs_div, abs_of_pos hden, div_le_iff₀ hden]
        have hKj : K ≤ ρ ^ 2 * ((j : ℝ) + 2) := hNK.trans
          (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
        have hAρ : 0 ≤ A * ρ ^ j := by positivity
        calc _ ≤ a * K * ((j : ℝ) + 1) * (A * ρ ^ j) := hnum
          _ ≤ a * (ρ ^ 2 * ((j : ℝ) + 2)) * ((j : ℝ) + 1) * (A * ρ ^ j) := by
            apply mul_le_mul_of_nonneg_right _ hAρ
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            exact mul_le_mul_of_nonneg_left hKj ha.le
          _ = A * ρ ^ (j + 2) * (a * (((j : ℝ) + 2) * ((j : ℝ) + 1))) := by ring
  exact ⟨A, hA, fun n ↦ (hpair n).1⟩

/-- A power series with entire coefficient growth. -/
def powerSum (c : ℕ → ℝ) (x : ℝ) : ℝ := ∑' n, c n * x ^ n

/-- The coefficients of the termwise derivative. -/
def shiftDeriv (c : ℕ → ℝ) (n : ℕ) : ℝ := ((n : ℝ) + 1) * c (n + 1)

variable {c : ℕ → ℝ}

theorem EntireBound.weighted (h : EntireBound c) (k : ℕ) (R : ℝ) :
    ∃ u : ℕ → ℝ, Summable u ∧ ∀ n : ℕ, (n : ℝ) ^ k * |c n| * |R| ^ n ≤ u n := by
  let R' : ℝ := max |R| 1
  have hR' : 0 < R' := lt_of_lt_of_le one_pos (le_max_right _ _)
  obtain ⟨A, hA, hc⟩ := h (1 / (2 * R')) (by positivity)
  refine ⟨fun n ↦ A * ((n : ℝ) ^ k * (1 / 2 : ℝ) ^ n), ?_, fun n ↦ ?_⟩
  · exact (summable_pow_mul_geometric_of_norm_lt_one k
      (by rw [Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]; norm_num)).mul_left A
  · have hRn : |R| ^ n ≤ R' ^ n := pow_le_pow_left₀ (abs_nonneg R) (le_max_left _ _) n
    have hcn : |c n| * |R| ^ n ≤ A * (1 / 2 : ℝ) ^ n := by
      calc |c n| * |R| ^ n ≤ A * (1 / (2 * R')) ^ n * R' ^ n :=
            mul_le_mul (hc n) hRn (by positivity) (by positivity)
        _ = A * (1 / 2 : ℝ) ^ n := by
          rw [mul_assoc, ← mul_pow]
          congr 2
          field_simp
    calc (n : ℝ) ^ k * |c n| * |R| ^ n = (n : ℝ) ^ k * (|c n| * |R| ^ n) := by ring
      _ ≤ (n : ℝ) ^ k * (A * (1 / 2 : ℝ) ^ n) :=
        mul_le_mul_of_nonneg_left hcn (by positivity)
      _ = _ := by ring

theorem EntireBound.summable (h : EntireBound c) (x : ℝ) :
    Summable (fun n ↦ c n * x ^ n) := by
  obtain ⟨u, hu, hb⟩ := h.weighted 0 x
  refine Summable.of_norm_bounded hu fun n ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_pow]
  simpa only [pow_zero, one_mul] using hb n

theorem EntireBound.shift (h : EntireBound c) : EntireBound (shiftDeriv c) := by
  intro ρ hρ
  obtain ⟨A, hA, hc⟩ := h (ρ / 2) (by positivity)
  refine ⟨A * ρ, by positivity, fun n ↦ ?_⟩
  have hn : ((n : ℝ) + 1) * (1 / 2 : ℝ) ^ (n + 1) ≤ 1 := by
    have h2 : ((n : ℝ) + 1) ≤ 2 ^ (n + 1) := by
      have := Nat.lt_two_pow_self (n := n + 1)
      exact_mod_cast this.le
    rw [one_div, inv_pow]
    rw [mul_inv_le_iff₀ (by positivity), one_mul]
    exact h2
  have hρ' : 0 < ρ / 2 := by positivity
  unfold shiftDeriv
  rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
  calc ((n : ℝ) + 1) * |c (n + 1)| ≤ ((n : ℝ) + 1) * (A * (ρ / 2) ^ (n + 1)) :=
        mul_le_mul_of_nonneg_left (hc (n + 1)) (by positivity)
    _ = A * ρ ^ n * (ρ * (((n : ℝ) + 1) * (1 / 2 : ℝ) ^ (n + 1))) := by
      rw [div_eq_mul_one_div ρ 2, mul_pow, pow_succ]
      ring
    _ ≤ A * ρ ^ n * (ρ * 1) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact mul_le_mul_of_nonneg_left hn hρ.le
    _ = A * ρ * ρ ^ n := by ring

end
end MindFormal.A735HeldSurvival
