import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic
set_option linter.style.header false

/-! Finite one-scale calibration, with zero adjoined to every maximum. -/
namespace MindFormal.CalibrationScale
noncomputable section
variable {B : Type*} [Fintype B]

/-- A finite maximum with the specified value zero for an empty battery. -/
def finiteMax (f : B → ℝ) : ℝ :=
  (Finset.univ : Finset (Option B)).sup' Finset.univ_nonempty (fun b ↦ b.elim 0 f)

theorem finiteMax_le {f : B → ℝ} {r : ℝ} :
    finiteMax f ≤ r ↔ 0 ≤ r ∧ ∀ b, f b ≤ r := by
  classical
  simp only [finiteMax, Finset.sup'_le_iff, Finset.mem_univ, true_implies]
  constructor
  · intro h
    exact ⟨h none, fun b ↦ h (some b)⟩
  · rintro ⟨h0, h⟩ (_ | b)
    · exact h0
    · exact h b

theorem finiteMax_nonneg (f : B → ℝ) : 0 ≤ finiteMax f :=
  (finiteMax_le.mp le_rfl).1

theorem le_finiteMax (f : B → ℝ) (b : B) : f b ≤ finiteMax f :=
  (finiteMax_le.mp le_rfl).2 b

/-- Error of one reciprocal unit, shared by every query in the battery. -/
def scaleError (X p : B → ℝ) (ρ : ℝ) : ℝ := finiteMax (fun b ↦ |ρ * X b - p b|)

/-- Inactive-activity queries impose their target probabilities directly. -/
def zeroBound (X p : B → ℝ) : ℝ := finiteMax (fun b ↦ if X b = 0 then p b else 0)

/-- Every ordered pair is included; pairs with zero denominator contribute zero. -/
def pairBound (X p : B → ℝ) : ℝ :=
  finiteMax (fun bc : B × B ↦ if 0 < X bc.1 + X bc.2 then
    |X bc.2 * p bc.1 - X bc.1 * p bc.2| / (X bc.1 + X bc.2) else 0)

def sharpError (X p : B → ℝ) : ℝ := max (zeroBound X p) (pairBound X p)

theorem scaleError_nonneg (X p : B → ℝ) (ρ : ℝ) : 0 ≤ scaleError X p ρ :=
  finiteMax_nonneg _

theorem sharpError_nonneg (X p : B → ℝ) : 0 ≤ sharpError X p :=
  (finiteMax_nonneg _).trans (le_max_left _ _)

theorem sharpError_le_iff (X p : B → ℝ) (hX : ∀ b, 0 ≤ X b) (ε : ℝ) :
    sharpError X p ≤ ε ↔ 0 ≤ ε ∧ (∀ b, X b = 0 → p b ≤ ε) ∧
      ∀ b c, |X c * p b - X b * p c| ≤ ε * (X b + X c) := by
  classical
  simp only [sharpError, max_le_iff, zeroBound, pairBound, finiteMax_le]
  constructor
  · rintro ⟨⟨hε, hz⟩, _, hp⟩
    refine ⟨hε, fun b hb ↦ by simpa [hb] using hz b, fun b c ↦ ?_⟩
    by_cases hs : 0 < X b + X c
    · have h := hp (b, c)
      simpa only [ite_eq_left hs, div_le_iff₀ hs] using h
    · have hb : X b = 0 := by linarith [hX b, hX c]
      have hc : X c = 0 := by linarith [hX b, hX c]
      simp [hb, hc]
  · rintro ⟨hε, hz, hp⟩
    refine ⟨⟨hε, fun b ↦ ?_⟩, hε, fun ⟨b, c⟩ ↦ ?_⟩
    · split_ifs with hb
      · exact hz b hb
      · exact hε
    · split_ifs with hs
      · exact (div_le_iff₀ hs).mpr (hp b c)
      · exact hε

omit [Fintype B] in
/-- Each positive activity gives a closed interval, while zero activity
requires its target to lie below the tolerance. The nonnegative half-line
is retained explicitly, including an empty battery. -/
theorem coordinate_intervals (X p : B → ℝ) (hX : ∀ b, 0 ≤ X b)
    (hp : ∀ b, 0 ≤ p b) (ρ ε : ℝ) :
    (0 ≤ ε ∧ ∀ b, |ρ * X b - p b| ≤ ε) ↔
      0 ≤ ε ∧ (∀ b, X b = 0 → p b ≤ ε) ∧
      ∀ b, 0 < X b → (p b - ε) / X b ≤ ρ ∧ ρ ≤ (p b + ε) / X b := by
  constructor
  · rintro ⟨hε, he⟩
    refine ⟨hε, fun b hb ↦ ?_, fun b hb ↦ ?_⟩
    · simpa [hb, abs_of_nonneg (hp b)] using he b
    · have h := abs_le.mp (he b)
      constructor
      · apply (div_le_iff₀ hb).mpr
        linarith [h.1]
      · apply (le_div_iff₀ hb).mpr
        linarith [h.2]
  · rintro ⟨hε, hz, hi⟩
    refine ⟨hε, fun b ↦ ?_⟩
    by_cases hb : X b = 0
    · simpa [hb, abs_of_nonneg (hp b)] using hz b hb
    · have hb' : 0 < X b := lt_of_le_of_ne (hX b) (Ne.symm hb)
      have hl := (div_le_iff₀ hb').mp (hi b hb').1
      have hu := (le_div_iff₀ hb').mp (hi b hb').2
      apply abs_le.mpr
      constructor <;> linarith

/-- Pairwise endpoint comparisons suffice in one dimension. Taking the
maximum of all lower endpoints and zero constructs a common scale. -/
theorem nonnegative_scale_feasible (X p : B → ℝ) (hX : ∀ b, 0 ≤ X b)
    (hp : ∀ b, 0 ≤ p b) (ε : ℝ) :
    (∃ ρ, 0 ≤ ρ ∧ scaleError X p ρ ≤ ε) ↔ sharpError X p ≤ ε := by
  classical
  rw [sharpError_le_iff X p hX]
  constructor
  · rintro ⟨ρ, _, he⟩
    obtain ⟨hε, he⟩ := finiteMax_le.mp he
    refine ⟨hε, fun b hb ↦ ?_, fun b c ↦ ?_⟩
    · simpa [hb, abs_of_nonneg (hp b)] using he b
    · calc
        |X c * p b - X b * p c| =
            |X b * (ρ * X c - p c) - X c * (ρ * X b - p b)| := by congr 1; ring
        _ ≤ |X b * (ρ * X c - p c)| + |X c * (ρ * X b - p b)| := abs_sub _ _
        _ = X b * |ρ * X c - p c| + X c * |ρ * X b - p b| := by
          rw [abs_mul, abs_mul, abs_of_nonneg (hX b), abs_of_nonneg (hX c)]
        _ ≤ X b * ε + X c * ε := add_le_add
          (mul_le_mul_of_nonneg_left (he c) (hX b))
          (mul_le_mul_of_nonneg_left (he b) (hX c))
        _ = ε * (X b + X c) := by ring
  · rintro ⟨hε, hz, hpairs⟩
    let low : B → ℝ := fun b ↦ if 0 < X b then (p b - ε) / X b else 0
    let ρ := finiteMax low
    refine ⟨ρ, finiteMax_nonneg _, finiteMax_le.mpr ⟨hε, ?_⟩⟩
    apply (coordinate_intervals X p hX hp ρ ε).mpr ?_ |>.2
    refine ⟨hε, hz, fun c hc ↦ ?_⟩
    constructor
    · simpa [low, hc] using le_finiteMax low c
    · apply finiteMax_le.mpr
      refine ⟨div_nonneg (add_nonneg (hp c) hε) hc.le, fun b ↦ ?_⟩
      dsimp [low]
      split_ifs with hb
      · apply (div_le_div_iff₀ hb hc).mpr
        have h := (abs_le.mp (hpairs b c)).2
        nlinarith
      · exact div_nonneg (add_nonneg (hp c) hε) hc.le

end
end MindFormal.CalibrationScale
