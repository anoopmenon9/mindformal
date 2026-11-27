import MindFormal.Example.A705SupportPrograms.SharedFormWriters

set_option linter.style.header false
set_option linter.style.longLine false

/-! The cell band at any time: from a cell-aligned start, with the target band known only up to the
evaluation time, the activity stays within its band's relaxation up to `z`. -/
namespace MindFormal.A705SupportPrograms.Shared
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators

variable (G : PhysicalGlobalData 6 2 Unit Unit)
  (hdata : G.data = canonicalPresenceData (mind amplitude).drift)
  (hcell : ∀ k < cellCount, ∀ r ∈ Icc ((k : ℝ) / 100) ((k + 1 : ℝ) / 100), ∀ i : Fin 6,
    |G.driver r.toNNReal (actRow i) - G.driver ((k : ℝ) / 100).toNNReal (actRow i)| ≤ 5 / 10 ^ 8)

include hdata hcell in
theorem act_band_at (n₀ : ℕ) {t : ℝ} (ht0 : (n₀ : ℝ) / 100 ≤ t) (htH : t ≤ 140183 / 10) (i : Fin 6)
    {lo hi : ℝ} (hlo : 0 ≤ lo) (hlh : lo ≤ hi)
    (hT : ∀ r ∈ Ioc ((n₀ : ℝ) / 100) t, lo ≤ G.target i r ∧ G.target i r ≤ hi) :
    G.x t i ≤ hi + max (G.x ((n₀ : ℝ) / 100) i - hi) 0 * Real.exp (-100 * (t - (n₀ : ℝ) / 100)) + zAct ∧
    lo - max (lo - G.x ((n₀ : ℝ) / 100) i) 0 * Real.exp (-100 * (t - (n₀ : ℝ) / 100)) - zAct ≤ G.x t i := by
  have hν := (physical_constants G hdata).1
  set k := ⌊100 * t⌋₊ with hk
  have hn0 : (0 : ℝ) ≤ (n₀ : ℝ) / 100 := by positivity
  have hkl : (k : ℝ) ≤ 100 * t := Nat.floor_le (by linarith)
  have hku : 100 * t < k + 1 := Nat.lt_floor_add_one _
  have hnk : n₀ ≤ k := Nat.le_floor (by linarith)
  have hkt : (k : ℝ) / 100 ≤ t := by linarith
  have hkc : k ≤ cellCount := by
    have : (k : ℝ) ≤ 1401830 := by linarith
    unfold cellCount; exact_mod_cast this
  -- the full cells up to `k / 100`
  have h1 := activity_cells G i hν hnk hlo hlh (by norm_num : (0 : ℝ) ≤ 5 / 10 ^ 8)
    (fun r hr ↦ hT r ⟨hr.1, hr.2.trans hkt⟩) (fun j hj hjk r hr ↦ hcell j (by omega) r hr i)
    (t := (k : ℝ) / 100) ⟨by exact_mod_cast (show (n₀ : ℝ) / 100 ≤ (k : ℝ) / 100 by
      have : (n₀ : ℝ) ≤ k := by exact_mod_cast hnk
      linarith), le_rfl⟩
  -- the partial cell from `k / 100` to `t`
  have hk0 : (0 : ℝ) ≤ (k : ℝ) / 100 := by positivity
  have h2 := G.activity_from_bounds i hk0 hkt (lo := lo) (hi := hi) (b := 5 / 10 ^ 8) hlo (hlo.trans hlh) hlh
    (by norm_num)
    (fun r hr ↦ hT r ⟨lt_of_le_of_lt (show (n₀ : ℝ) / 100 ≤ (k : ℝ) / 100 by
      have : (n₀ : ℝ) ≤ k := by exact_mod_cast hnk
      linarith) hr.1, hr.2⟩)
    (fun r hr ↦ by
      by_cases hkc' : k < cellCount
      · exact hcell k hkc' r ⟨hr.1, by linarith [hr.2]⟩ i
      · have hke : k = cellCount := le_antisymm hkc (not_lt.mp hkc')
        have : (k : ℝ) = 1401830 := by rw [hke]; rfl
        have htk : t = (k : ℝ) / 100 := by linarith
        have hrk : r = (k : ℝ) / 100 := le_antisymm (hr.2.trans htk.le) hr.1
        rw [hrk, sub_self, abs_zero]; norm_num)
  rw [hν] at h2
  change lo + (G.x ((k : ℝ) / 100) i - lo) * Real.exp (-100 * (t - (k : ℝ) / 100)) - 2 * (5 / 10 ^ 8) ≤ G.x t i ∧
    G.x t i ≤ hi + (G.x ((k : ℝ) / 100) i - hi) * Real.exp (-100 * (t - (k : ℝ) / 100)) + 2 * (5 / 10 ^ 8) at h2
  have hsplit : Real.exp (-100 * (t - (n₀ : ℝ) / 100)) =
      Real.exp (-100 * ((k : ℝ) / 100 - (n₀ : ℝ) / 100)) * Real.exp (-100 * (t - (k : ℝ) / 100)) := by
    rw [← Real.exp_add]; congr 1; ring
  have hE := Real.exp_pos (-100 * (t - (k : ℝ) / 100))
  have hE1 : Real.exp (-100 * (t - (k : ℝ) / 100)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hz : 8 * (5 / 10 ^ 8 : ℝ) ≤ zAct := by norm_num [zAct]
  rw [hsplit]
  constructor
  · have hm := le_max_left (G.x ((k : ℝ) / 100) i - hi) 0
    have hc : G.x ((k : ℝ) / 100) i - hi ≤
        max (G.x ((n₀ : ℝ) / 100) i - hi) 0 * Real.exp (-100 * ((k : ℝ) / 100 - (n₀ : ℝ) / 100)) +
          6 * (5 / 10 ^ 8) := by linarith [h1.1]
    have := mul_le_mul_of_nonneg_right hc hE.le
    nlinarith [h2.2, mul_le_mul_of_nonneg_right hE1 (show (0 : ℝ) ≤ 6 * (5 / 10 ^ 8) by norm_num)]
  · have hc : lo - G.x ((k : ℝ) / 100) i ≤
        max (lo - G.x ((n₀ : ℝ) / 100) i) 0 * Real.exp (-100 * ((k : ℝ) / 100 - (n₀ : ℝ) / 100)) +
          6 * (5 / 10 ^ 8) := by linarith [h1.2]
    have := mul_le_mul_of_nonneg_right hc hE.le
    nlinarith [h2.1, mul_le_mul_of_nonneg_right hE1 (show (0 : ℝ) ≤ 6 * (5 / 10 ^ 8) by norm_num)]

end
end MindFormal.A705SupportPrograms.Shared
