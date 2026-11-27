/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/
import MindTag
import MindFormal.Tools.CompanionAttention.Psychophysical

/-! The paired, uniform-preparation reference calculation of 02.13. -/

namespace MindFormal.CompanionAttention
noncomputable section
open Filter Set
open scoped Topology

/-- The reference heavier-response probability of the printed paired code
with a uniform preparation difference of decayed half-width B. F is the
activity-filter gain. Both reference targets are in their positive branch. -/
def referenceHeavier (K k J B F Δ : ℝ) : ℝ :=
  max 0 (min 1 (1 / 2 + F * comparisonShare K k J Δ / (2 * B)))

/-- 02.13.1, the held reference calculation, not a zero-noise admitted
mind. K is the full other load plus floor, k the common coding gain,
J the positive standard, B the positive decayed uniform preparation
half-width, and F the positive filter gain. The physical lower-quantile
condition is c=B/(2F)<kJ/(K+kJ). The two physical comparison increments
attain reference probabilities 1/4 and 3/4 and have exactly the claimed
half-distance, with the affine floor term retained. -/
@[clause "02.13" 1]
theorem result_02_13_1 {K k J B F : ℝ} (hK : 0 < K) (hk : 0 < k)
    (hJ : 0 < J) (hB : 0 < B) (hF : 0 < F)
    (hphysical : B / (2 * F) < k * J / (K + k * J)) :
    let c := B / (2 * F)
    let Δ₂₅ := comparisonIncrement K k J (-c)
    let Δ₇₅ := comparisonIncrement K k J c
    0 < J + Δ₂₅ ∧ 0 < J + Δ₇₅ ∧
      referenceHeavier K k J B F Δ₂₅ = 1 / 4 ∧
      referenceHeavier K k J B F Δ₇₅ = 3 / 4 ∧
      (Δ₇₅ - Δ₂₅) / 2 = c * (K / k + 2 * J) / (1 - c ^ 2) := by
  dsimp only
  let c := B / (2 * F)
  have hc : 0 < c := div_pos hB (mul_pos (by norm_num) hF)
  have hc1 : c < 1 := hphysical.trans ((div_lt_one (by positivity)).mpr (by linarith))
  have hbase : K + 2 * k * J ≠ 0 := ne_of_gt (by positivity)
  have hnum : 0 < k * J - c * (K + k * J) := by
    have hh := (lt_div_iff₀ (show 0 < K + k * J by positivity)).mp hphysical
    change c * (K + k * J) < k * J at hh
    linarith
  have he : J + comparisonIncrement K k J (-c) =
      (k * J - c * (K + k * J)) / (k * (1 + c)) := by
    unfold comparisonIncrement
    simp only [sub_neg_eq_add]
    field_simp
    ring
  have hlow : 0 < J + comparisonIncrement K k J (-c) := by
    rw [he]
    exact div_pos hnum (by positivity)
  have hhigh : 0 < J + comparisonIncrement K k J c := by
    unfold comparisonIncrement
    positivity
  have hqlo := comparison_inverse hk.ne' (show -c ≠ 1 by linarith) hbase
  have hqhi := comparison_inverse hk.ne' (show c ≠ 1 by linarith) hbase
  have hlo : (1 / 2 : ℝ) + F * (-c) / (2 * B) = 1 / 4 := by
    dsimp only [c]
    field_simp
    ring
  have hhi : (1 / 2 : ℝ) + F * c / (2 * B) = 3 / 4 := by
    dsimp only [c]
    field_simp
    ring
  refine ⟨hlow, hhigh, ?_, ?_, comparison_half_distance hc hc1⟩
  · unfold referenceHeavier
    rw [hqlo, hlo]
    norm_num
  · unfold referenceHeavier
    rw [hqhi, hhi]
    norm_num

/-- 02.13.3. In the same paired reference code, k is the fixed positive
coding gain and K the fixed positive load from the pool and its floor.
The standard J is positive for the exact fraction identity. The reference
increment-to-standard ratio is the constant 2c/(1-c²) plus its explicit
K/(kJ) correction, and converges to that constant as J tends to infinity.
The physical quantile calculation is 02.13.1; this limit does not assert
scale invariance at a finite floor or a live empirical response order. -/
@[clause "02.13" 3]
theorem result_02_13_3 (K k c : ℝ) (J : ℝ) (hJ : 0 < J) :
    comparisonJND K k J c / J = (2 * c + c * (K / k) / J) / (1 - c ^ 2) ∧
      Tendsto (fun standard : ℝ ↦ comparisonJND K k standard c / standard) atTop
        (𝓝 (2 * c / (1 - c ^ 2))) :=
  ⟨comparison_fraction hJ.ne', comparison_fraction_limit K k c⟩

end
end MindFormal.CompanionAttention
