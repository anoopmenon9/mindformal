import MindFormal.Chapters.Ch18.SettledReads
import Mathlib.Order.Interval.Finset.Fin
set_option linter.style.header false

namespace MindFormal.LoadRegions
noncomputable section
open Set
open scoped BigOperators
attribute [local instance] Classical.propDecidable

/-- RM1.15: the zero-start held awareness set is exactly the support
threshold set, with the full positive pool and the finite rise factor. -/
theorem held_aware_set {C : Type*} [Fintype C] (z : C → ℝ) {g P h α : ℝ}
    (hP : 0 < P) (hh : 0 < h) (hα : 0 < α) :
    Finset.univ.filter (fun i ↦ α ≤ activity g P h (z i)) =
      Finset.univ.filter (fun i ↦ (g + α / h) * P ≤ z i) := by
  ext i
  rw [Finset.mem_filter, Finset.mem_filter]
  simp only [Finset.mem_univ, true_and]
  change (α ≤ h * max (z i / P - g) 0) ↔ _
  rw [mul_comm h, ← div_le_iff₀ hh, le_max_iff]
  have ha := div_pos hα hh
  simp only [not_le_of_gt ha, or_false, le_sub_iff_add_le, le_div_iff₀ hP]
  ring_nf

/-- RM1.15's strict floor budget gives the integer staircase ceiling,
including an empty content set and the exact integer endpoint. -/
theorem held_count_bound {C : Type*} [Fintype C] (z : C → ℝ)
    {σ θ : ℝ} (hσ : 0 < σ) (hz : ∀ i, 0 ≤ z i) (hθ : 0 < θ) :
    (Finset.univ.filter (fun i ↦ θ * pool σ z ≤ z i)).card ≤
      min (Fintype.card C) (Nat.ceil (1 / θ) - 1) := by
  let S := Finset.univ.filter (fun i ↦ θ * pool σ z ≤ z i)
  have hP := pool_pos σ z hσ hz
  have hb : (S.card : ℝ) * θ < 1 := by
    have hs : (S.card : ℝ) * (θ * pool σ z) ≤ ∑ i ∈ S, z i := by
      simpa only [Finset.sum_const, nsmul_eq_mul] using
        Finset.sum_le_sum (s := S) (fun i hi ↦ (Finset.mem_filter.mp hi).2)
    have hle : (∑ i ∈ S, z i) ≤ ∑ i, z i :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) (fun i _ _ ↦ hz i)
    have hlt : (S.card : ℝ) * θ * pool σ z < 1 * pool σ z := by
      unfold pool at hs ⊢
      nlinarith
    exact (mul_lt_mul_iff_left₀ hP).mp hlt
  have hn : S.card < Nat.ceil (1 / θ) := Nat.lt_ceil.mpr ((lt_div_iff₀ hθ).mpr hb)
  apply le_min
  · exact (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq (Finset.card_univ)
  · change S.card ≤ _
    omega

/-- RM1.15: for descending supports, at least m+1 entries pass exactly
when the mth support passes. Indices start at zero; ties remain aware. -/
theorem sorted_count_iff {N : ℕ} (z : Fin N → ℝ) (sorted : Antitone z)
    (m : Fin N) (θ P : ℝ) :
    m.val + 1 ≤ (Finset.univ.filter (fun i ↦ θ * P ≤ z i)).card ↔ θ * P ≤ z m := by
  let S := Finset.univ.filter (fun i ↦ θ * P ≤ z i)
  constructor
  · intro hm
    by_contra hh
    have hsub : S ⊆ Finset.Iio m := by
      intro i hi
      apply Finset.mem_Iio.mpr
      by_contra hmi
      have hzi := sorted (le_of_not_gt hmi)
      exact hh ((Finset.mem_filter.mp hi).2.trans hzi)
    have hc := Finset.card_le_card hsub
    rw [Fin.card_Iio] at hc
    change m.val + 1 ≤ S.card at hm
    omega
  · intro hm
    have hsub : Finset.Iic m ⊆ S := by
      intro i hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, hm.trans (sorted (Finset.mem_Iic.mp hi))⟩
    have hc := Finset.card_le_card hsub
    simpa only [Fin.card_Iic] using hc

/-- The same staircase in pool units, with both directions. -/
theorem sorted_pool_iff {N : ℕ} (z : Fin N → ℝ) (sorted : Antitone z)
    (m : Fin N) {θ : ℝ} (hθ : 0 < θ) (P : ℝ) :
    m.val + 1 ≤ (Finset.univ.filter (fun i ↦ θ * P ≤ z i)).card ↔ P ≤ z m / θ := by
  rw [sorted_count_iff z sorted, le_div_iff₀ hθ, mul_comm θ]

/-- Increasing the common pool cannot add an aware member in the
fixed-support comparison; this is the exact count staircase, with ties. -/
theorem count_antitone {C : Type*} [Fintype C] (z : C → ℝ) {θ : ℝ} (hθ : 0 ≤ θ) :
    Antitone (fun P ↦ (Finset.univ.filter (fun i ↦ θ * P ≤ z i)).card) := by
  intro P P' hPP
  apply Finset.card_le_card
  intro i hi
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ i,
    (mul_le_mul_of_nonneg_left hPP hθ).trans (Finset.mem_filter.mp hi).2⟩

/-- RM1.17a: a target exceeds a positive requirement exactly at the
complete rival-load margin. The positive floor is part of other. -/
theorem reach_iff {own other g need : ℝ} (hown : 0 ≤ own) (hother : 0 < other)
    (hneed : 0 < need) :
    need < max (own / (own + other) - g) 0 ↔
      (1 - (g + need)) * own > (g + need) * other := by
  rw [lt_max_iff]
  simp only [not_lt_of_ge hneed.le, or_false, lt_sub_iff_add_lt,
    lt_div_iff₀ (show 0 < own + other by positivity)]
  constructor <;> intro h <;> nlinarith

/-- RM1.17a's ReLU sender threshold, with its positive link and
required share between zero and one. The other load includes every rival. -/
theorem relu_sender_iff {input W sender other θ : ℝ}
    (hW : 0 < W) (hother : 0 < other) (hθ : 0 < θ) (hθ1 : θ < 1) :
    θ * other < (1 - θ) * max (input + W * sender) 0 ↔
      (θ * other / (1 - θ) - input) / W < sender := by
  have hden : 0 < 1 - θ := sub_pos.mpr hθ1
  rw [mul_comm (1 - θ), ← div_lt_iff₀ hden, lt_max_iff]
  simp only [not_lt_of_ge (div_pos (mul_pos hθ hother) hden).le, or_false]
  rw [div_lt_iff₀ hW]
  constructor <;> intro h <;> linarith

/-- The needed sender rises with all competing load and falls with
positive received input, with the displayed coefficients unchanged. -/
theorem sender_threshold_change (other input dother dinput θ W : ℝ) :
    (θ * (other + dother) / (1 - θ) - (input + dinput)) / W -
      (θ * other / (1 - θ) - input) / W =
      θ * dother / ((1 - θ) * W) - dinput / W := by
  rw [← div_div]
  ring

end
end MindFormal.LoadRegions
