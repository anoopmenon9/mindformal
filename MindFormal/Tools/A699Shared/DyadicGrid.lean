import MindFormal.Tools.A699Shared.GridReflection
import Mathlib.Analysis.SpecificLimits.Basic
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A699Shared
noncomputable section
open Set Filter Topology
attribute [local instance] Classical.decEq

def dyadicPoint {H : ℝ} (hH : 0 ≤ H) (n : ℕ) (k : Fin (2 ^ n + 1)) : HorizonTime H :=
  ⟨H * (k : ℝ) / (2 ^ n : ℕ), by
    have hp : (0 : ℝ) < (2 ^ n : ℕ) := by positivity
    refine ⟨div_nonneg (mul_nonneg hH (Nat.cast_nonneg _)) hp.le, ?_⟩
    apply (div_le_iff₀ hp).mpr
    apply mul_le_mul_of_nonneg_left _ hH
    exact_mod_cast Nat.le_of_lt_succ k.isLt⟩

def dyadicGrid {H : ℝ} (hH : 0 ≤ H) (n : ℕ) : Finset (HorizonTime H) :=
  Finset.univ.image (dyadicPoint hH n)

theorem dyadicGrid_nested {H : ℝ} (hH : 0 ≤ H) (n : ℕ) :
    dyadicGrid hH n ⊆ dyadicGrid hH (n + 1) := by
  intro t ht
  obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp ht
  let j : Fin (2 ^ (n + 1) + 1) := ⟨2 * k.val, by
    have hk := Nat.le_of_lt_succ k.isLt
    rw [pow_succ]
    omega⟩
  apply Finset.mem_image.mpr
  refine ⟨j, Finset.mem_univ j, ?_⟩
  apply Subtype.ext
  change H * (2 * k.val : ℕ) / (2 ^ (n + 1) : ℕ) = H * k.val / (2 ^ n : ℕ)
  push_cast
  rw [pow_succ]
  field_simp

theorem dyadicGrid_monotone {H : ℝ} (hH : 0 ≤ H) : Monotone (dyadicGrid hH) :=
  monotone_nat_of_le_succ (dyadicGrid_nested hH)

theorem dyadicGrid_approximates {H : ℝ} (hH : 0 < H) (n : ℕ) (x : HorizonTime H) :
    ∃ u ∈ dyadicGrid hH.le n, |(u : ℝ) - x| ≤ H / (2 ^ n : ℕ) := by
  let N : ℝ := (2 ^ n : ℕ)
  have hN : 0 < N := by dsimp [N]; positivity
  let a : ℝ := N * x / H
  have ha : 0 ≤ a := div_nonneg (mul_nonneg hN.le x.property.1) hH.le
  have haN : a ≤ (2 ^ n : ℕ) := by
    apply (div_le_iff₀ hH).mpr
    change N * (x : ℝ) ≤ N * H
    exact mul_le_mul_of_nonneg_left x.property.2 hN.le
  let k : Fin (2 ^ n + 1) := ⟨⌊a⌋₊, Nat.lt_succ_of_le (Nat.floor_le_of_le haN)⟩
  let u := dyadicPoint hH.le n k
  have hmem : u ∈ dyadicGrid hH.le n := Finset.mem_image.mpr ⟨k, Finset.mem_univ k, rfl⟩
  have hu : (u : ℝ) * N = H * (⌊a⌋₊ : ℝ) := div_mul_cancel₀ _ hN.ne'
  have hae : a * H = N * x := div_mul_cancel₀ _ hH.ne'
  have hlo := mul_le_mul_of_nonneg_right (Nat.floor_le ha) hH.le
  have hhi := mul_lt_mul_of_pos_right (Nat.lt_floor_add_one a) hH
  have hue : (u : ℝ) ≤ x := by nlinarith
  have hq : H / N * N = H := div_mul_cancel₀ _ hN.ne'
  refine ⟨u, hmem, ?_⟩
  rw [abs_of_nonpos (sub_nonpos.mpr hue)]
  change -((u : ℝ) - x) ≤ H / N
  nlinarith

theorem dyadic_mesh_tendsto (H : ℝ) :
    Tendsto (fun n : ℕ ↦ H / (2 ^ n : ℕ)) atTop (𝓝 0) := by
  have hp : Tendsto (fun n : ℕ ↦ (2 : ℝ) ^ n) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  have hi := tendsto_inv_atTop_zero.comp hp
  simpa only [Nat.cast_pow, Nat.cast_ofNat, div_eq_mul_inv, mul_zero] using
    (tendsto_const_nhds.mul hi : Tendsto (fun n ↦ H * ((2 : ℝ) ^ n)⁻¹) atTop (𝓝 (H * 0)))

/-- The nested dyadic grids contain arbitrarily close samples of every
time, with explicit error at most the dyadic mesh. -/
theorem dyadicGrid_dense {H : ℝ} (hH : 0 < H) :
    Dense (⋃ n, (dyadicGrid hH.le n : Set (HorizonTime H))) := by
  intro x
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  obtain ⟨n, hn⟩ := ((dyadic_mesh_tendsto H).eventually (gt_mem_nhds hε)).exists
  obtain ⟨u, hu, he⟩ := dyadicGrid_approximates hH n x
  refine ⟨u, mem_iUnion.mpr ⟨n, hu⟩, ?_⟩
  simpa only [Subtype.dist_eq, Real.dist_eq, abs_sub_comm] using he.trans_lt hn

end
end MindFormal.A699Shared
