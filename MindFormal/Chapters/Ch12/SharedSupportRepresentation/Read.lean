import MindFormal.Tools.SharedSupportRepresentation.Binary
import MindFormal.Tools.DescriptionWeightsAlgebra.Core
import MindFormal.Equations.SupportRead
set_option linter.style.header false

namespace MindFormal.SharedSupportRepresentation
noncomputable section
open Filter Topology
open scoped BigOperators

def shareRead (χ g Q : ℝ) : ℝ := max (Q - g) 0 / χ

theorem active_inversion {χ g Q : ℝ} (hχ : 0 < χ) (ha : g ≤ Q) :
    Q = g + χ * shareRead χ g Q := by
  rw [shareRead, max_eq_left (sub_nonneg.mpr ha), mul_div_cancel₀ _ hχ.ne']
  ring

theorem read_branches {χ g Q : ℝ} (hχ : 0 < χ) :
    (shareRead χ g Q = 0 ↔ Q ≤ g) ∧
    (0 < shareRead χ g Q ↔ g < Q) ∧
    (g ≤ Q → Q = g + χ * shareRead χ g Q) := by
  refine ⟨?_, ?_, active_inversion hχ⟩
  · simpa [shareRead, DescriptionWeightsAlgebra.read] using
      (DescriptionWeightsAlgebra.read_zero (g := g) (z := Q) hχ zero_lt_one)
  · simpa [shareRead, DescriptionWeightsAlgebra.read] using
      (DescriptionWeightsAlgebra.read_gt (g := g) (z := Q) hχ zero_lt_one (le_refl (0 : ℝ)))

theorem full_pool_read {C : Type*} [Fintype C] (z : C → ℝ) (i : C) (σ g χ : ℝ) :
    normalizedTarget σ g z i / χ = shareRead χ g (z i / pool σ z) := rfl

theorem clipping_error {Q g : ℝ} (hQ : 0 ≤ Q) (hg : 0 ≤ g) :
    |max (Q - g) 0 - Q| ≤ g := by
  apply abs_le.mpr
  have hlo : Q - g ≤ max (Q - g) 0 := le_max_left _ _
  have hhi : max (Q - g) 0 ≤ Q := max_le (by linarith) hQ
  constructor <;> linarith

theorem calibrated_clipping_error {Q g : ℝ} (hQ : 0 ≤ Q) (hg : 0 ≤ g) :
    |g + max (Q - g) 0 - Q| ≤ g := by
  apply abs_le.mpr
  have hlo : Q - g ≤ max (Q - g) 0 := le_max_left _ _
  have hhi : max (Q - g) 0 ≤ Q := max_le (by linarith) hQ
  constructor <;> linarith

/-- Threshold, relative load and actual read error have distinct summands.
The max is retained, so this bound also covers all clipped comparisons. -/
theorem combined_error {L u v g x : ℝ} (hL : 0 ≤ L) (hu : 0 ≤ u)
    (hv : 0 ≤ v) (hs : 0 < u + v) (hg : 0 ≤ g) :
    |x - binaryRatio u v| ≤ g + relativeLoad L u v +
      |x - max (binaryShare L u v - g) 0| := by
  have hpool : 0 < L + u + v := by linarith
  have hQ : 0 ≤ binaryShare L u v := div_nonneg hu hpool.le
  have hc := clipping_error hQ hg
  have hl := (binary_loss hL hu hv hs).2.1
  have htri := abs_sub_le (max (binaryShare L u v - g) 0)
    (binaryShare L u v) (binaryRatio u v)
  calc
    |x - binaryRatio u v| ≤ |x - max (binaryShare L u v - g) 0| +
        |max (binaryShare L u v - g) 0 - binaryRatio u v| := abs_sub_le _ _ _
    _ ≤ |x - max (binaryShare L u v - g) 0| +
        (|max (binaryShare L u v - g) 0 - binaryShare L u v| +
          |binaryShare L u v - binaryRatio u v|) :=
      by linarith
    _ ≤ g + relativeLoad L u v + |x - max (binaryShare L u v - g) 0| := by linarith

theorem scaled_combined_error {L u v g x χ : ℝ} (hL : 0 ≤ L) (hu : 0 ≤ u)
    (hv : 0 ≤ v) (hs : 0 < u + v) (hg : 0 ≤ g) (hχ : 0 < χ) :
    |x / χ - binaryRatio u v / χ| ≤
      (g + relativeLoad L u v + |x - max (binaryShare L u v - g) 0|) / χ := by
  rw [← sub_div, abs_div, abs_of_pos hχ]
  exact div_le_div_of_nonneg_right (combined_error hL hu hv hs hg) hχ.le

theorem calibrated_combined_error {L u v g x : ℝ} (hL : 0 ≤ L) (hu : 0 ≤ u)
    (hv : 0 ≤ v) (hs : 0 < u + v) (hg : 0 ≤ g) :
    |g + x - binaryRatio u v| ≤ g + relativeLoad L u v +
      |x - max (binaryShare L u v - g) 0| := by
  have hpool : 0 < L + u + v := by linarith
  have hQ : 0 ≤ binaryShare L u v := div_nonneg hu hpool.le
  have hc := calibrated_clipping_error hQ hg
  have hl := (binary_loss hL hu hv hs).2.1
  have ht₁ := abs_sub_le (g + x) (g + max (binaryShare L u v - g) 0) (binaryRatio u v)
  have ht₂ := abs_sub_le (g + max (binaryShare L u v - g) 0)
    (binaryShare L u v) (binaryRatio u v)
  rw [add_sub_add_left_eq_sub] at ht₁
  linarith

theorem combined_limit {A : Type*} {f : Filter A} {L u v g x : A → ℝ} {p χ : ℝ}
    (hL : ∀ a, 0 ≤ L a) (hu : ∀ a, 0 ≤ u a)
    (hv : ∀ a, 0 ≤ v a) (hs : ∀ a, 0 < u a + v a) (hg : ∀ a, 0 ≤ g a)
    (ht : Tendsto g f (𝓝 0))
    (hr : Tendsto (fun a ↦ relativeLoad (L a) (u a) (v a)) f (𝓝 0))
    (he : Tendsto (fun a ↦ |x a - max (binaryShare (L a) (u a) (v a) - g a) 0|) f (𝓝 0))
    (hp : Tendsto (fun a ↦ binaryRatio (u a) (v a)) f (𝓝 p)) :
    Tendsto (fun a ↦ x a / χ) f (𝓝 (p / χ)) := by
  have hbound := fun a ↦ combined_error (x := x a) (hL a) (hu a) (hv a) (hs a) (hg a)
  have hzero : Tendsto (fun a ↦ x a - binaryRatio (u a) (v a)) f (𝓝 0) := by
    apply squeeze_zero_norm (fun a ↦ ?_) (by simpa using (ht.add hr).add he)
    simpa only [Real.norm_eq_abs] using hbound a
  have hx : Tendsto x f (𝓝 p) := by
    have h := hzero.add hp
    simpa only [sub_add_cancel, zero_add] using h
  exact hx.div_const χ

end
end MindFormal.SharedSupportRepresentation
