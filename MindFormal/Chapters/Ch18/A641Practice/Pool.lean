import MindFormal.Run.A641Practice.Pool
import MindTag

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A641Practice
noncomputable section
open Set
open scoped BigOperators
variable {C T Λ : Type*} {n : ℕ} [Fintype C]

/-- Added cue support under exactly the printed matched rival and strict
positive-branch conditions. The inputs are the full assembled inputs. -/
@[clause "23.8" 8]
theorem result_23_8_8_L646 (d : MindDriftData C n T Λ) (u u' q q' : C → ℝ)
    (s s' : MindState C n T Λ) (i : C)
    (hother : ∀ j, j ≠ i → assembledInputs d u' q' s' j = assembledInputs d u q s j)
    (hi : assembledInputs d u q s i < assembledInputs d u' q' s' i)
    (hbranch : d.activity.g < assembledInputs d u' q' s' i /
      pool d.activity.σ (assembledInputs d u' q' s')) :
    normalizedTarget d.activity.σ d.activity.g (assembledInputs d u q s) i <
      normalizedTarget d.activity.σ d.activity.g (assembledInputs d u' q' s') i := by
  have hP := pool_pos _ (assembledInputs d u q s) d.activity.σ_pos (fun _ ↦ d.transform.nonneg _)
  have hP' := pool_pos _ (assembledInputs d u' q' s') d.activity.σ_pos (fun _ ↦ d.transform.nonneg _)
  have hd := only_coordinate_pool_difference d.activity.σ _ _ i hother
  have hQ := rival_pool_positive d u q s i
  dsimp only [rivalPool] at hQ
  apply (strict_target_change hP hP').mpr
  exact ⟨by nlinarith [mul_pos hQ (sub_pos.mpr hi)], hbranch⟩

/-- The exact opposite meaning direction, including simultaneous added
meaning support and clipping. Failure to repay the whole pool charge is
the first inequality; strictness also needs the old positive branch. -/
@[clause "23.8" 9]
theorem result_23_8_9_L646 (d : MindDriftData C n T Λ) (u u' q q' : C → ℝ)
    (s s' : MindState C n T Λ) (j : C) :
    normalizedTarget d.activity.σ d.activity.g (assembledInputs d u' q' s') j <
      normalizedTarget d.activity.σ d.activity.g (assembledInputs d u q s) j ↔
    pool d.activity.σ (assembledInputs d u q s)*
      (assembledInputs d u' q' s' j-assembledInputs d u q s j) <
      assembledInputs d u q s j*(pool d.activity.σ (assembledInputs d u' q' s')-
        pool d.activity.σ (assembledInputs d u q s)) ∧
      d.activity.g < assembledInputs d u q s j/pool d.activity.σ (assembledInputs d u q s) := by
  have hP := pool_pos _ (assembledInputs d u q s) d.activity.σ_pos (fun _ ↦ d.transform.nonneg _)
  have hP' := pool_pos _ (assembledInputs d u' q' s') d.activity.σ_pos (fun _ ↦ d.transform.nonneg _)
  unfold normalizedTarget
  rw [strict_target_change hP' hP]
  constructor <;> rintro ⟨h,hg⟩ <;> exact ⟨by nlinarith, hg⟩

/-- AS4.10 on the entire declared affine comparison. Every numerator
contributes to poolSlope; no below-bar competitor is omitted. -/
@[clause "23.8" 15]
theorem result_23_8_15_L646 {d : MindDriftData C n T Λ}
    (F : AffineCompleteComparison d) (j : C) {α : ℝ} (hα : 0 < α) :
    (∀ z ∈ Icc 0 F.maxCue,
      (F.baseline j+F.slope j*z)-(d.activity.g+α)*(F.basePool+F.poolSlope*z) =
        (F.baseline j-(d.activity.g+α)*F.basePool)+
          (F.slope j-(d.activity.g+α)*F.poolSlope)*z ∧
      HasDerivAt (fun z ↦ (F.baseline j+F.slope j*z)/(F.basePool+F.poolSlope*z))
        ((F.slope j*F.basePool-F.poolSlope*F.baseline j)/(F.basePool+F.poolSlope*z)^2) z) ∧
    (F.baseline j < (d.activity.g+α)*F.basePool →
      (F.slope j ≤ (d.activity.g+α)*F.poolSlope → ∀ z ∈ Icc 0 F.maxCue,
        normalizedTarget d.activity.σ d.activity.g
          (assembledInputs d (F.input z) (F.pulse z) (F.state z)) j < α) ∧
      ((d.activity.g+α)*F.poolSlope < F.slope j → ∀ z ∈ Icc 0 F.maxCue,
        α ≤ normalizedTarget d.activity.σ d.activity.g
          (assembledInputs d (F.input z) (F.pulse z) (F.state z)) j ↔
        ((d.activity.g+α)*F.basePool-F.baseline j)/
          (F.slope j-(d.activity.g+α)*F.poolSlope) ≤ z)) := by
  refine ⟨?_, ?_⟩
  · intro z hz
    exact ⟨affine_margin _ _ _ _ _ _, affine_share_derivative (F.pool_pos hz).ne'⟩
  · intro hstart
    constructor
    · intro hslope z hz
      have hm := affine_no_entry (show F.baseline j-(d.activity.g+α)*F.basePool < 0 by linarith)
        hslope hz.1
      exact lt_of_not_ge (fun h ↦ (not_le_of_gt hm) ((F.support hz hα j).mp h))
    · intro hslope z hz
      rw [F.support hz hα j, affine_entry_threshold hslope]

/-- Old and new meanings are tested concurrently in the same complete
affine background. This is a support comparison rather than acquisition. -/
@[clause "23.8" 16]
theorem result_23_8_16_L646 {d : MindDriftData C n T Λ}
    (F : AffineCompleteComparison d) (old new : C) {α : ℝ} (hα : 0 < α)
    (hold : (d.activity.g+α)*F.basePool ≤ F.baseline old)
    (holdSlope : (d.activity.g+α)*F.poolSlope ≤ F.slope old)
    (hnew : F.baseline new < (d.activity.g+α)*F.basePool)
    (hnewSlope : F.slope new ≤ (d.activity.g+α)*F.poolSlope) :
    ∀ z ∈ Icc 0 F.maxCue,
      α ≤ normalizedTarget d.activity.σ d.activity.g
        (assembledInputs d (F.input z) (F.pulse z) (F.state z)) old ∧
      normalizedTarget d.activity.σ d.activity.g
        (assembledInputs d (F.input z) (F.pulse z) (F.state z)) new < α := by
  intro z hz
  refine ⟨(F.support hz hα old).mpr (affine_old_preserved (sub_nonneg.mpr hold) holdSlope hz.1), ?_⟩
  have hm := affine_no_entry (show F.baseline new-(d.activity.g+α)*F.basePool < 0 by linarith)
    hnewSlope hz.1
  exact lt_of_not_ge (fun h ↦ (not_le_of_gt hm) ((F.support hz hα new).mp h))

/-- Smaller floor at matched complete numerators lowers the attained raw
requirement. Inverse ranges remain explicit on both sides. -/
@[clause "23.8" 32]
theorem result_23_8_32_L646 (d : MindDriftData C n T Λ) (u q : C → ℝ)
    (s : MindState C n T Λ) (i : C) {z σ' : ℝ} (hz : 0 < z)
    (hz1 : z < 1-d.activity.g) (hσ : σ' ≤ d.activity.σ)
    (rsmall : RequiredRaw d.transform d.activity.g z
      (rivalPool d u q s i-(d.activity.σ-σ')))
    (rold : RequiredRaw d.transform d.activity.g z (rivalPool d u q s i)) :
    rsmall.raw ≤ rold.raw := by
  apply required_raw_mono rsmall rold
    (div_pos (add_pos d.activity.g_pos hz) (by linarith)).le
  linarith

/-- The clipping threshold has the same matched-background direction.
This orders raw requirements, not whole native continuations. -/
@[clause "23.8" 33]
theorem result_23_8_33_L646 (d : MindDriftData C n T Λ) (u q : C → ℝ)
    (s : MindState C n T Λ) (i : C) {z g' : ℝ}
    (hz1 : z < 1-d.activity.g) (hg : g' ≤ d.activity.g)
    (rsmall : RequiredRaw d.transform g' z (rivalPool d u q s i))
    (rold : RequiredRaw d.transform d.activity.g z (rivalPool d u q s i)) :
    rsmall.raw ≤ rold.raw := by
  apply (transform_order_at_positive d.transform rsmall.positive).mp
  rw [rsmall.attained, rold.attained]
  simpa only [sub_add_eq_sub_sub] using threshold_requirement_direction
    (θ := g'+z) (θ' := d.activity.g+z) (by linarith) (by linarith)
    (rival_pool_positive d u q s i).le

end
end MindFormal.A641Practice
