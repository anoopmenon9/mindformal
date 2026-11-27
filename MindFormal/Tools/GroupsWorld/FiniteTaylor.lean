import MindFormal.Tools.GroupsWorld.SecondTaylor
set_option linter.style.header false

/-! Uniform C² Taylor control on compact state ranges, and vanishing
partition remainders under an actual sum-square increment bound. -/

namespace MindFormal.GroupsWorld
noncomputable section
open Set Filter
open scoped NNReal Topology
open MathFin.QuadraticVariationL2 MathFin.ItoIntegralBrownian
  MathFin.AdaptedQuadraticVariation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem uniform_secondTaylor_bound [ProperSpace E] {F : E → ℝ} (hF : ContDiff ℝ 2 F)
    (R : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ Metric.closedBall (0 : E) R,
      ∀ y ∈ Metric.closedBall (0 : E) R, ‖y - x‖ < δ →
        |secondTaylorRemainder F x y| ≤ ε * ‖y - x‖ ^ 2 := by
  have hu := (isCompact_closedBall (0 : E) R).uniformContinuousOn_of_continuous
    (secondFDeriv_continuous hF).continuousOn
  obtain ⟨δ, hδ, hmod⟩ := Metric.uniformContinuousOn_iff.mp hu ε hε
  refine ⟨δ, hδ, fun x hx y hy hxy ↦ abs_secondTaylorRemainder_le hF x y ε ?_⟩
  intro s hs
  have hp : x + s • (y - x) ∈ Metric.closedBall (0 : E) R := by
    have hm := (convex_closedBall (0 : E) R) hx hy (sub_nonneg.mpr hs.2) hs.1
      (show (1 - s) + s = 1 by ring)
    convert hm using 1; module
  have hdist : dist (x + s • (y - x)) x < δ := by
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg hs.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) hs.2).trans_lt hxy
  simpa only [dist_eq_norm] using (hmod _ hp _ hx hdist).le

omit [NormedSpace ℝ E] in
theorem eventually_norm_sub_unifPart_lt (T : ℝ≥0) {x : ℝ≥0 → E}
    (hx : ContinuousOn x (Icc 0 T)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ k < n,
      ‖x (unifPart T n (k + 1)) - x (unifPart T n k)‖ < ε := by
  obtain ⟨δ, hδ, hmod⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hx) ε hε
  filter_upwards [(tendsto_const_div_atTop_nhds_zero_nat (T : ℝ)).eventually_lt_const hδ]
    with n hn k hk
  rw [← dist_eq_norm]
  apply hmod _ ⟨bot_le, unifPart_le_T hk⟩ _ ⟨bot_le, unifPart_le_T hk.le⟩
  rwa [NNReal.dist_eq, unifPart_succ_sub, abs_of_nonneg (by positivity)]

theorem secondTaylor_partition_tendsto_zero [ProperSpace E]
    {F : E → ℝ} (hF : ContDiff ℝ 2 F) (T : ℝ≥0) {x : ℝ≥0 → E}
    (hx : ContinuousOn x (Icc 0 T)) {ν : ℕ → ℕ} (hν : Tendsto ν atTop atTop) {Q : ℝ}
    (hQ : ∀ᶠ n in atTop, ∑ k ∈ Finset.range (ν n),
      ‖x (unifPart T (ν n) (k + 1)) - x (unifPart T (ν n) k)‖ ^ 2 ≤ Q) :
    Tendsto (fun n ↦ ∑ k ∈ Finset.range (ν n), secondTaylorRemainder F
      (x (unifPart T (ν n) k)) (x (unifPart T (ν n) (k + 1)))) atTop (𝓝 0) := by
  obtain ⟨R, hR⟩ := isCompact_Icc.exists_bound_of_continuousOn hx
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  have hη : 0 < ε / (|Q| + 1) := by positivity
  obtain ⟨δ, hδ, hTaylor⟩ := uniform_secondTaylor_bound hF R hη
  filter_upwards [hν.eventually (eventually_norm_sub_unifPart_lt T hx hδ), hQ]
    with n hn hQn
  have hmem {k : ℕ} (hk : k ≤ ν n) : x (unifPart T (ν n) k) ∈ Metric.closedBall (0 : E) R := by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact hR _ ⟨bot_le, unifPart_le_T hk⟩
  rw [Real.dist_eq, sub_zero]
  calc
    _ ≤ ∑ k ∈ Finset.range (ν n), ε / (|Q| + 1) *
        ‖x (unifPart T (ν n) (k + 1)) - x (unifPart T (ν n) k)‖ ^ 2 :=
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k hk ↦
        hTaylor _ (hmem (Finset.mem_range.mp hk).le) _ (hmem (Finset.mem_range.mp hk))
          (hn k (Finset.mem_range.mp hk)))
    _ = ε / (|Q| + 1) * ∑ k ∈ Finset.range (ν n),
        ‖x (unifPart T (ν n) (k + 1)) - x (unifPart T (ν n) k)‖ ^ 2 :=
      (Finset.mul_sum _ _ _).symm
    _ ≤ ε / (|Q| + 1) * |Q| := mul_le_mul_of_nonneg_left
      (hQn.trans (le_abs_self Q)) hη.le
    _ < ε := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      nlinarith [abs_nonneg Q]

end
end MindFormal.GroupsWorld
