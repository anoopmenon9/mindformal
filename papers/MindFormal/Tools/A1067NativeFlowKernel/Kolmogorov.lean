/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/
import BrownianMotion.Continuity.KolmogorovChentsov
import BrownianMotion.Continuity.CoveringNumber
set_option linter.style.header false

/-! **Continuous versions of random fields on a Euclidean parameter space** (Kolmogorov–Chentsov;
P3-12 §1.1 and P3-61 C.2 apply it to the localized flows). A family `X θ` of random elements of a
complete separable metric space, indexed by `θ` in a Euclidean space of dimension `d`, with
`𝔼 d(X θ, X θ')^p ≤ M |θ − θ'|^q` for some `q > d`, has a modification that is continuous in `θ`
on every sample. The parameter space is covered by the open balls of radius `n + 1`, whose
covering numbers at scale `ε` are at most `(6(n + 1))^d ε^{-d}`. -/

namespace MindFormal.A1067NativeFlowKernel
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Topology TopologicalSpace
open scoped NNReal ENNReal

variable {ι : Type*} [Fintype ι]

theorem ediam_ball_le (r : ℝ≥0) :
    Metric.ediam (Metric.ball (0 : EuclideanSpace ℝ ι) r) ≤ 2 * r := by
  refine (Metric.ediam_mono Metric.ball_subset_closedBall).trans ?_
  rw [← Metric.closedEBall_coe]
  exact Metric.ediam_closedEBall_le

/-- **The covering numbers of a Euclidean ball.** -/
theorem hasBoundedCoveringNumber_ball [Nonempty ι] {r : ℝ≥0} (hr : 0 < r) :
    HasBoundedCoveringNumber (Metric.ball (0 : EuclideanSpace ℝ ι) r)
      ((6 * r : ℝ≥0∞) ^ (Fintype.card ι : ℝ)) (Fintype.card ι) where
  ediam_lt_top := (ediam_ball_le r).trans_lt (by simpa using ENNReal.mul_lt_top (by simp) (by simp))
  coveringNumber_le ε hε := by
    have hd : Module.finrank ℝ (EuclideanSpace ℝ ι) = Fintype.card ι := finrank_euclideanSpace
    have hε2 : (ε : ℝ≥0∞) ≤ 2 * r := hε.trans (ediam_ball_le r)
    rcases eq_or_ne ε 0 with h0 | h0
    · subst h0
      simp only [ENNReal.coe_zero, ENNReal.inv_zero]
      rw [ENNReal.top_rpow_of_pos (by exact_mod_cast Fintype.card_pos), ENNReal.mul_top]
      · exact le_top
      · simp [hr.ne']
    have hsub : Metric.ball (0 : EuclideanSpace ℝ ι) r ⊆ Metric.closedEBall 0 r := by
      rw [Metric.closedEBall_coe]
      exact Metric.ball_subset_closedBall
    have h1 := Metric.coveringNumber_subset_le (ε := ε) hsub
    have h2 := coveringNumber_closedBall_le (ε / 2) (0 : EuclideanSpace ℝ ι) r
    rw [hd] at h2
    have hε0 : (ε : ℝ≥0∞) ≠ 0 := by exact_mod_cast h0
    have h3 : (2 * r / ((ε / 2 : ℝ≥0) : ℝ≥0∞) + 1) ≤ 6 * r * (ε : ℝ≥0∞)⁻¹ := by
      have hone : (1 : ℝ≥0∞) ≤ 2 * r * (ε : ℝ≥0∞)⁻¹ := by
        rw [← div_eq_mul_inv, ENNReal.le_div_iff_mul_le (Or.inl hε0) (Or.inl ENNReal.coe_ne_top),
          one_mul]
        exact hε2
      calc 2 * r / ((ε / 2 : ℝ≥0) : ℝ≥0∞) + 1 = 4 * r * (ε : ℝ≥0∞)⁻¹ + 1 := by
            rw [ENNReal.coe_div two_ne_zero, ENNReal.coe_two, div_eq_mul_inv, div_eq_mul_inv,
              ENNReal.mul_inv (Or.inl hε0) (Or.inl ENNReal.coe_ne_top), inv_inv]
            ring
        _ ≤ 4 * r * (ε : ℝ≥0∞)⁻¹ + 2 * r * (ε : ℝ≥0∞)⁻¹ := add_le_add le_rfl hone
        _ = 6 * r * (ε : ℝ≥0∞)⁻¹ := by ring
    calc (Metric.coveringNumber ε (Metric.ball (0 : EuclideanSpace ℝ ι) r) : ℝ≥0∞)
        ≤ Metric.coveringNumber (ε / 2) (Metric.closedEBall (0 : EuclideanSpace ℝ ι) r) := by
          exact_mod_cast h1
      _ ≤ (2 * r / ((ε / 2 : ℝ≥0) : ℝ≥0∞) + 1) ^ Fintype.card ι := h2
      _ ≤ (6 * r * (ε : ℝ≥0∞)⁻¹) ^ Fintype.card ι := pow_le_pow_left₀ bot_le h3 _
      _ = (6 * r : ℝ≥0∞) ^ (Fintype.card ι : ℝ) * (ε : ℝ≥0∞)⁻¹ ^ (Fintype.card ι : ℝ) := by
          rw [ENNReal.rpow_natCast, ENNReal.rpow_natCast, mul_pow]

/-- **The Euclidean space is covered by balls of bounded covering numbers.** -/
theorem isCoverWithBoundedCoveringNumber_balls [Nonempty ι] :
    IsCoverWithBoundedCoveringNumber (fun n : ℕ ↦ Metric.ball (0 : EuclideanSpace ℝ ι) (n + 1))
      univ (fun n ↦ (6 * ((n + 1 : ℕ) : ℝ≥0) : ℝ≥0∞) ^ (Fintype.card ι : ℝ))
      (fun _ ↦ Fintype.card ι) where
  c_ne_top n := ENNReal.rpow_ne_top_of_nonneg (by positivity)
    (ENNReal.mul_ne_top ENNReal.ofNat_ne_top ENNReal.coe_ne_top)
  d_pos _ := by exact_mod_cast Fintype.card_pos
  isOpen _ := Metric.isOpen_ball
  totallyBounded _ := (isCompact_closedBall _ _).totallyBounded.subset Metric.ball_subset_closedBall
  hasBoundedCoveringNumber n := by
    have h := hasBoundedCoveringNumber_ball (ι := ι) (r := ((n + 1 : ℕ) : ℝ≥0)) (by positivity)
    convert h using 2
    push_cast; rfl
  mono n m hnm := Metric.ball_subset_ball (by exact_mod_cast Nat.add_le_add_right hnm 1)
  subset_iUnion := fun θ _ ↦ by
    obtain ⟨n, hn⟩ := exists_nat_gt ‖θ‖
    exact mem_iUnion.mpr ⟨n, by rw [mem_ball_zero_iff]; linarith⟩

variable {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
  [EMetricSpace E] [Nonempty E] [MeasurableSpace E] [BorelSpace E] [CompleteSpace E]
  [SecondCountableTopology E]

/-- **A continuous modification of a random field on a Euclidean space** (Kolmogorov–Chentsov):
if `𝔼 d(X θ, X θ')^p ≤ M |θ − θ'|^q` with `q` larger than the dimension, some modification is
continuous in `θ` on every sample. -/
theorem exists_continuous_modification_field [Nonempty ι] {X : EuclideanSpace ℝ ι → Ω → E}
    (hX : ∀ θ, Measurable (X θ)) {p q : ℝ} (hp : 0 < p) (hq : (Fintype.card ι : ℝ) < q)
    {M : ℝ≥0} (hK : ∀ θ θ', ∫⁻ ω, edist (X θ ω) (X θ' ω) ^ p ∂μ ≤ M * edist θ θ' ^ q) :
    ∃ Y : EuclideanSpace ℝ ι → Ω → E, (∀ θ, Measurable (Y θ)) ∧ (∀ θ, Y θ =ᵐ[μ] X θ) ∧
      ∀ ω, Continuous fun θ ↦ Y θ ω := by
  have hd : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have hKP : IsKolmogorovProcess X μ p q M :=
    { measurablePair := fun s t ↦ by
        rw [(Prod.borelSpace (α := E) (β := E)).measurable_eq.symm]
        exact (hX s).prodMk (hX t)
      kolmogorovCondition := hK
      p_pos := hp
      q_pos := hd.trans hq }
  obtain ⟨Y, hYm, hYe, hYh, -⟩ :=
    exists_modification_holder''' isCoverWithBoundedCoveringNumber_balls
    hKP (fun n ↦ ENNReal.rpow_ne_top_of_nonneg (by positivity)
      (ENNReal.mul_ne_top ENNReal.ofNat_ne_top ENNReal.coe_ne_top)) hd hq
  refine ⟨Y, hYm, hYe, fun ω ↦ continuous_iff_continuousAt.mpr fun θ ↦ ?_⟩
  obtain ⟨U, hU, hH⟩ := hYh ω θ
  obtain ⟨β, hβ0, hβ⟩ := exists_between (div_pos (sub_pos.mpr hq) hp)
  obtain ⟨C, hC⟩ := hH ⟨β, hβ0.le⟩ hβ0 hβ
  exact (hC.continuousOn (by exact_mod_cast hβ0)).continuousAt hU
end
end MindFormal.A1067NativeFlowKernel
