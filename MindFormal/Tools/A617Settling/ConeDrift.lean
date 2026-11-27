import MindFormal.Tools.A617Settling.ConeMargin
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

/-! Brownian cone excursions dominate every finite linear drift.
The deterministic deduction is uniform in the entering values. -/
namespace MindFormal.A617Settling
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal

def shrinkingTimes (n : ℕ) : ℝ≥0 := ((n : ℝ≥0) + 1)⁻¹

theorem shrinkingTimes_pos (n : ℕ) : 0 < shrinkingTimes n := by
  unfold shrinkingTimes
  positivity

theorem shrinkingTimes_tendsto : Tendsto shrinkingTimes atTop (𝓝 0) := by
  apply NNReal.tendsto_coe.mp
  simpa only [shrinkingTimes, NNReal.coe_inv, NNReal.coe_add, NNReal.coe_natCast,
    NNReal.coe_one, NNReal.coe_zero, Function.comp_def] using
    (tendsto_inv_atTop_zero.comp
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds) :
      Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0))

theorem shrinkingTimes_antitone : Antitone shrinkingTimes := by
  intro n m hnm
  have hnm' : (n : ℝ≥0) ≤ m := by exact_mod_cast hnm
  exact inv_anti₀ (by positivity : (0 : ℝ≥0) < n + 1)
    (add_le_add hnm' le_rfl)

theorem normalized_margin {J : Type*} (x v w : J) (z : J → ℝ)
    {t : ℝ≥0} (ht : 0 < t)
    (h : (fun j ↦ (Real.sqrt t)⁻¹ * z j) ∈ marginCone x v w) :
    (1 / 10 : ℝ) * (|z v| + |z w|) + Real.sqrt t < z x := by
  have hs : 0 < Real.sqrt t := Real.sqrt_pos.mpr (by exact_mod_cast ht)
  apply (mul_lt_mul_iff_right₀ (inv_pos.mpr hs)).mp
  change (1 / 10 : ℝ) * (|(Real.sqrt t)⁻¹ * z v| +
    |(Real.sqrt t)⁻¹ * z w|) + 1 < (Real.sqrt t)⁻¹ * z x at h
  rw [abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hs)] at h
  convert h using 1
  rw [mul_add, inv_mul_cancel₀ hs.ne']
  ring

theorem marginRecurrence_dominates {J : Type*}
    (r : ℕ → ℝ≥0) (hr : Tendsto r atTop (𝓝 0)) (hpos : ∀ n, 0 < r n)
    (x v w : J) (b : J → ℝ≥0 → ℝ) (hb : b ∈ marginRecurrence r x v w)
    (ε : ℝ) (hε : 0 < ε) (K : ℝ) (δ : ℝ≥0) (hδ : 0 < δ) :
    ∃ t : ℝ≥0, 0 < t ∧ t < δ ∧
      K * (t : ℝ) < ε * (b x t - (1 / 10 : ℝ) * (|b v t| + |b w t|)) := by
  have hs : Tendsto (fun n ↦ Real.sqrt (r n)) atTop (𝓝 (0 : ℝ)) := by
    simpa only [Real.sqrt_zero, NNReal.coe_zero, Function.comp_def] using
      Real.continuous_sqrt.continuousAt.tendsto.comp (NNReal.tendsto_coe.mpr hr)
  have he : ∀ᶠ n in atTop, K * Real.sqrt (r n) < ε :=
    (tendsto_const_nhds.mul hs).eventually (gt_mem_nhds (by simpa using hε))
  have hd : ∀ᶠ n in atTop, r n < δ := hr.eventually (gt_mem_nhds hδ)
  obtain ⟨N, hN⟩ := eventually_atTop.mp (he.and hd)
  have hb' : ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧
      (fun j ↦ (Real.sqrt (r n))⁻¹ * b j (r n)) ∈ marginCone x v w := by
    simp only [marginRecurrence, tailEvent, mem_iInter, mem_iUnion, mem_preimage] at hb
    intro N
    obtain ⟨n, hn, hc⟩ := hb N
    exact ⟨n, hn, hc⟩
  obtain ⟨n, hn, hc⟩ := hb' N
  have hcn := normalized_margin x v w (fun j ↦ b j (r n)) (hpos n) hc
  have hsq : Real.sqrt (r n) ^ 2 = (r n : ℝ) := Real.sq_sqrt (r n).coe_nonneg
  have hsp : 0 < Real.sqrt (r n) := Real.sqrt_pos.mpr (by exact_mod_cast hpos n)
  have hmul := mul_lt_mul_of_pos_right (hN n hn).1 hsp
  have hmul' : K * (r n : ℝ) < ε * Real.sqrt (r n) := by
    calc
      K * (r n : ℝ) = K * Real.sqrt (r n) * Real.sqrt (r n) := by
        rw [mul_assoc, ← pow_two, hsq]
      _ < _ := hmul
  refine ⟨r n, hpos n, (hN n hn).2, ?_⟩
  nlinarith only [hmul', mul_lt_mul_of_pos_left hcn hε]

variable {Ω J : Type*} [mΩ : MeasurableSpace Ω] [Finite J]
  {ℱ : Filtration ℝ≥0 mΩ} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {B : J → ℝ≥0 → Ω → ℝ}

theorem stopping_cone_dominates (hB : BrownianFiltration μ ℱ B)
    (x v w : J) (hxv : x ≠ v) (hxw : x ≠ w) {τ : Ω → ℝ≥0}
    (hτ : IsStoppingTime ℱ (fun ω ↦ (τ ω : WithTop ℝ≥0))) :
    ∀ᵐ ω ∂μ, ∀ ε : ℝ, 0 < ε → ∀ K : ℝ, ∀ δ : ℝ≥0, 0 < δ →
      ∃ t : ℝ≥0, 0 < t ∧ t < δ ∧
        K * (t : ℝ) < ε * (BrownianFiltration.futureAt B τ ω x t -
          (1 / 10 : ℝ) * (|BrownianFiltration.futureAt B τ ω v t| +
            |BrownianFiltration.futureAt B τ ω w t|)) := by
  filter_upwards [stopping_margin_recurrence hB x v w hxv hxw shrinkingTimes
    shrinkingTimes_tendsto shrinkingTimes_antitone (fun n ↦ (shrinkingTimes_pos n).ne') hτ]
    with ω hω ε hε K δ hδ
  exact marginRecurrence_dominates shrinkingTimes shrinkingTimes_tendsto shrinkingTimes_pos
    x v w _ hω ε hε K δ hδ

end
end MindFormal.A617Settling
