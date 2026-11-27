import MindFormal.Tools.A699Shared.QuorumTail
import MindFormal.Tools.A699Shared.ResidualMean
import MindFormal.Tools.A699Shared.TruncatedTime
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A699Shared
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal

variable {Ω I : Type*} [mΩ : MeasurableSpace Ω] [Fintype I]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : I → ℝ≥0 → Ω → ℝ}

/-- The SF14 residual mean with the heterogeneous Poisson-binomial block
success probability. Its finite mean and eventual raw quorum follow from
the original conditional block estimate. No reset, independent physical
trial, finiteness, or integrability premise is used. The cap term can be
replaced by the finite-horizon bound in `truncated_mean_bounds`. -/
theorem quorum_mean (hB : BrownianFiltration μ ℱ B)
    {H ν : ℝ≥0} (hH : 0 < H) (hν : 0 < ν) (χ b : I → ℝ)
    (hχ : ∀ i, 0 < χ i) (hb : ∀ i, 0 < b i) {m : ℕ} (hm : m ≤ Fintype.card I)
    (W : I → ℝ≥0 → Ω → ℝ) (hcW : ∀ i ω, Continuous (fun t ↦ W i t ω))
    (hW : ∀ᵐ ω ∂μ, ∀ i t, W i t ω = B i t ω)
    (X T : ℝ≥0 → Ω → I → ℝ) (hcX : ∀ ω, Continuous (fun t ↦ X t ω))
    (haX : ∀ i, StronglyAdapted ℱ (fun t ω ↦ X t ω i))
    (hx : ∀ᵐ ω ∂μ, ∀ i, ∀ K : ℝ≥0, ScalarDynamics K.coe_nonneg
      (restrictScalar K (fun t ↦ X t ω i) ((continuous_apply i).comp (hcX ω)))
      (restrictScalar K (fun t ↦ χ i * W i t ω) ((hcW i ω).const_mul (χ i)))
      (fun s ↦ ν * (T s.toNNReal ω i - X s.toNNReal ω i)))
    (hT : ∀ᵐ ω ∂μ, ∀ i t, 0 ≤ T t ω i) (s : ℝ≥0) :
    let π := poissonBinomial (fun i ↦ zeroEndpointProbability ν (χ i) (b i) H) m
    (∫⁻ ω, quorumHit X b m ω ∂μ) ≤
      (∫⁻ ω, min (quorumHit X b m ω) s ∂μ) +
        μ {ω | (s : WithTop ℝ≥0) < quorumHit X b m ω} * H / ENNReal.ofReal π ∧
    (∫⁻ ω, quorumHit X b m ω ∂μ) < ∞ ∧
      ∀ᵐ ω ∂μ, quorumHit X b m ω < ∞ := by
  intro π
  have hp := poissonBinomial_positive
    (fun i ↦ zeroEndpointProbability_mem hB hH hν (hχ i) (hb i) i) hm
  have hple := (poissonBinomial_bounds
    (fun i ↦ ⟨(zeroEndpointProbability_mem hB hH hν (hχ i) (hb i) i).1.le,
      (zeroEndpointProbability_mem hB hH hν (hχ i) (hb i) i).2⟩) m).2
  have hq : 0 ≤ 1 - π := sub_nonneg.mpr hple
  have ht (n : ℕ) : μ {ω | ((s + n * H : ℝ≥0) : WithTop ℝ≥0) < quorumHit X b m ω} ≤
      μ {ω | (s : WithTop ℝ≥0) < quorumHit X b m ω} * ENNReal.ofReal (1 - π) ^ n := by
    have hh := ENNReal.ofReal_le_ofReal
      (quorum_geometric_tail hB hH hν χ b hχ hb m W hcW hW X T hcX haX hx hT s n)
    change ENNReal.ofReal _ ≤ ENNReal.ofReal (μ.real _ * (1 - π) ^ n) at hh
    simpa only [measureReal_def, ENNReal.ofReal_mul ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal (measure_ne_top _ _), ENNReal.ofReal_pow hq] using hh
  have hmeas : Measurable (quorumHit X b m) :=
    IsStoppingTime.measurable' (isStoppingTime_quorumHit X haX hcX b m)
  have hmean := mean_le_cap_add_geometric (quorumHit X b m) hmeas s H hH
    (measure_ne_top _ _) (ENNReal.ofReal_lt_one.mpr (by linarith)) ht
  have he : 1 - ENNReal.ofReal (1 - π) = ENNReal.ofReal π := by
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 hq]
    congr 1
    ring
  rw [he] at hmean
  exact ⟨hmean.1, hmean.2, ae_lt_top hmeas hmean.2.ne⟩

end
end MindFormal.A699Shared
