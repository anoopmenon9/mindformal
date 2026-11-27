import MindFormal.Tools.A699Shared.QuorumBlock
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A699Shared
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal

variable {Ω I : Type*} [mΩ : MeasurableSpace Ω] [Fintype I]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : I → ℝ≥0 → Ω → ℝ}

omit [Fintype I] in
theorem zeroEndpointProbability_mem [Finite I] (hB : BrownianFiltration μ ℱ B)
    {H ν : ℝ≥0} (hH : 0 < H) (hν : 0 < ν) {χ b : ℝ} (hχ : 0 < χ) (hb : 0 < b)
    (i : I) : zeroEndpointProbability ν χ b H ∈ Ioc (0 : ℝ) 1 := by
  refine ⟨ReflectedOU.erfc_pos _, ?_⟩
  rw [← source_zero_endpoint_probability hB hH hν hχ hb i]
  exact measureReal_le_one

/-- The residual tail after every deterministic horizon has the sharp
SF14 block factor. Iteration uses the full conditional block theorem,
with the actual failure event in the past. It does not assert independent
physical trials. At horizon zero it gives the printed geometric tail. -/
theorem quorum_geometric_tail (hB : BrownianFiltration μ ℱ B)
    {H ν : ℝ≥0} (hH : 0 < H) (hν : 0 < ν) (χ b : I → ℝ)
    (hχ : ∀ i, 0 < χ i) (hb : ∀ i, 0 < b i) (m : ℕ)
    (W : I → ℝ≥0 → Ω → ℝ) (hcW : ∀ i ω, Continuous (fun t ↦ W i t ω))
    (hW : ∀ᵐ ω ∂μ, ∀ i t, W i t ω = B i t ω)
    (X T : ℝ≥0 → Ω → I → ℝ) (hcX : ∀ ω, Continuous (fun t ↦ X t ω))
    (haX : ∀ i, StronglyAdapted ℱ (fun t ω ↦ X t ω i))
    (hx : ∀ᵐ ω ∂μ, ∀ i, ∀ K : ℝ≥0, ScalarDynamics K.coe_nonneg
      (restrictScalar K (fun t ↦ X t ω i) ((continuous_apply i).comp (hcX ω)))
      (restrictScalar K (fun t ↦ χ i * W i t ω) ((hcW i ω).const_mul (χ i)))
      (fun s ↦ ν * (T s.toNNReal ω i - X s.toNNReal ω i)))
    (hT : ∀ᵐ ω ∂μ, ∀ i t, 0 ≤ T t ω i) (s : ℝ≥0) (n : ℕ) :
    μ.real {ω | ((s + n * H : ℝ≥0) : WithTop ℝ≥0) < quorumHit X b m ω} ≤
      μ.real {ω | (s : WithTop ℝ≥0) < quorumHit X b m ω} *
        (1 - poissonBinomial (fun i ↦ zeroEndpointProbability ν (χ i) (b i) H) m) ^ n := by
  let q := 1 - poissonBinomial (fun i ↦ zeroEndpointProbability ν (χ i) (b i) H) m
  have hq : 0 ≤ q := sub_nonneg.mpr (poissonBinomial_bounds
    (fun i ↦ ⟨(zeroEndpointProbability_mem hB hH hν (hχ i) (hb i) i).1.le,
      (zeroEndpointProbability_mem hB hH hν (hχ i) (hb i) i).2⟩) m).2
  have hstop := isStoppingTime_quorumHit X haX hcX b m
  induction n with
  | zero => simp only [Nat.cast_zero, zero_mul, add_zero, pow_zero, mul_one, le_refl]
  | succ n ih =>
    let c : ℝ≥0 := s + n * H
    let A := {ω | (c : WithTop ℝ≥0) < quorumHit X b m ω}
    have hτ : IsStoppingTime ℱ (fun _ : Ω ↦ (c : WithTop ℝ≥0)) := isStoppingTime_const ℱ c
    have hA : MeasurableSet[hτ.measurableSpace] A := by
      rw [IsStoppingTime.measurableSpace_const]
      exact hstop.measurableSet_gt c
    have hblock := quorum_conditional_block_failure hB hH hν χ b hχ hb m
      W hcW hW X T hcX hx hT hτ hA
    have he : {ω | ω ∈ A ∧ ((c + H : ℝ≥0) : WithTop ℝ≥0) < quorumHit X b m ω} =
        {ω | ((s + (n + 1) * H : ℝ≥0) : WithTop ℝ≥0) < quorumHit X b m ω} := by
      have hc : c + H = s + (n + 1) * H := by dsimp [c]; ring
      ext ω
      simp only [mem_ofPred_eq, hc, A]
      exact and_iff_right_of_imp (fun h ↦ lt_of_le_of_lt
        (WithTop.coe_le_coe.mpr (by dsimp [c]; nlinarith [H.coe_nonneg])) h)
    rw [he] at hblock
    calc
      _ ≤ μ.real A * q := by simpa only [Nat.cast_add, Nat.cast_one] using hblock
      _ ≤ (μ.real {ω | (s : WithTop ℝ≥0) < quorumHit X b m ω} * q ^ n) * q :=
        mul_le_mul_of_nonneg_right ih hq
      _ = _ := by rw [pow_succ, mul_assoc]

end
end MindFormal.A699Shared
