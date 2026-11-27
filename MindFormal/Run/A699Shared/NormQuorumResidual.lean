import MindFormal.Run.A699Shared.NormQuorumTime
import MindFormal.Run.A699Shared.NormQuorumMean
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A699Shared
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld GivenCompleteHistory
open scoped NNReal ENNReal

variable {Ω A J I : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Fintype J] [Fintype I]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)

/-- The full SF14 native residual-mean certificate. The finite-horizon
comparison and its single failure allowance are combined with the
proved full-history conditional block estimate. Globally constant
positive norms and orthogonality are imposed on actual native rows;
all targets, writers and inputs continue. No finite mean, eventual hit,
independent physical trials, or desired law is an input. -/
theorem native_quorum_residual_certificate (a : A) (concept : I ↪ Fin (N a))
    (D : NativeOrthogonalActivities E a concept) {Δ : ℝ≥0} (hΔ : 0 < Δ)
    (H : ℝ≥0) (start b : I → ℝ) (hbpos : ∀ i, 0 < b i)
    {m : ℕ} (hm : m ≤ Fintype.card I)
    (hstart : ∀ᵐ ω ∂μ, ∀ i, activity E.observed a 0 ω (concept i) = start i)
    (lo hi : I → ℝ → ℝ) (hlo : ∀ i, IntervalIntegrable (lo i) volume 0 H)
    (hhi : ∀ i, IntervalIntegrable (hi i) volume 0 H)
    (good : Set Ω) (hb : NativeQuorumEnclosure E a concept H lo hi good)
    (ε : ℝ) (hε : μ.real goodᶜ ≤ ε) :
    let τ := quorumHit (nativeActivities E a concept) b m
    let Plo := quorumLowerCertificate D.filtration H (nativeRate E a) lo hlo start D.χ b m ε
    let π := poissonBinomial
      (fun i ↦ zeroEndpointProbability (nativeRate E a) (D.χ i) (b i) Δ) m
    (∫⁻ ω, τ ω ∂μ) ≤
      (∫⁻ t in Ioo (0 : ℝ) H, ENNReal.ofReal (1 - Plo t)) +
        ENNReal.ofReal (1 - Plo H) * Δ / ENNReal.ofReal π ∧
    (∫⁻ ω, τ ω ∂μ) < ∞ ∧ ∀ᵐ ω ∂μ, τ ω < ∞ := by
  intro τ Plo π
  have hc := native_norm_quorum_certificate E a concept D H start b m hstart
    lo hi hlo hhi good hb ε hε
  have hmeas : Measurable τ := (isStoppingTime_quorumHit (nativeActivities E a concept)
    (nativeActivities_adapted E a concept)
    (nativeActivities_continuous E a concept) b m).measurable'
  have hmean := native_quorum_mean E a concept D hΔ b hbpos hm H
  have hcap := (truncated_mean_bounds τ hmeas H Plo (fun _ ↦ 1)
    (fun t ht ↦ ⟨(hc t ⟨ht.1.le, ht.2.le⟩).1, measureReal_le_one⟩)).2
  have hres := residual_probability_le τ hmeas H
    (by simpa only [ENNReal.ofReal_coe_nnreal] using (hc H ⟨H.coe_nonneg, le_rfl⟩).1)
  refine ⟨hmean.1.trans (add_le_add hcap ?_), hmean.2⟩
  exact ENNReal.div_le_div_right (mul_le_mul hres le_rfl bot_le bot_le) _

end
end MindFormal.A699Shared
