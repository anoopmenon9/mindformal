import MindFormal.Run.A699Shared.OrthogonalActivities
import MindFormal.Run.A699Shared.NativeRace
import MindFormal.Tools.A699Shared.QuorumMean
import MindFormal.Tools.A699Shared.TimeCertificates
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

/-- The SF14 conditional-block geometric tail for the complete native
learner. All states and clocks are retained, and every native writer and
causal input continues. The actual rows establish Brownian innovations
on the full original filtration; no trial-independence premise is used. -/
theorem native_quorum_geometric_tail (a : A) (concept : I ↪ Fin (N a))
    (D : NativeOrthogonalActivities E a concept) {Δ : ℝ≥0} (hΔ : 0 < Δ)
    (b : I → ℝ) (hb : ∀ i, 0 < b i) (m : ℕ) (s : ℝ≥0) (k : ℕ) :
    μ.real {ω | ((s + k * Δ : ℝ≥0) : WithTop ℝ≥0) <
      quorumHit (nativeActivities E a concept) b m ω} ≤
    μ.real {ω | (s : WithTop ℝ≥0) < quorumHit (nativeActivities E a concept) b m ω} *
      (1 - poissonBinomial (fun i ↦ zeroEndpointProbability
        (nativeRate E a) (D.χ i) (b i) Δ) m) ^ k := by
  apply quorum_geometric_tail D.filtration hΔ
    (show 0 < nativeRate E a from (E.observed.member a).activity.ν_pos)
    D.χ b D.positive hb m D.W D.continuous D.original
    (nativeActivities E a concept) (fun t ω i ↦ target E.observed a t ω (concept i))
    (nativeActivities_continuous E a concept) (nativeActivities_adapted E a concept)
    D.dynamics
  exact Filter.Eventually.of_forall fun _ _ _ ↦ le_max_right _ _

/-- The actual first simultaneous native quorum has finite mean and
occurs almost surely. The residual bound holds after any chosen horizon
and with unequal positive constant norms. It concerns raw quorum only;
it does not replace a separate holding or recruitment certificate. -/
theorem native_quorum_mean (a : A) (concept : I ↪ Fin (N a))
    (D : NativeOrthogonalActivities E a concept) {Δ : ℝ≥0} (hΔ : 0 < Δ)
    (b : I → ℝ) (hb : ∀ i, 0 < b i) {m : ℕ} (hm : m ≤ Fintype.card I) (H : ℝ≥0) :
    let τ := quorumHit (nativeActivities E a concept) b m
    let π := poissonBinomial
      (fun i ↦ zeroEndpointProbability (nativeRate E a) (D.χ i) (b i) Δ) m
    (∫⁻ ω, τ ω ∂μ) ≤ (∫⁻ ω, min (τ ω) H ∂μ) +
      μ {ω | (H : WithTop ℝ≥0) < τ ω} * Δ / ENNReal.ofReal π ∧
    (∫⁻ ω, τ ω ∂μ) < ∞ ∧ ∀ᵐ ω ∂μ, τ ω < ∞ := by
  apply quorum_mean D.filtration hΔ
    (show 0 < nativeRate E a from (E.observed.member a).activity.ν_pos)
    D.χ b D.positive hb hm D.W D.continuous D.original
    (nativeActivities E a concept) (fun t ω i ↦ target E.observed a t ω (concept i))
    (nativeActivities_continuous E a concept) (nativeActivities_adapted E a concept)
    D.dynamics
  exact Filter.Eventually.of_forall fun _ _ _ ↦ le_max_right _ _

end
end MindFormal.A699Shared
