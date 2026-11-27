import MindFormal.Run.A699Shared.NormQuorum
import MindFormal.Tools.A699Shared.QuorumCertificates
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A699Shared
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld GivenCompleteHistory
open scoped NNReal ENNReal

variable {Ω A J I : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Fintype J] [Finite I]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)

theorem native_norm_quorum_certificate (a : A) (concept : I ↪ Fin (N a))
    (D : NativeOrthogonalActivities E a concept) (H : ℝ≥0)
    (start b : I → ℝ) (m : ℕ)
    (hstart : ∀ᵐ ω ∂μ, ∀ i, activity E.observed a 0 ω (concept i) = start i)
    (lo hi : I → ℝ → ℝ) (hlo : ∀ i, IntervalIntegrable (lo i) volume 0 H)
    (hhi : ∀ i, IntervalIntegrable (hi i) volume 0 H)
    (good : Set Ω) (hb : NativeQuorumEnclosure E a concept H lo hi good)
    (ε : ℝ) (hε : μ.real goodᶜ ≤ ε) :
    ∀ t ∈ Icc (0 : ℝ) H,
      quorumLowerCertificate D.filtration H (nativeRate E a) lo hlo start D.χ b m ε t ≤
        μ.real {ω | quorumHit (nativeActivities E a concept) b m ω ≤ ENNReal.ofReal t} ∧
      μ.real {ω | quorumHit (nativeActivities E a concept) b m ω ≤ ENNReal.ofReal t} ≤
        quorumUpperCertificate D.filtration H (nativeRate E a) hi hhi start D.χ b m ε t := by
  intro t ht
  let K := min t.toNNReal H
  have hK : K = t.toNNReal := min_eq_left (Real.toNNReal_le_iff_le_coe.mpr ht.2)
  have he : (K : ℝ≥0∞) = ENNReal.ofReal t := by rw [hK]; rfl
  have hp := native_norm_quorum_comparison E a concept D K start b m hstart lo hi
    (fun i ↦ prefixTarget_integrable H (lo i) (hlo i) t.toNNReal)
    (fun i ↦ prefixTarget_integrable H (hi i) (hhi i) t.toNNReal) good
    (fun ω hω i s ↦ hb ω hω i
      ⟨s, s.property.1, s.property.2.trans (show (K : ℝ) ≤ H from min_le_right _ _)⟩) ε hε
  rw [← he]
  exact hp

/-- SF14's truncated-mean and inverse-probability-level bounds, directly
for the native first quorum and the SF9/SF10 comparison certificates.
The enclosures are required only through H; no mean tail is inferred
from this finite certificate. -/
theorem native_norm_quorum_time_bounds (a : A) (concept : I ↪ Fin (N a))
    (D : NativeOrthogonalActivities E a concept) (H : ℝ≥0)
    (start b : I → ℝ) (m : ℕ)
    (hstart : ∀ᵐ ω ∂μ, ∀ i, activity E.observed a 0 ω (concept i) = start i)
    (lo hi : I → ℝ → ℝ) (hlo : ∀ i, IntervalIntegrable (lo i) volume 0 H)
    (hhi : ∀ i, IntervalIntegrable (hi i) volume 0 H)
    (good : Set Ω) (hb : NativeQuorumEnclosure E a concept H lo hi good)
    (ε : ℝ) (hε : μ.real goodᶜ ≤ ε) (p : ℝ) :
    let τ := quorumHit (nativeActivities E a concept) b m
    let Plo := quorumLowerCertificate D.filtration H (nativeRate E a) lo hlo start D.χ b m ε
    let Phi := quorumUpperCertificate D.filtration H (nativeRate E a) hi hhi start D.χ b m ε
    ((∫⁻ t in Ioo (0 : ℝ) H, ENNReal.ofReal (1 - Phi t)) ≤ (∫⁻ ω, min (τ ω) H ∂μ) ∧
      (∫⁻ ω, min (τ ω) H ∂μ) ≤ ∫⁻ t in Ioo (0 : ℝ) H, ENNReal.ofReal (1 - Plo t)) ∧
    (probabilityDeadline H (fun t ↦ Phi t) p ≤
      probabilityDeadline H (fun t ↦ μ.real {ω | τ ω ≤ t}) p ∧
      probabilityDeadline H (fun t ↦ μ.real {ω | τ ω ≤ t}) p ≤
        probabilityDeadline H (fun t ↦ Plo t) p) := by
  intro τ Plo Phi
  have hc := native_norm_quorum_certificate E a concept D H start b m hstart
    lo hi hlo hhi good hb ε hε
  have hm : Measurable τ := (isStoppingTime_quorumHit (nativeActivities E a concept)
    (nativeActivities_adapted E a concept)
    (nativeActivities_continuous E a concept) b m).measurable'
  refine ⟨truncated_mean_bounds τ hm H Plo Phi (fun t ht ↦ hc t ⟨ht.1.le, ht.2.le⟩), ?_⟩
  apply probabilityDeadline_bracket μ τ H (fun t ↦ Plo t) (fun t ↦ Phi t) _ p
  intro t ht
  simpa only [ENNReal.ofReal_coe_nnreal] using hc t ⟨t.coe_nonneg, ht⟩

end
end MindFormal.A699Shared
