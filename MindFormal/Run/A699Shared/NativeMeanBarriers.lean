import MindFormal.Run.A699Shared.NormActivity
import MindFormal.Tools.A699Shared.OUMeanBarriers
set_option linter.style.header false

namespace MindFormal.A699Shared
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter GroupsWorld GivenCompleteHistory
open scoped NNReal ENNReal

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Finite J]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)

/-- The explicit SI6 mean bounds for the actual complete native learner.
The finite original loading row has the printed constant norm, while its
direction may read the whole state. Targets and all II/III/D4 writers,
native IV/V events and causal world returns continue. The envelope is an
all-future pre-awareness hypothesis, never a finite-box success event.
The normalized original innovation and both reflected barriers are
constructed internally; their passage means are evaluated by stopped Itô. -/
theorem native_mean_barriers (a : A) (i : Fin (N a)) {χ : ℝ} (hχ : 0 < χ)
    (hn : ∀ᵐ ω ∂μ, ∀ t, (∑' j, ((E.observed.member a).amplitude
      (E.observed.path a t ω, E.observed.input t ω a, E.observed.rawMode t ω a)
        (.inr (.inl i)) j) ^ 2) = χ ^ 2)
    (hlo : (E.normal.range a).lower (.inr (.inl i)) = some 0)
    (hup : (E.normal.range a).upper (.inr (.inl i)) = none)
    (lo hi α x₀ : ℝ) (hx₀ : 0 ≤ x₀) (hxα : x₀ ≤ α)
    (h0 : ∀ᵐ ω ∂μ, activity E.observed a 0 ω i = x₀)
    (hT : ∀ᵐ ω ∂μ, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) <
      levelHit (fun s ω ↦ activity E.observed a s ω i) α ω →
      lo ≤ target E.observed a t ω i ∧ target E.observed a t ω i ≤ hi) :
    let τ : Ω → ℝ≥0∞ := levelHit (fun t ω ↦ activity E.observed a t ω i) α
    let ν := (E.observed.member a).activity.ν
    ENNReal.ofReal (ouMeanPotential ν χ hi α x₀) ≤ (∫⁻ ω, τ ω ∂μ) ∧
      (∫⁻ ω, τ ω ∂μ) ≤ ENNReal.ofReal (ouMeanPotential ν χ lo α x₀) ∧
      (∀ᵐ ω ∂μ, τ ω < ∞) ∧ Integrable (fun ω ↦ (τ ω).toReal) μ ∧
      ouMeanPotential ν χ hi α x₀ ≤ (∫ ω, (τ ω).toReal ∂μ) ∧
      (∫ ω, (τ ω).toReal ∂μ) ≤ ouMeanPotential ν χ lo α x₀ := by
  obtain ⟨W, hW, hm, hc, _, he⟩ := exists_native_norm_activity E a i hχ hn hlo hup
  exact ou_mean_barriers W hW hm hc
    ⟨(E.observed.member a).activity.ν, (E.observed.member a).activity.ν_pos.le⟩
    χ lo hi α x₀ hχ.ne' hx₀ hxα
    (fun t ω ↦ activity E.observed a t ω i) (fun t ω ↦ target E.observed a t ω i)
    (fun ω ↦ activity_continuous E.observed a ω i)
    (fun t ↦ ((activity_adapted E.observed a i t).mono (ℱ.le t)).measurable) h0 he hT

/-- A complete native target that is constant up to awareness has the
SI5 mean exactly, despite continuing relation/value learning and an
arbitrary adapted direction of its constant-norm activity innovation. -/
theorem native_constant_target_mean (a : A) (i : Fin (N a)) {χ : ℝ} (hχ : 0 < χ)
    (hn : ∀ᵐ ω ∂μ, ∀ t, (∑' j, ((E.observed.member a).amplitude
      (E.observed.path a t ω, E.observed.input t ω a, E.observed.rawMode t ω a)
        (.inr (.inl i)) j) ^ 2) = χ ^ 2)
    (hlo : (E.normal.range a).lower (.inr (.inl i)) = some 0)
    (hup : (E.normal.range a).upper (.inr (.inl i)) = none)
    (T α x₀ : ℝ) (hx₀ : 0 ≤ x₀) (hxα : x₀ ≤ α)
    (h0 : ∀ᵐ ω ∂μ, activity E.observed a 0 ω i = x₀)
    (hT : ∀ᵐ ω ∂μ, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) <
      levelHit (fun s ω ↦ activity E.observed a s ω i) α ω →
      target E.observed a t ω i = T) :
    let τ : Ω → ℝ≥0∞ := levelHit (fun t ω ↦ activity E.observed a t ω i) α
    (∫⁻ ω, τ ω ∂μ) = ENNReal.ofReal
      (ouMeanPotential (E.observed.member a).activity.ν χ T α x₀) ∧
      (∫ ω, (τ ω).toReal ∂μ) =
        ouMeanPotential (E.observed.member a).activity.ν χ T α x₀ := by
  have h := native_mean_barriers E a i hχ hn hlo hup T T α x₀ hx₀ hxα h0
    (hT.mono fun _ h t ht ↦ ⟨(h t ht).ge, (h t ht).le⟩)
  exact ⟨le_antisymm h.2.1 h.1, le_antisymm h.2.2.2.2.2 h.2.2.2.2.1⟩

end
end MindFormal.A699Shared
