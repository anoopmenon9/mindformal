import MindFormal.Run.A678NativeEncounter.Writers
import MindFormal.Run.A705SupportChoices.Support
import MindFormal.Tools.KernelResponse
import MindTag

set_option linter.style.header false
set_option linter.style.longLine false

/-! 19.16 §2 (supporting, ORDER L708): continuing writing, balance and direction
in a group, under OM1's existing occupation and response holds. -/

namespace MindFormal.A705SupportChoices
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld A674GeneralNoise A678NativeEncounter A617Market
open CountableScopeRepair.CompleteProjection
open scoped NNReal ENNReal

universe u

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}

/-- 19.16.5, §2; ORDER L708. On any supplied admitted complete group encounter with
activity's zero floor only: II writes every receiver relation by
`M{(1-β)C_dℰ_b + βx_b(C_d-W_bd)}` (accurately predicted returns still bind); under
OM1's printed occupation holds (stationary endpoint law, true mean-zero
innovation, finite occupation moments) the settled relation balance
`βE[Mx_bW_bd] = βE[Mx_bC_d] + (1-β)E[MC_dℰ_b]` and, for every kind and horizon,
`E[C_bη k(δ(τ))] = 0` hold; the new-minus-old value drift is exactly
`(C_new - C_old)η k(δ(τ))` with the one mind-wide surprise; a support change at a
fixed state has sign `(1-ϑ)Δψ(I_b) - ϑΔℋ_b`; and OM1.3 gives the exact signed
free-law response to a coalition/input change of the kernel, retaining the
direct mark change, the free-sampling correction and every changed future
transition, under its minorization, invariance and free-mass holds. -/
@[clause "19.16" 5]
theorem result_19_16_5_L708
    (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB) (floor : FloorOnly E)
    (τ : Ω → ℝ≥0) :
    (∀ a (i j : Fin (N a)) t ω, writer E a t ω (.inl (i, j)) =
      (1 - (E.observed.member a).drift.β) * weightedError E a i j t ω +
      (E.observed.member a).drift.β * (weightedPresence E a i j t ω - weightedRelation E a i j t ω)) ∧
    (∀ a (i j : Fin (N a)), StationaryCoordinate E τ a (.inl (i, j)) →
      (∫ ω, coordinateInnovation E a (.inl (i, j)) (τ ω) ω ∂μ) = 0 →
      OccupationIntegrable (μ := μ) τ (weightedRelation E a i j) →
      OccupationIntegrable (μ := μ) τ (weightedPresence E a i j) →
      OccupationIntegrable (μ := μ) τ (weightedError E a i j) →
      occupation (μ := μ) τ (weightedRelation E a i j) =
        occupation (μ := μ) τ (weightedPresence E a i j) +
        (1 - (E.observed.member a).drift.β) / (E.observed.member a).drift.β *
          occupation (μ := μ) τ (weightedError E a i j)) ∧
    (∀ a (i : Fin (N a)) (k : Fin (n a)) (v : V a),
      StationaryCoordinate E τ a (.inr (.inr (.inl (i, k, v)))) →
      (∫ ω, coordinateInnovation E a (.inr (.inr (.inl (i, k, v)))) (τ ω) ω ∂μ) = 0 →
      occupation (μ := μ) τ (fun t ω ↦
        (E.observed.member a).drift.presence (mindTrace (E.observed.path a t ω) i) *
        (E.observed.member a).drift.η k * (E.observed.member a).drift.response
          (assembledResidual (E.observed.member a).drift (E.observed.input t ω a)
            (E.observed.path a t ω) v) k) = 0) ∧
    (∀ a (new old : Fin (N a)) (k : Fin (n a)) (v : V a) t ω,
      writer E a t ω (.inr (.inr (.inl (new, k, v)))) - writer E a t ω (.inr (.inr (.inl (old, k, v)))) =
        ((E.observed.member a).drift.presence (mindTrace (E.observed.path a t ω) new) -
          (E.observed.member a).drift.presence (mindTrace (E.observed.path a t ω) old)) *
        (E.observed.member a).drift.η k * (E.observed.member a).drift.response
          (assembledResidual (E.observed.member a).drift (E.observed.input t ω a)
            (E.observed.path a t ω) v) k) ∧
    (∀ θ z z' H H' : ℝ, surplus θ z' H' - surplus θ z H = (1 - θ) * (z' - z) - θ * (H' - H)) ∧
    (∀ {X : Type u} [MeasurableSpace X] (κ κ' : Kernel X X) [IsMarkovKernel κ] [IsMarkovKernel κ']
      (ν : Measure X) [IsProbabilityMeasure ν] (ε : ℝ≥0∞), ε ≤ 1 → ε ≠ 0 → ∀ m : ℕ, 0 < m →
      (∀ x, ε • ν ≤ MinorizedInvariant.power κ m x) →
      ∀ (π π' : Measure X) [IsProbabilityMeasure π] [IsProbabilityMeasure π'],
      π.bind κ = π → π'.bind κ' = π' → ∀ {G G' w w' : X → ℝ},
      Measurable G → Measurable G' → Measurable w → Measurable w' → ∀ {CG CG' Cw Cw' : ℝ},
      (∀ x, ‖G x‖ ≤ CG) → (∀ x, ‖G' x‖ ≤ CG') → (∀ x, ‖w x‖ ≤ Cw) → (∀ x, ‖w' x‖ ≤ Cw') →
      0 < ∫ x, w x ∂π → 0 < ∫ x, w' x ∂π' →
      KernelPoisson.freeRatio π' G' w' - KernelPoisson.freeRatio π G w =
        (∫ x, G' x - G x - KernelPoisson.freeRatio π G w * (w' x - w x) +
          ((∫ y, KernelPoisson.solution κ (fun x ↦ G x - KernelPoisson.freeRatio π G w * w x) y ∂κ' x) -
            ∫ y, KernelPoisson.solution κ (fun x ↦ G x - KernelPoisson.freeRatio π G w * w x) y ∂κ x)
          ∂π') / ∫ x, w' x ∂π') := by
  refine ⟨fun a i j t ω ↦ relation_writer E a i j t ω,
    fun a i j h hm hW hC hR ↦ settled_relation E floor τ a i j h hm hW hC hR,
    fun a i k v h hm ↦ settled_value E floor τ a i k v h hm, fun a new old k v t ω ↦ ?_,
    fun θ z z' H H' ↦ by unfold surplus; ring, ?_⟩
  · simp only [writer, assembledDrift, Sum.elim_inr, Sum.elim_inl]
    ring
  · intro X _ κ κ' _ _ ν _ ε hε hε0 m hm minor π π' _ _ hi hi' G G' w w' hG hG' hw hw' CG CG' Cw Cw'
      bG bG' bw bw' hp hp'
    exact KernelPoisson.freeRatio_difference κ κ' ν ε hε hε0 m hm minor π π' hi hi' hG hG' hw hw'
      bG bG' bw bw' hp hp'

end
end MindFormal.A705SupportChoices
