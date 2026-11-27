import MindFormal.Run.A699Shared.NormInnovation
set_option linter.style.header false

namespace MindFormal.A699Shared
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology ItoFiltration GroupsWorld
open GivenCompleteHistory
open scoped NNReal ENNReal
variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Finite J]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)

/-- Takes a complete native experiment on its original finite source bank,
one activity coordinate whose actual squared loading norm is the positive
constant chi squared, and its physical zero floor with no upper wall.
Constructs a scalar Brownian innovation and identifies the actual reflected
activity equation on every finite horizon, simultaneously almost surely.
The full adapted loading direction, targets, all writers and both clocks
remain those of E. No Gaussian law, independent replacement noise, frozen
state or bound on unbounded physical coordinates is supplied. Sol consumers
use this adapter for constant-norm passage laws and comparisons, with the
primitive norm identity as their only additional noise condition. -/
theorem exists_native_norm_activity (a : A) (i : Fin (N a)) {χ : ℝ} (hχ : 0 < χ)
    (hn : ∀ᵐ ω ∂μ, ∀ t, (∑' j, ((E.observed.member a).amplitude
      (E.observed.path a t ω, E.observed.input t ω a, E.observed.rawMode t ω a)
        (.inr (.inl i)) j) ^ 2) = χ ^ 2)
    (hlo : (E.normal.range a).lower (.inr (.inl i)) = some 0)
    (hup : (E.normal.range a).upper (.inr (.inl i)) = none) :
    ∃ W : ℝ≥0 → Ω → ℝ, IsBrownianReal W μ ∧
      (∀ t, Measurable (W t)) ∧ ∃ hc : ∀ ω, Continuous fun t ↦ W t ω,
      (∀ ω, W 0 ω = 0) ∧
      ∀ᵐ ω ∂μ, ∀ H : ℝ≥0,
        ScalarDynamics H.coe_nonneg
          (restrictScalar H (fun t ↦ activity E.observed a t ω i)
            (activity_continuous E.observed a ω i))
          (restrictScalar H (fun t ↦ χ * W t ω) ((hc ω).const_mul χ))
          (fun t ↦ (E.observed.member a).activity.ν *
            (target E.observed a t.toNNReal ω i - activity E.observed a t.toNNReal ω i)) := by
  classical
  let : Fintype J := Fintype.ofFinite J
  have hn' : ∀ᵐ ω ∂μ, ∀ t, (∑ j, ((E.observed.member a).amplitude
      (E.observed.path a t ω, E.observed.input t ω a, E.observed.rawMode t ω a)
        (.inr (.inl i)) j) ^ 2) = χ ^ 2 := by simpa only [tsum_fintype] using hn
  have hW := normInnovation_isBrownian E a (.inr (.inl i)) hχ hn'
  refine ⟨zeroBrownian hW, zeroBrownian_law hW, zeroBrownian_measurable hW,
    zeroBrownian_continuous hW, zeroBrownian_zero hW, ?_⟩
  filter_upwards [native_scalar_dynamics E, E.equations.coverage,
    native_norm_innovation E a (.inr (.inl i)) hχ hn', zeroBrownian_original hW]
    with ω hd hc hnω hw H
  obtain ⟨k, hk⟩ := hc H
  obtain ⟨w, he, hx, _⟩ := hd k a H hk i hlo hup
  have hew : w = restrictScalar H (fun t ↦ χ * zeroBrownian hW t ω)
      ((zeroBrownian_continuous hW ω).const_mul χ) := by
    ext t
    rw [he t]
    have ht : t.val.toNNReal ≤ (E.equations.window k).time ω :=
      (Real.toNNReal_le_iff_le_coe.mpr t.property.2).trans hk
    have hh := hnω k t.val.toNNReal ht
    rw [Real.coe_toNNReal _ t.property.1] at hh
    rw [hh]
    exact congrArg (χ * ·) (hw _).symm
  rw [hew] at hx
  apply hx.congr_forcing
  intro t ht
  dsimp only
  rw [ContinuousMap.coe_IccExtend, Set.IccExtend_of_mem _ _ ⟨ht.1.le, ht.2.le⟩]
  rfl

end
end MindFormal.A699Shared
