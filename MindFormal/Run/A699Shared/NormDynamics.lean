import MindFormal.Run.A699Shared.NormVector
import MindFormal.Run.A699Shared.AdaptedNative
import MindFormal.Tools.A699Shared.ScalarChange
import MindFormal.Tools.ScalarRestart
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A699Shared
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld GivenCompleteHistory
open DeterministicBrownianShift.Joint
open scoped NNReal ENNReal

variable {Ω A J I : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Fintype J]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)

/-- The original native activity equation, simultaneously on every finite
horizon, with any continuous version of its normalized original row.
Changing the version does not change the experiment or its filtration. -/
theorem native_norm_activity_version (a : A) (i : Fin (N a)) {χ : ℝ} (hχ : 0 < χ)
    (hn : ∀ᵐ ω ∂μ, ∀ t, ∑ j, ((E.observed.member a).amplitude
      (E.observed.path a t ω, E.observed.input t ω a, E.observed.rawMode t ω a)
        (.inr (.inl i)) j) ^ 2 = χ ^ 2)
    (hlo : (E.normal.range a).lower (.inr (.inl i)) = some 0)
    (hup : (E.normal.range a).upper (.inr (.inl i)) = none)
    (W : ℝ≥0 → Ω → ℝ) (hcW : ∀ ω, Continuous fun t ↦ W t ω)
    (hW : ∀ᵐ ω ∂μ, ∀ t, W t ω = normInnovation E a (.inr (.inl i)) χ t ω) :
    ∀ᵐ ω ∂μ, ∀ H : ℝ≥0, ScalarDynamics H.coe_nonneg
      (restrictScalar H (fun t ↦ activity E.observed a t ω i)
        (activity_continuous E.observed a ω i))
      (restrictScalar H (fun t ↦ χ * W t ω) ((hcW ω).const_mul χ))
      (fun t ↦ (E.observed.member a).activity.ν *
        (target E.observed a t.toNNReal ω i - activity E.observed a t.toNNReal ω i)) := by
  filter_upwards [native_scalar_dynamics E, E.equations.coverage,
    native_norm_innovation E a (.inr (.inl i)) hχ hn, hW] with ω hd hc hnω hw H
  obtain ⟨k, hk⟩ := hc H
  obtain ⟨w, he, hx, _⟩ := hd k a H hk i hlo hup
  have hew : w = restrictScalar H (fun t ↦ χ * W t ω) ((hcW ω).const_mul χ) := by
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

/-- A finite-horizon native driver equals the loaded continuous source
path of the normalized original innovation. The source bank may have
adapted rotating loading directions. -/
theorem native_norm_driver [Countable I] (a : A)
    (c : I → CoordinateIndex (Fin (N a)) (n a) (V a) (Λ a)) (χ : I → ℝ)
    (hχ : ∀ i, 0 < χ i)
    (hn : ∀ i, ∀ᵐ ω ∂μ, ∀ t, ∑ j, ((E.observed.member a).amplitude
      (E.observed.path a t ω, E.observed.input t ω a, E.observed.rawMode t ω a) (c i) j) ^ 2 =
        χ i ^ 2)
    (hW : BrownianFiltration μ ℱ (fun i ↦ normInnovation E a (c i) (χ i))) (H : ℝ≥0) :
    ∀ᵐ ω ∂μ, ∀ i, nativeDriver E a (c i) H ω =
      loadedCompactPath (χ i) H (sourcePaths hW H ω i) := by
  filter_upwards [ae_all_iff.mpr fun i ↦ nativeDriver_original E a (c i) H,
    ae_all_iff.mpr fun i ↦ native_norm_innovation E a (c i) (hχ i) (hn i),
    common_source_version hW,
    ae_all_iff.mpr fun i ↦ (hW.brownian i).eval_zero_ae_eq_zero]
    with ω hd hnω hw hz i
  obtain ⟨k, hk, he⟩ := hd i
  ext t
  rw [he t]
  have ht : t.val.toNNReal ≤ (E.equations.window k).time ω :=
    (Real.toNNReal_le_iff_le_coe.mpr t.property.2).trans hk
  have hh := hnω i k t.val.toNNReal ht
  rw [Real.coe_toNNReal _ t.property.1] at hh
  rw [hh]
  change _ = χ i * (continuousSource hW i ⟨t, t.property.1⟩ ω - continuousSource hW i 0 ω)
  rw [hw, hw, hz i, sub_zero]
  congr 2
  exact Subtype.ext (Real.coe_toNNReal _ t.property.1)

end
end MindFormal.A699Shared
