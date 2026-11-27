import MindFormal.Run.A699Shared.NativeMeanRates
set_option linter.style.header false

namespace MindFormal.A699Shared
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Asymptotics GroupsWorld GivenCompleteHistory
open scoped NNReal ENNReal Topology

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Finite J]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : ℝ → CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)

/-- SI7's primitive native family conditions. The complete target is
constant up to awareness; the norm of the original adapted activity row
is the positive noise parameter. The experiment retains all its writers,
native events, source correlations and causal world. -/
structure NativeConstantTargetFamily (a : A) (i : Fin (N a)) (ν T α x : ℝ) : Prop where
  rate : ∀ χ, 0 < χ → ((E χ).observed.member a).activity.ν = ν
  norm : ∀ χ, 0 < χ → ∀ᵐ ω ∂μ, ∀ t, ∑' j, (((E χ).observed.member a).amplitude
    ((E χ).observed.path a t ω, (E χ).observed.input t ω a, (E χ).observed.rawMode t ω a)
      (.inr (.inl i)) j) ^ 2 = χ ^ 2
  floor : ∀ χ, 0 < χ → ((E χ).normal.range a).lower (.inr (.inl i)) = some 0
  upper : ∀ χ, 0 < χ → ((E χ).normal.range a).upper (.inr (.inl i)) = none
  initial : ∀ χ, 0 < χ → ∀ᵐ ω ∂μ, activity (E χ).observed a 0 ω i = x
  target : ∀ χ, 0 < χ → ∀ᵐ ω ∂μ, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) <
    levelHit (fun s ω ↦ activity (E χ).observed a s ω i) α ω →
      GivenCompleteHistory.target (E χ).observed a t ω i = T

def nativeFamilyMean (a : A) (i : Fin (N a)) (α χ : ℝ) : ℝ :=
  ∫ ω, ENNReal.toReal (levelHit (fun t ω ↦ activity (E χ).observed a t ω i) α ω) ∂μ

theorem nativeFamilyMean_eq {a : A} {i : Fin (N a)} {ν T α x : ℝ}
    (D : NativeConstantTargetFamily E a i ν T α x) (hx : 0 ≤ x) (hxα : x ≤ α)
    {χ : ℝ} (hχ : 0 < χ) : nativeFamilyMean E a i α χ = ouMeanPotential ν χ T α x := by
  have h := (native_constant_target_mean (E χ) a i hχ (D.norm χ hχ)
    (D.floor χ hχ) (D.upper χ hχ) T α x hx hxα (D.initial χ hχ) (D.target χ hχ)).2
  simpa only [nativeFamilyMean, D.rate χ hχ] using h

/-- SI7 for the actual native mean, including the full versus half
Gaussian prefactor (evaluated in `ouMeanPotential_prefactors`) and exact
logarithmic rate. The constant target is a global pre-hit condition,
not a finite-horizon event extended to an unbounded wait. -/
theorem native_mean_asymptotic {a : A} {i : Fin (N a)} {ν T α x : ℝ}
    (D : NativeConstantTargetFamily E a i ν T α x) (hν : 0 < ν)
    (hT : 0 ≤ T) (hTα : T < α) (hx : 0 ≤ x) (hxα : x < α) :
    (nativeFamilyMean E a i α ~[𝓝[>] 0]
      (fun χ : ℝ ↦ χ * (ouGaussianLimit ν T / (ν * (α - T))) *
        Real.exp (ν * (α - T) ^ 2 / χ ^ 2))) ∧
    Tendsto (fun χ : ℝ ↦ χ ^ 2 * Real.log (nativeFamilyMean E a i α χ))
      (𝓝[>] 0) (𝓝 (ν * (α - T) ^ 2)) := by
  have he : (fun χ ↦ ouMeanPotential ν χ T α x) =ᶠ[𝓝[>] 0] nativeFamilyMean E a i α := by
    filter_upwards [self_mem_nhdsWithin] with χ hχ
    exact (nativeFamilyMean_eq E D hx hxα.le hχ).symm
  refine ⟨(ouMeanPotential_equivalent hν hT hTα hx hxα).congr_left he, ?_⟩
  apply (ouMeanPotential_exponential_rate hν hT hTα hx hxα).congr'
  exact he.mono fun χ hχ ↦ congrArg (fun z : ℝ ↦ χ ^ 2 * Real.log z) hχ

/-- At the target-equals-awareness boundary the native mean has the
printed logarithmic remainder, and its exponential coefficient is zero. -/
theorem native_mean_boundary {a : A} {i : Fin (N a)} {ν α x : ℝ}
    (D : NativeConstantTargetFamily E a i ν α α x) (hν : 0 < ν)
    (hx : 0 ≤ x) (hxα : x < α) :
    (∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ χ : ℝ in 𝓝[>] 0,
      |nativeFamilyMean E a i α χ - (1 / ν) * Real.log (1 / χ)| ≤ C) ∧
    Tendsto (fun χ : ℝ ↦ χ ^ 2 * Real.log (nativeFamilyMean E a i α χ))
      (𝓝[>] 0) (𝓝 0) := by
  have he : (fun χ ↦ ouMeanPotential ν χ α α x) =ᶠ[𝓝[>] 0] nativeFamilyMean E a i α := by
    filter_upwards [self_mem_nhdsWithin] with χ hχ
    exact (nativeFamilyMean_eq E D hx hxα.le hχ).symm
  constructor
  · obtain ⟨C, hC, hc⟩ := ouMeanPotential_logarithmic hν hx hxα
    exact ⟨C, hC, (he.and hc).mono fun χ hχ ↦ by rw [← hχ.1]; exact hχ.2⟩
  · apply (ouMeanPotential_boundary_exponential_rate hν hx hxα).congr'
    exact he.mono fun χ hχ ↦ congrArg (fun z : ℝ ↦ χ ^ 2 * Real.log z) hχ

end
end MindFormal.A699Shared
