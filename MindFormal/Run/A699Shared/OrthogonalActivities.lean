import MindFormal.Run.A699Shared.NormDynamics
import MindFormal.Tools.A699Shared.QuorumClock
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A699Shared
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld GivenCompleteHistory
open DeterministicBrownianShift.Joint
open scoped NNReal ENNReal

variable {Ω A J I : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Fintype J] [Finite I]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)

def nativeActivities (a : A) (concept : I → Fin (N a)) : ℝ≥0 → Ω → I → ℝ :=
  fun t ω i ↦ activity E.observed a t ω (concept i)

omit [Fintype J] [Finite I] in
theorem nativeActivities_continuous (a : A) (concept : I → Fin (N a)) (ω : Ω) :
    Continuous (fun t ↦ nativeActivities E a concept t ω) :=
  continuous_pi fun i ↦ activity_continuous E.observed a ω (concept i)

omit [Fintype J] [Finite I] in
theorem nativeActivities_adapted (a : A) (concept : I → Fin (N a)) (i : I) :
    StronglyAdapted ℱ (fun t ω ↦ nativeActivities E a concept t ω i) :=
  activity_adapted E.observed a (concept i)

/-- Primitive conditions on actual native activity rows. Their directions
may depend on the full state and world; only their norms and mutual
cross-products are fixed. All other original rows, including writers,
may be correlated with these activities. Independence is a theorem. -/
structure NativeOrthogonalActivities (a : A) (concept : I → Fin (N a)) where
  χ : I → ℝ
  positive : ∀ i, 0 < χ i
  norm : ∀ i, ∀ᵐ ω ∂μ, ∀ t, ∑ j, ((E.observed.member a).amplitude
    (E.observed.path a t ω, E.observed.input t ω a, E.observed.rawMode t ω a)
      (.inr (.inl (concept i))) j) ^ 2 = χ i ^ 2
  cross : ∀ i k, i ≠ k → ∀ᵐ ω ∂μ, ∀ t, ∑ j, (E.observed.member a).amplitude
    (E.observed.path a t ω, E.observed.input t ω a, E.observed.rawMode t ω a)
      (.inr (.inl (concept i))) j * (E.observed.member a).amplitude
    (E.observed.path a t ω, E.observed.input t ω a, E.observed.rawMode t ω a)
      (.inr (.inl (concept k))) j = 0
  floor : ∀ i, (E.normal.range a).lower (.inr (.inl (concept i))) = some 0
  upper : ∀ i, (E.normal.range a).upper (.inr (.inl (concept i))) = none

namespace NativeOrthogonalActivities
variable {E} {a : A} {concept : I → Fin (N a)} (D : NativeOrthogonalActivities E a concept)

omit [Finite I] in
theorem filtration : BrownianFiltration μ ℱ
    (fun i ↦ normInnovation E a (.inr (.inl (concept i))) (D.χ i)) :=
  normInnovation_filtration E a (fun i ↦ .inr (.inl (concept i))) D.χ
    D.positive D.norm D.cross

def W : I → ℝ≥0 → Ω → ℝ := continuousSource D.filtration

omit [Finite I] in
theorem continuous (i : I) (ω : Ω) : Continuous (fun t ↦ D.W i t ω) :=
  continuousSource_continuous D.filtration i ω

theorem original : ∀ᵐ ω ∂μ, ∀ i t,
    D.W i t ω = normInnovation E a (.inr (.inl (concept i))) (D.χ i) t ω :=
  common_source_version D.filtration

theorem dynamics : ∀ᵐ ω ∂μ, ∀ i, ∀ H : ℝ≥0, ScalarDynamics H.coe_nonneg
    (restrictScalar H (fun t ↦ nativeActivities E a concept t ω i)
      ((continuous_apply i).comp (nativeActivities_continuous E a concept ω)))
    (restrictScalar H (fun t ↦ D.χ i * D.W i t ω) ((D.continuous i ω).const_mul (D.χ i)))
    (fun s ↦ (E.observed.member a).activity.ν *
      (target E.observed a s.toNNReal ω (concept i) -
        nativeActivities E a concept s.toNNReal ω i)) :=
  ae_all_iff.mpr fun i ↦ native_norm_activity_version E a (concept i) (D.positive i)
    (D.norm i) (D.floor i) (D.upper i) (D.W i) (D.continuous i)
    (D.original.mono fun _ h ↦ h i)

theorem driver (H : ℝ≥0) : ∀ᵐ ω ∂μ, ∀ i,
    nativeDriver E a (.inr (.inl (concept i))) H ω =
      loadedCompactPath (D.χ i) H (sourcePaths D.filtration H ω i) :=
  native_norm_driver E a (fun i ↦ .inr (.inl (concept i))) D.χ
    D.positive D.norm D.filtration H

end NativeOrthogonalActivities
end
end MindFormal.A699Shared
