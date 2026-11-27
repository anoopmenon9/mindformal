import MindFormal.Run.CompanionNativeSupport.JointGaps
import MindTag
set_option linter.style.header false

namespace MindFormal.CompanionNativeSupport
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld GivenCompleteHistory
open scoped NNReal Matrix

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Fintype J]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}

/-- 05.7.1. On every complete native zero-floor finite-source causal-world
run, positive-definite constant additive activity covariance forces joint
strictly below-awareness open intervals arbitrarily late, almost surely.
Both native clocks and every II/III/D4 writer remain those of the run. -/
@[clause "05.7" 1]
theorem result_05_7_1
    (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB) (a : A)
    (floor : ∀ i, (E.normal.range a).lower (.inr (.inl i)) = some 0)
    (uncapped : ∀ i, (E.normal.range a).upper (.inr (.inl i)) = none)
    (L : Matrix (Fin (N a)) J ℝ) (hL : (L * L.transpose).PosDef)
    (hloading : ∀ i t ω j, (E.observed.member a).amplitude
      (E.observed.path a t ω, E.observed.input t ω a, E.observed.rawMode t ω a)
        (.inr (.inl i)) j = L i j) (hα : 0 < (E.observed.member a).reads.awarenessBar) :
    ∀ᵐ ω ∂μ, ∀ R : ℝ, ∃ u v : ℝ, R < u ∧ u < v ∧ 0 ≤ u ∧
      ∀ t ∈ Ioo u v, ∀ i, mindActivity (E.observed.path a t.toNNReal ω) i <
        (E.observed.member a).reads.awarenessBar :=
  native_joint_gaps E a floor uncapped L hL hloading _ hα

/-- 05.7.2. Every path-dependent rotation of attention fails to maintain
awareness after any finite time. Its avoidance event has outer measure zero
on the same complete native run, even without measurability of the selector. -/
@[clause "05.7" 2]
theorem result_05_7_2
    (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB) (a : A)
    (floor : ∀ i, (E.normal.range a).lower (.inr (.inl i)) = some 0)
    (uncapped : ∀ i, (E.normal.range a).upper (.inr (.inl i)) = none)
    (L : Matrix (Fin (N a)) J ℝ) (hL : (L * L.transpose).PosDef)
    (hloading : ∀ i t ω j, (E.observed.member a).amplitude
      (E.observed.path a t ω, E.observed.input t ω a, E.observed.rawMode t ω a)
        (.inr (.inl i)) j = L i j) (hα : 0 < (E.observed.member a).reads.awarenessBar)
    (select : Ω → ℝ≥0 → Fin (N a)) :
    μ {ω | ∃ s : ℝ≥0, ∀ t : ℝ≥0, s ≤ t →
      (E.observed.member a).reads.awarenessBar ≤
        mindActivity (E.observed.path a t ω) (select ω t)} = 0 :=
  native_rotation_cannot_avoid E a floor uncapped L hL hloading _ hα select

end
end MindFormal.CompanionNativeSupport
