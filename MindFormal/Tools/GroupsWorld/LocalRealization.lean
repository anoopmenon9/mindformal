import MindFormal.Tools.GroupsWorld.GrowthLocalization
import MindFormal.Tools.GroupsWorld.ProjectedCutoff
import MindFormal.Tools.GroupsWorld.StablePasting
set_option linter.style.header false
set_option maxSynthPendingDepth 5

/-! A constructed local equation on the original ground, recorded by its
proved cutoff solutions. This is an output of the constructor, never a
field of primitive mind or world data. No global L² moment is imposed on
the unlocalized nonlinear equation. -/

namespace MindFormal.GroupsWorld
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology
open ItoFiltration

variable {Ω I J : Type*} [mΩ : MeasurableSpace Ω] [Fintype I] [Countable J]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ}

namespace HSLocalCoeff

structure Realization (c : HSLocalCoeff ℱ I J) (hB : BrownianFiltration μ ℱ B)
    (T : ℝ≥0) (reflect : PathReflection I) (x₀ : Ω → I → ℝ) where
  cutoffs : ℕ → ℝ≥0 → Ω → I → ℝ
  solves : ∀ n : ℕ, (c.truncate n).IsSolution (T := T) hB reflect x₀ (cutoffs n)
  agrees : ∀ n m : ℕ, n ≤ m → ∀ᵐ ω ∂μ, ∀ t : ℝ≥0,
    (t : WithTop ℝ≥0) ≤ exitTime (cutoffs n) n ω → cutoffs n t ω = cutoffs m t ω
  coverage : ∀ᵐ ω ∂μ, ∃ n : ℕ, (T : WithTop ℝ≥0) < exitTime (cutoffs n) n ω
  path : ℝ≥0 → Ω → I → ℝ
  adapted : StronglyAdapted ℱ path
  continuous : ∀ ω, Continuous fun t ↦ path t ω
  identifies : ∀ᵐ ω ∂μ, ∀ n (t : ℝ≥0), (t : WithTop ℝ≥0) ≤ exitTime (cutoffs n) n ω →
    path t ω = cutoffs n t ω
  stable : ∀ᵐ ω ∂μ, ∀ᶠ n : ℕ in atTop, ∀ t, path t ω = cutoffs n t ω

variable (c : HSLocalCoeff ℱ I J) (hB : BrownianFiltration μ ℱ B)
  (reflect : PathReflection I) {T : ℝ≥0} {x₀ : Ω → I → ℝ}

theorem realization_of_cutoff_coverage
    (hnull : ∀ s : Set Ω, μ s = 0 → MeasurableSet[ℱ 0] s)
    (Z : ℕ → ℝ≥0 → Ω → I → ℝ)
    (hZ : ∀ n : ℕ, (c.truncate n).IsSolution (T := T) hB reflect x₀ (Z n))
    (hcons : ∀ n m : ℕ, n ≤ m → ∀ᵐ ω ∂μ, ∀ t : ℝ≥0,
      (t : WithTop ℝ≥0) ≤ exitTime (Z n) n ω → Z n t ω = Z m t ω)
    (hcover : ∀ᵐ ω ∂μ, ∃ n : ℕ, (T : WithTop ℝ≥0) < exitTime (Z n) n ω) :
    Nonempty (c.Realization hB T reflect x₀) := by
  have hf : ∀ n : ℕ, ∀ᵐ ω ∂μ, ∀ t, Z n t ω = Z n (min t T) ω := by
    intro n
    obtain ⟨_, _, hm, heq⟩ := hZ n
    filter_upwards [heq] with ω hω t
    rw [hω t, hω (min t T)]
    exact (reflectPath_min reflect T _ t).symm
  obtain ⟨X, hXa, hXc, hread, hstable⟩ := exists_frozen_state_pasting hnull Z T
    (fun n ↦ (hZ n).2.1) (fun n ↦ (hZ n).1) hf hcover hcons
  exact ⟨⟨Z, hZ, hcons, hcover, X, hXa, hXc, hread, hstable⟩⟩

theorem exists_realization_of_growth
    (hnull : ∀ s : Set Ω, μ s = 0 → MeasurableSet[ℱ 0] s)
    (hx₀ : StronglyMeasurable[ℱ 0] x₀) (hx₀2 : MemLp x₀ 2 μ) {K₀ : ℝ≥0}
    (hb : ∀ z x, ‖c.drift z x‖ ≤ K₀ * (1 + ‖x‖))
    (ha : ∀ z x, ‖c.amp z x‖ ≤ K₀ * (1 + ‖x‖)) :
    Nonempty (c.Realization hB T reflect x₀) := by
  obtain ⟨Z, hZ, _, hcons, _⟩ := c.exists_cutoff_system hB reflect hnull hx₀ hx₀2
  exact c.realization_of_cutoff_coverage hB reflect hnull Z hZ hcons
    (c.cutoff_coverage_growth hB reflect hb ha hx₀ hx₀2 hZ)

variable {c hB reflect}

theorem Realization.moment_bound_growth (r : c.Realization hB T reflect x₀)
    (hx₀ : StronglyMeasurable[ℱ 0] x₀) (hx₀2 : MemLp x₀ 2 μ) {K₀ : ℝ≥0}
    (hb : ∀ z x, ‖c.drift z x‖ ≤ K₀ * (1 + ‖x‖))
    (ha : ∀ z x, ‖c.amp z x‖ ≤ K₀ * (1 + ‖x‖)) :
    ∫⁻ ω, (⨆ t ≤ T, ‖r.path t ω‖ₑ) ^ 2 ∂μ ≤ growthMoment μ T K₀ x₀ reflect :=
  moment_bound_of_stable_pasting (fun n ↦ (r.solves n).2.1) (fun n ↦ (r.solves n).1)
    r.stable (fun n ↦ c.cutoff_moment_growth hB reflect hb ha hx₀ hx₀2 (r.solves n))

theorem Realization.projected_moment_bound {K : Type*} [Fintype K] (e : K → I)
    {mask : I → Bool} (r : c.Realization hB T (.floor mask) x₀)
    (hx₀ : StronglyMeasurable[ℱ 0] x₀) (hx₀2 : MemLp x₀ 2 μ) {K₀ : ℝ≥0}
    (hb : ∀ z x, ‖stateSelect e (c.drift z x)‖ ≤ K₀ * (1 + ‖stateSelect e x‖))
    (ha : ∀ z x, ‖loadingSelect e (c.amp z x)‖ ≤ K₀ * (1 + ‖stateSelect e x‖)) :
    ∫⁻ ω, (⨆ t ≤ T, ‖stateSelect e (r.path t ω)‖ₑ) ^ 2 ∂μ ≤
      floorMomentBound μ T K₀ (fun ω ↦ stateSelect e (x₀ ω)) :=
  projected_moment_bound_of_stable_pasting e (fun n ↦ (r.solves n).2.1)
    (fun n ↦ (r.solves n).1) r.stable
      (fun n ↦ c.truncated_projected_moment hB e hx₀ hx₀2 hb ha (r.solves n))

end HSLocalCoeff
end
end MindFormal.GroupsWorld
