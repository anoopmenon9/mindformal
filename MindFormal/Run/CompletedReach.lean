import MindFormal.Run.CompletedMarkLimit
import MindFormal.Tools.ReachedKernel
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 256

namespace MindFormal
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology VaryingProbability
open scoped NNReal ENNReal

variable {Ω A : Type*} [MeasurableSpace Ω] [Fintype A] [Nonempty A]
  {N n : A → ℕ} {T Λ : A → Type*} [∀ a, Fintype (T a)] [∀ a, Fintype (Λ a)]
  {J : Type*} [Fintype J]
  {I : (a : A) → EquationInstance (N a) (n a) (T a) (Λ a) J}
  {G : EquationGround Ω J}

namespace HomogeneousGroupWorld
variable (W : HomogeneousGroupWorld I G) (admission : ∀ a, InstanceAdmission (I a))
  (constant : ∀ a, ConstantInstanceNoise (I a)) (complete : CompletedEquationGround G)
  (start : (a : A) → EquationStart G (N a) (n a) (T a) (Λ a))
local notation "E" => W.group admission constant complete start
local notation "X" => W.currentState admission constant complete start
local notation "P" => W.program admission constant complete start
local notation "K" => W.completedKernel admission constant complete start

/-- OM2.1: the actual preparation is the own-noise run to τ. Reaching
means convergence of the complete entering laws at successive native
completions. Invariance and probability belong to the reached law, never
to the finite preparation. Use at a declared stopping time. -/
def completedReached (τ : Ω → ℝ≥0) (H : ℝ≥0) (participants : List A)
    (π : Measure (P H).State) : Prop :=
  IsProbabilityMeasure π ∧ K H participants ∘ₘ π = π ∧
    ReadsTendsto (fun k ↦ G.μ.map (X ((E).completionTimes τ H participants k))) π atTop

/-- The reached-set definition uses the actual completed run, whose
entering laws are proved to iterate the computed kernel. -/
theorem completedReached_iff {τ : Ω → ℝ≥0}
    (hτ : IsStoppingTime G.filtration (fun ω ↦ (τ ω : WithTop ℝ≥0)))
    (H : ℝ≥0) (participants : List A) (π : Measure (P H).State) :
    W.completedReached admission constant complete start τ H participants π ↔
      MinorizedInvariant.Reached (K H participants) (G.μ.map (X τ)) π := by
  simp only [completedReached, MinorizedInvariant.Reached,
    W.completed_fixed_iterate_distribution admission constant complete start hτ]

/-- OM1's positive m-step minorization constructs exactly one reached
flow from the actual preparation. No attraction or restart is assumed. -/
theorem completedReached_singleton {τ : Ω → ℝ≥0}
    (hτ : IsStoppingTime G.filtration (fun ω ↦ (τ ω : WithTop ℝ≥0)))
    (H : ℝ≥0) (participants : List A)
    (ν : Measure (P H).State) [IsProbabilityMeasure ν] (ε : ℝ≥0∞)
    (hε : ε ≤ 1) (hpos : ε ≠ 0) (m : ℕ) (hm : 0 < m)
    (minor : ∀ x, ε • ν ≤ MinorizedInvariant.power (K H participants) m x) :
    ∃ π, W.completedReached admission constant complete start τ H participants π ∧
      ∀ ζ, W.completedReached admission constant complete start τ H participants ζ ↔ ζ = π := by
  have := G.probability
  simpa only [W.completedReached_iff admission constant complete start hτ] using
    MinorizedInvariant.reached_singleton_blocks (K H participants) ν ε hε hpos m hm minor
      (G.μ.map (X τ))

/-- On every reached law with positive free mass, actual free-act
probabilities converge to its normalized native mark law. No-act outcomes
are among the declared finite marks, not conditioned away. -/
theorem completedReached_price_tendsto {τ : Ω → ℝ≥0}
    (H : ℝ≥0) (participants : List A)
    (π : Measure (P H).State) [IsProbabilityMeasure π]
    (reached : W.completedReached admission constant complete start τ H participants π)
    {R C : Type*} [Fintype R] [MeasurableSpace R] [MeasurableSingletonClass R]
    [DecidableEq C] (mark : (P H).Record × ℝ≥0 → R) (hm : Measurable mark)
    (free : R → Bool) (read : R → C) (c : C)
    (positive : 0 < (W.completedMarkedLaw admission constant complete start H participants π
      mark hm).accepted free) :
    letI := G.probability
    Tendsto (fun k ↦ (W.completedMarkedLaw admission constant complete start H participants
      (G.μ.map (X ((E).completionTimes τ H participants k))) mark hm).price free read c)
      atTop (𝓝 ((W.completedMarkedLaw admission constant complete start H participants π
        mark hm).price free read c)) := by
  have := G.probability
  exact W.completed_price_tendsto admission constant complete start H participants _ π reached.2.2
    mark hm free read c (by rwa [W.completed_accepted_eq_integral] at positive)

end HomogeneousGroupWorld
end
end MindFormal
