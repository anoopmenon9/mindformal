import MindFormal.Equations.Foundations
import MindFormal.Equations.FirstCrossing
import MindTag
set_option linter.style.header false

namespace MindFormal
noncomputable section
open MeasureTheory

/-- 03.1: a constant measurable observation of a probability-distributed run
has a point-mass distribution, even if the run itself has nonzero innovations.
This is a read/distribution fact, not a construction of a stochastic process. -/
theorem constant_observation_distribution {Run Out : Type*}
    [MeasurableSpace Run] [MeasurableSpace Out] (μ : Measure Run)
    [IsProbabilityMeasure μ] (value : Out) :
    observationDistribution ⟨fun _ ↦ value, measurable_const⟩ μ = Measure.dirac value := by
  simp [observationDistribution, Measure.map_const]

/-- 03.2: histories safe through n deterministic updates, including time zero. -/
def safeThrough {S : Type*} (F : S → S) (B : Set S) (n : ℕ) : Set S :=
  {x | ∀ k, k ≤ n → (F^[k]) x ∈ B}

/-- 03.2: histories safe after every finite number of deterministic updates.
S must be the complete history, including both native release clocks. -/
def safeForever {S : Type*} (F : S → S) (B : Set S) : Set S :=
  {x | ∀ k, (F^[k]) x ∈ B}

/-- 03.2: the indefinitely safe histories satisfy the exact invariant-set
equation, safety now and safety after the update. The update acts on complete
history; this does not identify a supplied discrete map with a noisy mind. -/
@[clause "03.2" 4]
theorem safeForever_fixed {S : Type*} (F : S → S) (B : Set S) :
    safeForever F B = B ∩ F ⁻¹' safeForever F B := by
  ext x
  constructor
  · intro hx
    refine ⟨by simpa using hx 0, fun k ↦ ?_⟩
    simpa only [Function.iterate_succ_apply] using hx (k + 1)
  · rintro ⟨hx, hF⟩ k
    cases k with
    | zero => simpa using hx
    | succ k => simpa only [Function.iterate_succ_apply] using hF k

/-- 03.2: every forward-invariant safe set is contained in the indefinitely
safe histories. Together with the fixed-set identity this proves greatestness
for the deterministic reference, without presupposing the conclusion. -/
theorem safeForever_greatest {S : Type*} (F : S → S) (B A : Set S)
    (hsafe : A ⊆ B) (hinv : Set.MapsTo F A A) : A ⊆ safeForever F B := by
  intro x hx k
  apply hsafe
  induction k with
  | zero => simpa using hx
  | succ k ih =>
    simpa only [Function.iterate_succ_apply'] using hinv ih

end
end MindFormal
