import MindFormal.Run.A617Judgment.Reflected
import MindTag
set_option linter.style.header false
set_option linter.style.longLine false

namespace MindFormal.A617Judgment
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld CountableContinuationRepair
    CountableScopeRepair ReflectedOU
open scoped NNReal

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}

/-- 15.9.21; L620. P: a given complete experiment on its original sources
with exactly the printed minimal activity floor; links and values have no
physical cap. C: at every finite horizon/time/content, J2's integrating-factor
input is the entering activity plus the exponentially weighted FULL actual
target and the C1 integration-by-parts lift of the ACTUAL innovation.
The native activity is its decaying zero-floor Skorokhod reflection, whose
regulator is the explicit running negative-part supremum. The driver identity
to CompleteProjection is proved, not assumed. Full II/III, D4, varying gain,
focus pulses, both releases and causal returns stay inside the actual target.
The proof constructs the reflected comparison, proves its minimal regulator,
and uses pathwise uniqueness; it assumes neither an interior corridor nor a
frozen target, independent innovation, successful event or mean-zero premise. -/
@[clause "15.9" 21]
theorem result_15_9_21_L620
    (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)
    (a : A) (floor : OrdinaryFloor E a) :
    ∀ᵐ ω ∂μ, ∃ R : SharpRealization E a ω, ∀ (H : ℝ≥0) (i : Fin (N a))
      (t : HorizonTime (H : ℝ)),
      (activityDriver R.path i H t =
        CompleteProjection.coordinateInnovation E a (.inr (.inl i))
          (t : ℝ).toNNReal ω) ∧
      (nativeActivityLift R.path i H t = mindActivity (R.path.state 0) i +
        R.path.data.activity.ν * (∫ s in (0 : ℝ)..(t : ℝ),
          Real.exp (R.path.data.activity.ν*s) * R.path.target i s) +
        lift H.coe_nonneg R.path.data.activity.ν (activityDriver R.path i H) t) ∧
      (mindActivity (E.observed.path a (t : ℝ).toNNReal ω) i =
        Real.exp (-R.path.data.activity.ν*t) * (nativeActivityLift R.path i H t +
          floorRegulator (nativeActivityLift R.path i H) t)) := by
  filter_upwards [sharp_native E a floor] with ω ⟨P, hd, hs, hi, hm, hn⟩
  let R : SharpRealization E a ω := ⟨P, hd, hs, hi, hm, hn⟩
  refine ⟨R, fun H i t ↦ ⟨?_, nativeActivityLift_eq R.path i H t, ?_⟩⟩
  · rw [activityDriver_eq, R.innovation]
  · rw [← R.state (t : ℝ)]
    exact native_activity_formula R.path i H t

end
end MindFormal.A617Judgment
