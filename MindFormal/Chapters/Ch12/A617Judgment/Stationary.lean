import MindFormal.Run.A617Judgment.Stationary
import MindTag
set_option linter.style.header false

namespace MindFormal.A617Judgment
noncomputable section
open MeasureTheory ProbabilityTheory Set GroupsWorld NativeExpectationRepair
open scoped NNReal

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}

/-- 15.9.20; L620, A611-corrected J7 stationary form. P: the given full
experiment and the printed stationary first/joint writer/regulator moment
holds, coordinate by coordinate. C: the mean full assembled drift plus the
actual regulator and original innovation rates vanishes. Innovation
integrability is derived from the stationary moments and integrated writer.
Its equality to each original Brownian row on a covering native window is
proved, not supplied as a new driver. In particular all correlated signed II
terms, every unequal III rate, gain, D4, focus and strict-past returns remain
in the drift. When the actual innovation has zero expectation the printed
zero-mean specialization follows; localization or state moments alone are
not used to claim this. This corrected form requires neither RW01 nor an
invented blanket mean-zero assumption. -/
@[clause "15.9" 20]
theorem result_15_9_20_L620
    (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)
    (a : A) (t : ℝ≥0) (H : ∀ c, StationaryMoments E a t c) :
    (∀ c, Integrable (innovation E a t c) μ ∧
      (∫ ω, drift E a ω 0 c ∂μ) +
        ((∫ ω, E.observed.push a t ω c ∂μ) +
         (∫ ω, innovation E a t c ω ∂μ)) / t = 0) ∧
    (∀ᵐ ω ∂μ, ∀ s : ℝ≥0, ∃ k : ℕ, s ≤ k ∧
      s ≤ (E.equations.window k).time ω ∧ ∀ c,
        innovation E a s c ω =
          rowCont hB k ((E.equations.window k).rows a c) s ω) :=
  ⟨fun c ↦ stationary_balance E a t c (H c), innovation_original E a⟩

end
end MindFormal.A617Judgment
