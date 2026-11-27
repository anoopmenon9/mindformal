import MindFormal.Run.CompanionSharedEvidence.Coverage
import MindTag

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.CompanionSharedEvidence
noncomputable section
open MeasureTheory Set GroupsWorld A630NativeMargins
open scoped NNReal BigOperators

variable {Ω A J Z U Hist : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  [Fintype Z] [MeasurableSpace Z] [MeasurableSingletonClass Z]

/-- MC2.5 is exact for the printed closed implemented finite quotient.
The Bellman recursion is `FiniteCoverage.value`, with zero maximum when
no continuation is available and an absorbing success flag. Every reachable
conditional complete history in C uses the same observed-state kernel;
every finite conditional plan has an actual native implementation. Finite
maximization derives an attaining native plan, rather than presuming one.
The uniform conditional kernel TV error yields min(1,d εK), for the same
target and implemented policy family. A desired success needs strict slack.
All learning, focus, actions and returns remain within each native step;
without C only the enlarged-controller bound is obtained. Supplied steps: none. -/
@[clause "21.12" 7]
theorem result_21_12_7 (M : FiniteCoverage Z U)
    (C : ImplementedCoverage (A := A) (N := N) (n := n) (V := V) (Λ := Λ)
      (hB := hB) (Hist := Hist) M) :
    (∀ d h,
      (∀ p, M.valid d (C.state h) p →
        (μ.map (C.instrument d h p).read).real {z | M.hit z = true} ≤ M.value d (C.state h)) ∧
      (∃ p, M.valid d (C.state h) p ∧
        (μ.map (C.instrument d h p).read).real {z | M.hit z = true} = M.value d (C.state h))) ∧
    (∀ (R : FiniteCoverage Z U) (ε : ℝ), 0 ≤ ε →
      (∀ z, M.hit z = R.hit z) →
      (∀ d z p, M.valid d z p ↔ R.valid d z p) →
      (∀ u z, FiniteCoverage.kernelTV M R u z ≤ ε) →
      ∀ d h,
        |M.value d (C.state h)-R.value d (C.state h)| ≤ min 1 (d*ε) ∧
        ∀ desired : ℝ, desired+min 1 (d*ε) < R.value d (C.state h) →
          ∃ p, M.valid d (C.state h) p ∧
            desired < (μ.map (C.instrument d h p).read).real {z | M.hit z = true}) := by
  refine ⟨C.exact_optimum,?_⟩
  intro R ε nonnegative sameHit sameFamily error d h
  have bound := FiniteCoverage.optimum_simulation M R ε nonnegative sameHit sameFamily
    error d (C.state h)
  refine ⟨bound,?_⟩
  intro desired margin
  obtain ⟨p,valid,optimal⟩ := (C.exact_optimum d h).2
  refine ⟨p,valid,?_⟩
  rw [optimal]
  linarith [(abs_le.mp bound).1]

end
end MindFormal.CompanionSharedEvidence
