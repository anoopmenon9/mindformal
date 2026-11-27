import MindTag
import MindFormal.Run.A630GameLearning.NativeCredit

set_option linter.style.header false
set_option linter.style.longLine false

namespace MindFormal.A630GameLearning
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld
open scoped NNReal

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}

/-- 19.23.7, G2; L632. P: every supplied complete native population,
member, pair of contents, fixed signed read, value kind and horizon, and
every finite sample-dependent observation/stopping horizon. H: the printed
native equations with the ordinary activity floor. Supplied steps: none.
C: the complete integrated III comparison, with integrable finite writer
and the original signed innovation retained. No affine response, frozen
prediction, innovation centering, chosen act or successful history is a
premise. The signed response sums all kinds and horizons; the full native
residual includes all contents, D4 traces and prediction terms. -/
@[clause "19.23" 7]
theorem result_19_23_7_L632
    (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)
    (floor : A674GeneralNoise.FloorOnly E)
    (a : A) (ell : V a → Fin (n a) → ℝ) (i j : Fin (N a)) :
    (∀ᵐ ω ∂μ, ∀ H : ℝ, 0 ≤ H →
      IntervalIntegrable (fun t ↦ nativeCreditWriter E a ell i j t ω) volume 0 H ∧
      nativeSigned E a ell i j H ω - nativeSigned E a ell i j 0 ω =
        (∫ t in (0 : ℝ)..H, nativeCreditWriter E a ell i j t ω) +
          nativeCreditInnovation E a ell i j H.toNNReal ω) ∧
    (∀ τ : Ω → ℝ≥0, ∀ᵐ ω ∂μ,
      nativeSigned E a ell i j (τ ω) ω - nativeSigned E a ell i j 0 ω =
        (∫ t in (0 : ℝ)..(τ ω : ℝ), nativeCreditWriter E a ell i j t ω) +
          nativeCreditInnovation E a ell i j (τ ω) ω) := by
  refine ⟨?_,fun τ ↦ native_credit_finite_stop E floor a ell i j τ⟩
  filter_upwards [native_credit_integrable E floor a ell i j,
    native_credit_identity E floor a ell i j] with ω hi he H hH
  exact ⟨hi H hH,he H hH⟩

end
end MindFormal.A630GameLearning
