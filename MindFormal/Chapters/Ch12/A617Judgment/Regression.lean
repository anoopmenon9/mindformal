import MindFormal.Tools.StationaryWriterRows.Regression
import MindTag
set_option linter.style.header false

namespace MindFormal.A617Judgment
noncomputable section
open MeasureTheory Matrix StationaryWriterRows
open scoped BigOperators

/-- 15.16.7; L620. P: precisely U7's fixed-profile coefficient comparison:
positive gain, C=x, a currently driven receiver x_i=X1_H, e_i=U1_H and
positive-definite complete predictor Gram. C: the unique correction-only
normal-equation solution has self weight U/X, every other weight zero and
zero error on every presentation. All four positive cue/outcome combinations
supply full rank; their arbitrary positive gain-weighted Gram is positive
definite. This predictor check prevents an external-label delta-rule theorem
from being applied to the full native predictor vector. As printed, beta=0
is a boundary diagnostic, not an admitted native replacement or an assertion
that native activity is clamped to indicators. No native acquisition or
calibration conclusion is assumed or inferred from zero regression error. -/
@[clause "15.16" 7]
theorem result_15_16_7_L620 {Ω I : Type*} [MeasurableSpace Ω]
    [Fintype I] [DecidableEq I] (μ : Measure Ω) (R : RowData Ω I)
    (i : I) (outcome : Ω → Bool) (U X : ℝ) (hX : 0 < X)
    (hM : ∀ ω, 0 < R.M ω) (hC : ∀ ω j, R.C ω j = R.x ω j)
    (hxi : ∀ ω, R.x ω i = X * (if outcome ω then 1 else 0))
    (hei : ∀ ω, R.e ω = U * (if outcome ω then 1 else 0))
    (hG : (R.G μ).PosDef) :
    (let w : I → ℝ := Pi.single i (U / X)
     (∀ ω, R.e ω - ∑ j, R.x ω j * w j = 0) ∧
       (R.G μ).mulVecLin w = R.f μ ∧
       (∀ v, (R.G μ).mulVecLin v = R.f μ ↔ v = w)) ∧
    (∀ (cue : Ω → Bool),
      (∀ z : Bool × Bool, 0 < μ {ω | (cue ω, outcome ω) = z}) →
      ∀ a b c : ℝ, a ≠ 0 → b ≠ 0 → c ≠ 0 → ∀ v : Fin 3 → ℝ,
        (∀ᵐ ω ∂μ, a * v 0 + (if cue ω then b else 0) * v 1 +
          (if outcome ω then c else 0) * v 2 = 0) ↔ v = 0) ∧
    (∀ p gain : Bool × Bool → ℝ, (∀ z, 0 < p z) →
      (∀ z, 0 < gain z) → ∀ a b c : ℝ, a ≠ 0 → b ≠ 0 → c ≠ 0 →
        ((cueDesign a b c)ᴴ * Matrix.diagonal (fun z ↦ p z * gain z) *
          cueDesign a b c).PosDef) :=
  ⟨indicator_regression μ R i outcome U X hX hM hC hxi hei hG,
   fun cue hfour ↦ four_combinations_full_rank μ cue outcome hfour,
   four_atom_gram⟩

end
end MindFormal.A617Judgment
