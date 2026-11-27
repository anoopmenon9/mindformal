import MindFormal.Tools.A641Practice.Roles
import MindTag

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A641Practice
noncomputable section
open Set MeasureTheory
variable {S Ω A : Type*} {C : A → Type*} [MeasurableSpace S] [MeasurableSpace Ω]
  [Finite A] [∀ a, Finite (C a)]

/-- The printed stationary premise concerns the complete augmented state;
the activity read retains every calibrated meaning carrier. -/
@[clause "23.8" 37]
theorem result_23_8_37_L646 (μ : Measure Ω) (π : Measure S)
    (state : ℝ → Ω → S) (hstate : ∀ t, Measurable (state t))
    (hlaw : ∀ t, Measure.map (state t) μ = π)
    (x : S → (a : A) → C a → ℝ) (hx : ∀ a j, Measurable (fun s ↦ x s a j))
    (cue : (a : A) → C a) (meaning : (a : A) → Set (C a)) (bar : A → ℝ) :
    (∀ t a, μ ((state t) ⁻¹' roleRecognized x cue meaning bar a) =
      π (roleRecognized x cue meaning bar a)) ∧
    (∀ t, μ ((state t) ⁻¹' ⋃ a, roleRecognized x cue meaning bar a) =
      π (⋃ a, roleRecognized x cue meaning bar a)) ∧
    (∀ t, μ ((state t) ⁻¹' ⋂ a, roleRecognized x cue meaning bar a) =
      π (⋂ a, roleRecognized x cue meaning bar a)) :=
  stationary_role_projection μ π state hstate hlaw x hx cue meaning bar

/-- AS6's settled projection has the same within-mind concurrent read.
It gives no convergence theorem or universal factor-count law. -/
@[clause "23.9" 26]
theorem result_23_9_26_L646 (μ : Measure Ω) (π : Measure S)
    (state : ℝ → Ω → S) (hstate : ∀ t, Measurable (state t))
    (hlaw : ∀ t, Measure.map (state t) μ = π)
    (x : S → (a : A) → C a → ℝ) (hx : ∀ a j, Measurable (fun s ↦ x s a j))
    (cue : (a : A) → C a) (meaning : (a : A) → Set (C a)) (bar : A → ℝ) :
    (∀ t a, μ ((state t) ⁻¹' roleRecognized x cue meaning bar a) =
      π (roleRecognized x cue meaning bar a)) ∧
    (∀ t, μ ((state t) ⁻¹' ⋃ a, roleRecognized x cue meaning bar a) =
      π (⋃ a, roleRecognized x cue meaning bar a)) ∧
    (∀ t, μ ((state t) ⁻¹' ⋂ a, roleRecognized x cue meaning bar a) =
      π (⋂ a, roleRecognized x cue meaning bar a)) :=
  stationary_role_projection μ π state hstate hlaw x hx cue meaning bar

end
end MindFormal.A641Practice
