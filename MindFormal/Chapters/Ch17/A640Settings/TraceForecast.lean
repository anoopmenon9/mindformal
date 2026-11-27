import MindFormal.Run.A640Settings.TraceForecast
import MindTag

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A640Settings
noncomputable section
open scoped BigOperators
variable {C T Λ : Type*} {n : ℕ} [Fintype C] [Fintype Λ]

/-- MS6.3 with every sender, horizon and value element. At a fixed current
state rate changes enter through the full residual and hence both III and
gain; subsequent eligibility retains the actual moving trace. -/
@[clause "19.69" 4]
theorem result_19_69_4_L646 (d : MindDriftData C n T Λ) (u q : C → ℝ)
    (s : MindState C n T Λ) (rate' : Λ → ℝ) :
    (∀ a b, assembledResidual {d with rate := rate'} u s a b-assembledResidual d u s a b =
      ∑ j, (∑ l, d.presenceDerivative (mindTrace s j) l*(rate' l-d.rate l)*
        (mindActivity s j-mindTrace s j l))*mindValue s j b a) ∧
    (∀ i a b, assembledDrift {d with rate := rate'} u q s (.inr (.inr (.inl (i,b,a))))-
      assembledDrift d u q s (.inr (.inr (.inl (i,b,a)))) =
      d.presence (mindTrace s i)*d.η b*
        (d.response (assembledResidual {d with rate := rate'} u s a) b-
          d.response (assembledResidual d u s a) b)) ∧
    (∀ i j, assembledDrift {d with rate := rate'} u q s (.inl (i,j))-
      assembledDrift d u q s (.inl (i,j)) =
      (d.gain (fun a b ↦ |assembledResidual {d with rate := rate'} u s a b|)-
        d.gain (fun a b ↦ |assembledResidual d u s a b|))*
          A641Practice.fullRelationBracket d u q s i j) :=
  ⟨forecast_rate_change d u s rate', trace_rate_value_change d u q s rate',
    trace_rate_relation_change d u q s rate'⟩

end
end MindFormal.A640Settings
