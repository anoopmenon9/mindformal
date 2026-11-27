import MindFormal.Run.A641Practice.Writers
import MindTag

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A641Practice
noncomputable section
open scoped BigOperators
variable {C T Λ : Type*} {n : ℕ} [Fintype C] [Fintype Λ]

/-- Current III scales the signed lesson, including every forecast
contributor and horizon. No awareness or future preference is asserted. -/
@[clause "23.8" 27]
theorem result_23_8_27_L646 (d : MindDriftData C n T Λ) (u q : C → ℝ)
    (s : MindState C n T Λ) (i : C) (b : Fin n) (a : T) (η' : Fin n → ℝ) :
    assembledDrift {d with η := η'} u q s (.inr (.inr (.inl (i,b,a))))-
      assembledDrift d u q s (.inr (.inr (.inl (i,b,a)))) =
      (η' b-d.η b)*fullValueLesson d u s i b a :=
  learning_rate_difference d u q s i b a η'

/-- The binding derivative retains both complete II writers and the full
gain. Its two signed terms admit no unconditional memory direction. -/
@[clause "23.8" 34]
theorem result_23_8_34_L646 (d : MindDriftData C n T Λ) (u q : C → ℝ)
    (s : MindState C n T Λ) (i j : C) :
    HasDerivAt (fun β ↦ assembledDrift {d with β := β} u q s (.inl (i,j)))
      (d.gain (fun a b ↦ |assembledResidual d u s a b|)*
        (mindActivity s i*(d.presence (mindTrace s j)-mindRelation s i j)-
          d.presence (mindTrace s j)*
            (d.drive (u i) (q i) (mindValue s i)-∑ l, mindRelation s i l*mindActivity s l))) d.β :=
  binding_derivative d u q s i j

/-- AS1.6 at a specified complete coefficient/input/focus/state background:
when every trace rate, every value learning rate and the current full gain
are positive, zero assembled continuous drift is equivalent to activity
equaling its complete-pool target, traces equaling activity, and every full
II bracket and III lesson vanishing. Both II terms and every horizon remain.
This pointwise drift balance asserts neither a native constant path under
noise nor existence or attraction of an invariant distribution. -/
@[clause "23.8" 35]
theorem result_23_8_35_L646 (d : MindDriftData C n T Λ) (u q : C → ℝ)
    (s : MindState C n T Λ) (hrate : ∀ l, 0 < d.rate l) (hη : ∀ b, 0 < d.η b)
    (hM : 0 < d.gain (fun a b ↦ |assembledResidual d u s a b|)) :
    assembledDrift d u q s = 0 ↔
      (∀ i, mindActivity s i = normalizedTarget d.activity.σ d.activity.g (assembledInputs d u q s) i) ∧
      (∀ i l, mindTrace s i l = mindActivity s i) ∧
      (∀ i j, fullRelationBracket d u q s i j = 0) ∧
      (∀ i b a, fullValueLesson d u s i b a = 0) :=
  full_point_balance d u q s hrate hη hM

/-- AS6's general compatible pointwise balance retains AS1.6's complete
state, received inputs and focus. Positive trace/learning rates and positive
current gain make zero continuous drift equivalent to all activity targets,
D4 equalities, both-term II brackets and full III lessons balancing together.
No exchangeable teaching hold is added and no stationary law is constructed. -/
@[clause "23.9" 18]
theorem result_23_9_18_L646 (d : MindDriftData C n T Λ) (u q : C → ℝ)
    (s : MindState C n T Λ) (hrate : ∀ l, 0 < d.rate l) (hη : ∀ b, 0 < d.η b)
    (hM : 0 < d.gain (fun a b ↦ |assembledResidual d u s a b|)) :
    assembledDrift d u q s = 0 ↔
      (∀ i, mindActivity s i = normalizedTarget d.activity.σ d.activity.g (assembledInputs d u q s) i) ∧
      (∀ i l, mindTrace s i l = mindActivity s i) ∧
      (∀ i j, fullRelationBracket d u q s i j = 0) ∧
      (∀ i b a, fullValueLesson d u s i b a = 0) :=
  full_point_balance d u q s hrate hη hM

end
end MindFormal.A641Practice
