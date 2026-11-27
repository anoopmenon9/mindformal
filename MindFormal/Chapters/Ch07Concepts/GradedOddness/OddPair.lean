import MindFormal.Example.ReasoningPreparations.OddNative
import MindFormal.Chapters.Ch07Concepts.GradedOddness.Means
set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false
namespace MindFormal.Concepts.GradedOddness
noncomputable section
open Set MeasureTheory MindFormal.ReasoningPreparations MindFormal.TaskPreparations
open scoped NNReal BigOperators

def oddRating : Fin 15 ⊕ Unit → ℝ
  | .inl i => if i.val<7 then i.val+1 else 1
  | .inr _ => 1
def oddNumber : Fin 2 → ℕ := ![3,7]

theorem odd_rating_range (o : Fin 15 ⊕ Unit) : oddRating o ∈ Icc (1:ℝ) 7 := by
  cases o with
  | inr u => norm_num [oddRating]
  | inl i => fin_cases i <;> norm_num [oddRating]

/-- An original admitted, positive-noise mind with one common learned
seven-point scale, separate feature/definition routes, both value rates and
act-dependent primary returns. Both known odd numbers receive native YES;
their rating bins and mean ratings differ. Only the Brownian ground is data. -/
theorem odd_pair {Ω : Type*} [MeasurableSpace Ω]
    (G : EquationGround Ω (Coord 15)) (hG : CompletedEquationGround G) :
    (∀ j, Odd (oddNumber j)) ∧
    (∀ a b, (oddExperiment a G hG).mind=(oddExperiment b G hG).mind) ∧
    (∫ ω,ratingRead (oddExperiment 0 G hG) 1 oddRating ω ∂G.μ)<
      (∫ ω,ratingRead (oddExperiment 1 G hG) 1 oddRating ω ∂G.μ) ∧
    ∃ good : Set Ω, MeasurableSet good ∧ 1-4*fullFailure 15≤G.μ.real good ∧
      4*fullFailure 15<1/1000000 ∧
      ∀ ω ∈ good, ratingRead (oddExperiment 0 G hG) 1 oddRating ω=2 ∧
        ratingRead (oddExperiment 1 G hG) 1 oddRating ω=5 ∧
        ((oddExperiment 2 G hG).supportRecord 1 false 0 ω).2=Sum.inl 0 ∧
        ((oddExperiment 3 G hG).supportRecord 1 false 0 ω).2=Sum.inl 0 := by
  let := G.probability
  obtain ⟨good,hm,hp,small,records⟩ := odd_native G hG
  have labels (a : Fin 4) (ω : Ω) (hω : ω ∈ good) :
      ((oddExperiment a G hG).supportRecord 1 false 0 ω).2=Sum.inl (oddWinner a) := by
    obtain ⟨t,_,he⟩ := records ω hω a
    exact congrArg Prod.snd he
  have m0 := rating_mean_error (oddExperiment 0 G hG) 1 oddRating odd_rating_range
    G.μ good hm (4*fullFailure 15) hp (oddWinner 0) (labels 0)
  have m1 := rating_mean_error (oddExperiment 1 G hG) 1 oddRating odd_rating_range
    G.μ good hm (4*fullFailure 15) hp (oddWinner 1) (labels 1)
  norm_num [oddRating,oddWinner] at m0 m1
  refine ⟨?_,fun a b ↦ odd_common_mind a b,?_,good,hm,hp,small,?_⟩
  · intro j
    fin_cases j <;> norm_num [oddNumber]
  · have h0 := (abs_le.mp m0).2
    have h1 := (abs_le.mp m1).1
    linarith
  · intro ω hω
    have h0 := labels 0 ω hω
    have h1 := labels 1 ω hω
    refine ⟨?_,?_,labels 2 ω hω,labels 3 ω hω⟩
    · unfold ratingRead
      rw [h0]
      norm_num [oddRating,oddWinner]
    · unfold ratingRead
      rw [h1]
      norm_num [oddRating,oddWinner]

end
end MindFormal.Concepts.GradedOddness
