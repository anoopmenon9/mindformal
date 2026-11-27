import MindFormal.Example.CashDirect.Records
import MindFormal.Example.CashDirect.SharedNoise

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.CashDirect
noncomputable section
open Set MeasureTheory
open scoped NNReal

variable {Ω : Type*} [MeasurableSpace Ω]
  (G : EquationGround Ω Coord) (hG : CompletedEquationGround G)

/-- One original-innovation event pays both arms, every query and return.
The shared constant loading is charged once, without independence. -/
theorem joint_event :
    ∃ good : Set Ω, MeasurableSet good ∧
      1-(box G hG false).errorProbability ≤ G.μ.real good ∧
      99/100 < G.μ.real good ∧
      ∀ ω ∈ good, GoodRun G hG false ω ∧ GoodRun G hG true ω := by
  obtain ⟨good,hm,hp,hpositive,hg⟩ := common_event G hG
  exact ⟨good,hm,hp,hpositive,fun ω hω ↦ ⟨hg ω hω false,hg ω hω true⟩⟩

/-- A single finite prepared comparator gives a bracketed cash price above
the mean and chooses the mean on the changed direct prompt. Its unchanged
prompt chooses the prospect, on the same joint original-noise event. -/
theorem compatible_disagreement :
    (experiment G hG false).mind=(experiment G hG true).mind ∧
    (experiment G hG false).start=(experiment G hG true).start ∧
    Measurable (fun ω ↦ priceResult (word G hG true ω)) ∧
    ∃ good : Set Ω, MeasurableSet good ∧
      1-(box G hG false).errorProbability ≤ G.μ.real good ∧
      99/100 < G.μ.real good ∧
      ∀ ω ∈ good,
        (∀ changed : Bool, GoodRun G hG changed ω ∧
          ∀ j : Fin 3, ∃ t ∈ Icc (queryStart j) (queryStart j+queryLength),
            (experiment G hG changed).supportRecord horizon false j.val ω =
              (t,Sum.inl (command (winnerAt changed j))) ∧
            command (winnerAt changed j) ∈
              (experiment G hG changed).aware ω t (1/20)) ∧
        decode (word G hG true ω)=some (1/8) ∧
        decodeInterval (word G hG true ω)=some (queryAmount 0,queryAmount 1) ∧
        |(1/8:ℝ)-root| ≤ (2*(1/100000)/scale)/(1/4)+1/100 ∧
        meanAmount < (1/8:ℝ) ∧
        word G hG false ω 2=Sum.inl (command 0) ∧
        word G hG true ω 2=Sum.inl (command 1) := by
  refine ⟨rfl,rfl,price_measurable G hG true,?_⟩
  obtain ⟨good,hm,hp,hpositive,hg⟩ := joint_event G hG
  refine ⟨good,hm,hp,hpositive,?_⟩
  intro ω hω
  have hf := (hg ω hω).1
  have ht := (hg ω hω).2
  have hprice := native_price G hG true ω ht
  refine ⟨?_,hprice.1,hprice.2.1,hprice.2.2.1,hprice.2.2.2,?_,?_⟩
  · intro changed
    have hc : GoodRun G hG changed ω := by
      cases changed
      · exact hf
      · exact ht
    refine ⟨hc,?_⟩
    intro j
    obtain ⟨t,hwindow,he,ha,_⟩ := aware_records G hG changed ω hc j
    exact ⟨t,hwindow,he,ha⟩
  · simpa [winnerAt,winner] using native_labels G hG false ω hf 2
  · simpa [winnerAt,winner] using native_labels G hG true ω ht 2

end
end MindFormal.CashDirect
