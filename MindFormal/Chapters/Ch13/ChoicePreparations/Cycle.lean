import MindFormal.Example.ChoicePreparations.CycleNative
import MindFormal.Chapters.Ch13.FiniteRepresentation.Cycle

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.ChoicePreparations.Cycle
noncomputable section
open Set MeasureTheory
open scoped NNReal

variable {Ω : Type*} [MeasurableSpace Ω]

theorem admitted_cycle (G : EquationGround Ω Coord) (hG : CompletedEquationGround G) :
    InstanceAdmission mind ∧ ∀ m : Fin 3, 1-54/100000000 ≤ G.μ.real (wins G hG m) :=
  ⟨admitted, native_probability G hG⟩

theorem probability_sum (G : EquationGround Ω Coord) (hG : CompletedEquationGround G) :
    299999838/100000000 ≤
      G.μ.real (wins G hG 0)+G.μ.real (wins G hG 1)+G.μ.real (wins G hG 2) := by
  have h0 := native_probability G hG 0
  have h1 := native_probability G hG 1
  have h2 := native_probability G hG 2
  linarith

/-- The retained native cycle exceeds every fixed-order mixture's sum,
including arbitrary mixing spaces and possible deferral in each menu. -/
theorem exceeds_mixture (G : EquationGround Ω Coord) (hG : CompletedEquationGround G)
    {Ξ X : Type*} [MeasurableSpace Ξ] (μ : Measure Ξ) [IsProbabilityMeasure μ]
    (order : Ξ → X → X → Prop)
    (trans : ∀ ξ ⦃i j k⦄, order ξ i j → order ξ j k → order ξ i k)
    (irrefl : ∀ ξ i, ¬order ξ i i) (a b c : X)
    (AB BC CA : Set Ξ) (hAB : MeasurableSet AB) (hBC : MeasurableSet BC) (hCA : MeasurableSet CA)
    (wAB : ∀ ξ ∈ AB, order ξ b a) (wBC : ∀ ξ ∈ BC, order ξ c b)
    (wCA : ∀ ξ ∈ CA, order ξ a c) :
    299999838/100000000 ≤
      G.μ.real (wins G hG 0)+G.μ.real (wins G hG 1)+G.μ.real (wins G hG 2) ∧
    μ.real AB+μ.real BC+μ.real CA ≤ 2 ∧
    μ.real AB+μ.real BC+μ.real CA <
      G.μ.real (wins G hG 0)+G.μ.real (wins G hG 1)+G.μ.real (wins G hG 2) := by
  have hc := probability_sum G hG
  have hm := FiniteRepresentation.fixed_order_mixture_cycle μ order trans irrefl
    a b c AB BC CA hAB hBC hCA wAB wBC wCA
  exact ⟨hc,hm,by linarith⟩

end
end MindFormal.ChoicePreparations.Cycle
