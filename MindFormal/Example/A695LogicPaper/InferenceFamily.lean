import MindFormal.Example.A695LogicPaper.InferenceLive

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.A695LogicPaper.Inferences
noncomputable section
open Set MeasureTheory A617Judgment A617Judgment.EpisodeFamily
open scoped NNReal
namespace Bank
variable {allow : ℝ} (A : Bank allow)
    {Ω : Type*} [MeasurableSpace Ω]
    (B : EquationGround Ω (Coord 4)) (hB : CompletedEquationGround B)
    (clock : ClockRealization B 10 (generator.markLaw 10 (by norm_num) rate_cap))

/-- The actual joint finite battery, including native attention, native
acts and the consequent input on each act's own strict-past history. -/
def Tested (ε : ℝ) (he : 0 < ε) (he1 : ε < 1) : Prop :=
  ∃ S : Set Ω,MeasurableSet S ∧ 1-4*A.C.price 10 ≤ B.μ.real S ∧
    ∀ ω ∈ S,∀ i : Fin 4,
      (∀ j : Fin 3,A.alpha ≤ mindActivity
        (((A.nativeTrial B hB clock ε he he1 i).supportHistory ω).state (A.read j))
          (receiver i) ↔ i.val ≤ j.val) ∧
      A.NativeTeaching B hB clock ε he he1 i ω

def Rates (failure ε : ℝ) (he : 0 < ε) (he1 : ε < 1) : Prop :=
  let p := A.endorsement B hB clock ε he he1
  p 0 ∈ Icc (1-failure) 1 ∧
    p 1 ∈ Icc (2/3-failure) (2/3+failure) ∧
    p 2 ∈ Icc (1/3-failure) (1/3+failure) ∧
    p 3 ∈ Icc 0 failure ∧ p 3 < p 2 ∧ p 2 < p 1 ∧ p 1 < p 0

theorem rates (failure ε : ℝ) (hf : A.C.price 10 < failure) (hf6 : failure < 1/6)
    (he : 0 < ε) (he1 : ε < 1) (he2 : 2*ε < A.alpha/100)
    (herr : A.comparisonError ε < min 1 (A.alpha/100)) :
    A.Rates B hB clock failure ε he he1 := by
  let := B.probability
  let p := A.endorsement B hB clock ε he he1
  have hb (i : Fin 4) : idealRate i-failure ≤ p i ∧ p i ≤ idealRate i+failure := by
    have hi := A.endorsement_bounds B hB clock ε he he1 he2 herr i
    exact ⟨by linarith,by linarith⟩
  have h0 := hb 0
  have h1 := hb 1
  have h2 := hb 2
  have h3 := hb 3
  norm_num [idealRate] at h0 h1 h2 h3
  have hp0 : p 0 ≤ 1 := measureReal_le_one
  have hp3 : 0 ≤ p 3 := measureReal_nonneg
  have h0' : 1-failure ≤ p 0 := by linarith
  have h1' : p 1 ∈ Icc (2/3-failure) (2/3+failure) := ⟨by linarith,h1.2⟩
  have h2' : p 2 ∈ Icc (1/3-failure) (1/3+failure) := ⟨by linarith,h2.2⟩
  exact ⟨⟨h0',hp0⟩,h1',h2',⟨hp3,h3.2⟩,strict_order hf6 p hb⟩

end Bank

/-- Any positive assigned failure allowance below one sixth admits a
single finite acquired bank and one live perturbation, chosen before the
original Brownian/world realization and used for all four inferences.
The random deadline has the same independent uniform law for all four. -/
theorem finite_four_inference {failure : ℝ} (hf : 0 < failure) (hf6 : failure < 1/6) :
    ∃ A : Bank (failure/4),∃ ε : ℝ,∃ he : 0 < ε,∃ he1 : ε < 1,
      2*ε < A.alpha/100 ∧ A.comparisonError ε < min 1 (A.alpha/100) ∧
      (A.C.G (receiver 0) (premise 0)>amplitude A.C.P A.C.D.U*cut 0 ∧
       amplitude A.C.P A.C.D.U*cut 0>A.C.G (receiver 1) (premise 1) ∧
       A.C.G (receiver 1) (premise 1)>amplitude A.C.P A.C.D.U*cut 1 ∧
       amplitude A.C.P A.C.D.U*cut 1>A.C.G (receiver 2) (premise 2) ∧
       A.C.G (receiver 2) (premise 2)>amplitude A.C.P A.C.D.U*cut 2 ∧
       amplitude A.C.P A.C.D.U*cut 2>A.C.G (receiver 3) (premise 3)) ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω]
        (B : EquationGround Ω (Coord 4)) (hB : CompletedEquationGround B)
        (clock : ClockRealization B 10 (generator.markLaw 10 (by norm_num) rate_cap)),
        A.Tested B hB clock ε he he1 ∧ A.Rates B hB clock failure ε he he1 := by
  obtain ⟨A⟩ := bank_exists (show 0 < failure/4 by positivity)
  obtain ⟨ε,he,he1,he2,herr⟩ := A.live_parameter
  refine ⟨A,ε,he,he1,he2,herr,A.acquired_ordering,?_⟩
  intro Ω _ B hB clock
  exact ⟨A.live_battery B hB clock ε he he1 he2 herr,
    A.rates B hB clock failure ε (A.price.trans (by linarith)) hf6 he he1 he2 herr⟩

end
end MindFormal.A695LogicPaper.Inferences
