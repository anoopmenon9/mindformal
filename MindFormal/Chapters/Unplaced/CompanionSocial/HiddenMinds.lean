import MindTag
import MindFormal.Run.CompanionSocial.HiddenMinds
import MindFormal.Chapters.Ch14.ObservedQuotient

set_option linter.style.header false

namespace MindFormal.CompanionSocial
noncomputable section
open Set MeasureTheory
open HiddenMinds
open scoped NNReal

/-- 19.1.2: on ANY supplied completed Brownian ground the construction
admits one content and two contents, with different positive common W
loadings and full native equations. For EVERY member of the declared
progressive common-input protocol family all sensed-input times and all
V slots have equal laws. Output remains nonconstant in activity and value;
II/III/D4, the full pool, reflected activity, signed uncapped W/v, native
Y=x focus and both clocks remain those of the admitted run. This is an
existential interface counterexample, at constant original-source loadings. -/
@[clause "19.1" 2]
theorem result_19_1_2 {Ω : Type*} [MeasurableSpace Ω]
    (G : EquationGround Ω Unit) (hG : CompletedEquationGround G) :
    ∀ P : PortProtocol G,
      ∃ small : AdmittedExperiment Ω 1 2 Unit Unit Unit,
      ∃ large : AdmittedExperiment Ω 2 2 Unit Unit Unit,
        small = experiment 0 G hG P ∧ large = experiment 1 G hG P ∧
        (data 0 G hG P).toPhysicalBrownianData.EvaluatedCompleteRun ∧
        (data 1 G hG P).toPhysicalBrownianData.EvaluatedCompleteRun ∧
        (∀ z, (mind 0).amplitude z (.inl (0, 0)) () = 1) ∧
        (∀ z, (mind 1).amplitude z (.inl (0, 0)) () = 2) ∧
        (output ⟨(0, 0), le_rfl⟩ = 0 ∧
          output ⟨(1 / 2, 0), by norm_num⟩ = 1 / 2 ∧
          output ⟨(0, fun b _ ↦ if b = 0 then 1 / 2 else 0), le_rfl⟩ = 1 / 2) ∧
        G.μ.map (ioRecord 0 G hG P) = G.μ.map (ioRecord 1 G hG P) := by
  intro P
  refine ⟨experiment 0 G hG P, experiment 1 G hG P, rfl, rfl,
    complete 0 G hG P, complete 1 G hG P, ?_, ?_, output_varies,
    common_law 0 1 G hG P⟩
  · intro z
    simpa only [Nat.cast_zero, zero_add] using (innovation_bill 0).2.1 z 0 0
  · intro z
    simpa only [Nat.cast_one, one_add_one_eq_two] using (innovation_bill 1).2.1 z 0 0

/-- 19.1.3: retaining a poorer controlled instrument always refines its
equivalence relation. Refinement CAN be strict: the constructed admitted
pair has identical complete input/action laws but distinct laws after a
separately declared calibrated internal common-W read is added. The
instrument reads actual native state and is not input/output data. -/
@[clause "19.1" 3]
theorem result_19_1_3 {M P R S : Type*} [MeasurableSpace R] [MeasurableSpace S]
    (rich : P → M → Measure R) (poor : P → M → Measure S) (allowed : Set P)
    (read : P → R → S)
    (retains : ∀ p ∈ allowed, ∀ x, poor p x = (rich p x).map (read p))
    {Ω : Type*} [MeasurableSpace Ω]
    (G : EquationGround Ω Unit) (hG : CompletedEquationGround G) :
    (∀ x y, ObservedQuotient.equivalent rich allowed x y →
      ObservedQuotient.equivalent poor allowed x y) ∧
    ∀ Q : PortProtocol G,
      G.μ.map (ioRecord 0 G hG Q) = G.μ.map (ioRecord 1 G hG Q) ∧
      (∀ k, (G.μ.map (richRecord k G hG Q)).map Prod.fst =
        G.μ.map (ioRecord k G hG Q)) ∧
      G.μ.map (richRecord 0 G hG Q) ≠ G.μ.map (richRecord 1 G hG Q) := by
  refine ⟨fun _ _ h ↦ ObservedQuotient.coarsening rich poor allowed read retains h,
    fun Q ↦ ⟨common_law 0 1 G hG Q, fun k ↦ richRecord_retains k G hG Q,
      richRecord_separates G hG Q⟩⟩

end
end MindFormal.CompanionSocial
