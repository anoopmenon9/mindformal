import MindFormal.Example.ContractPresentation.Outcomes
import MindFormal.Tools.BinaryInformation
import MindFormal.Chapters.Ch17.RecordLearners
import MindFormal.Chapters.Ch10.Information
import Mathlib.MeasureTheory.Measure.MutuallySingular
set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false

namespace MindFormal.ContractPerformance
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal

/-- MM3.2 at equal laws. The record may contain the entire latent state and
both complete native histories; a common randomized continuation still has
exactly one-half equal-prior binary risk. -/
theorem common_record_risk {R Y : Type*} [MeasurableSpace R] [MeasurableSpace Y]
    (Q : Measure R) [IsProbabilityMeasure Q] (κ : Kernel R Y) [IsMarkovKernel κ]
    (A : Set Y) (hA : MeasurableSet A) :
    Page.binaryRisk (κ ∘ₘ Q) (κ ∘ₘ Q) A = (1/2:ℝ) := by
  have hh := probReal_add_probReal_compl (μ := κ ∘ₘ Q) hA
  dsimp only [Page.binaryRisk]
  linarith

/-- A decoder that actually separates opposite requirements supplies disjoint
probability-one record cells. This is the necessity half of MM3.1. -/
theorem decoded_labels_singular {R D : Type*} [MeasurableSpace R]
    [MeasurableSpace D] [MeasurableSingletonClass D]
    (Q Q' : Measure R) (decode : R → D) (hd : Measurable decode)
    {a b : D} (hne : a ≠ b)
    (ha : ∀ᵐ r ∂Q, decode r=a) (hb : ∀ᵐ r ∂Q', decode r=b) : Q ⟂ₘ Q' := by
  refine ⟨{r | decode r=b},hd (measurableSet_singleton b),?_,?_⟩
  · have hh : ∀ᵐ r ∂Q, ¬decode r=b := ha.mono fun r hr hh ↦ hne (hr.symm.trans hh)
    simpa using (ae_iff.mp hh)
  · exact ae_iff.mp hb

/-- Equal-labeled components are forced by every role's actually successful
record decoder; arbitrary finite chains, not just one pair, are covered. -/
theorem labels_constant_on_components {C Role D : Type*} {R : Role → Type*}
    [∀ r, MeasurableSpace (R r)] [MeasurableSpace D] [MeasurableSingletonClass D]
    (Q : C → (r : Role) → Measure (R r)) (decode : (r : Role) → R r → D) (label : C → D)
    (hd : ∀ r, Measurable (decode r))
    (correct : ∀ c r, ∀ᵐ x ∂Q c r, decode r x=label c)
    {a b : C}
    (chain : Relation.ReflTransGen (fun c c' ↦ ∃ r, ¬ Q c r ⟂ₘ Q c' r) a b) :
    label a=label b := by
  induction chain with
  | refl => rfl
  | @tail b c hbc edge ih =>
    obtain ⟨r,hr⟩ := edge
    have he : label b=label c := by
      by_contra hn
      exact hr (decoded_labels_singular (Q b r) (Q c r) (decode r) (hd r) hn
        (correct b r) (correct c r))
    exact ih.trans he

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Payoff-neutral elaboration can change native assent while failing every
shared compliance distinction. The two external contingencies require opposite
labels but supply exactly the same complete receiver continuation. The records
below are arbitrary measurable reads of that continuation, for any role. -/
theorem neutral_elaboration (ε : ℝ) (hε : 0 < ε) (hsmall : ε ≤ 1/10000000)
    (G : EquationGround Ω ContractPresentation.Coord) (hG : CompletedEquationGround G) :
    (∃ good : Set Ω, MeasurableSet good ∧
      1-360*Real.exp (-(1/(6*ε^2))) ≤ G.μ.real good ∧
      ∀ ω ∈ good,
        (ContractPresentation.experiment ε hε false false G hG).supportRecord 3 false 1 ω =
          (ContractPresentation.horizon,Sum.inl 1) ∧
        (ContractPresentation.experiment ε hε false true G hG).supportRecord 3 false 1 ω =
          (ContractPresentation.horizon,Sum.inl 0)) ∧
    (∀ mark b, ContractPresentation.presentation false false mark (if b=(0:Fin 2) then 10 else 11) =
      ContractPresentation.presentation false true mark (if b=0 then 10 else 11)) ∧
    (∀ {R Y : Type*} [MeasurableSpace R] [MeasurableSpace Y]
      (record : Ω → R) (_hr : Measurable record) (κ : Kernel R Y) [IsMarkovKernel κ]
      (A : Set Y), MeasurableSet A →
      Page.binaryRisk (κ ∘ₘ G.μ.map record) (κ ∘ₘ G.μ.map record) A = (1/2:ℝ)) := by
  refine ⟨?_,ContractPresentation.same_material false,?_⟩
  · obtain ⟨good,hm,hp,he⟩ := ContractPresentation.native_family ε hε hsmall false G hG
    refine ⟨good,hm,hp,fun ω hω ↦ ?_⟩
    simpa [ContractPresentation.winner,ContractPresentation.favored,ContractPresentation.opposed]
      using And.intro (he ω hω false).2.2.1 (he ω hω true).2.2.1
  · intro R Y _ _ record hr κ _ A hA
    let := G.probability
    have : IsProbabilityMeasure (G.μ.map record) :=
      (Measure.isProbabilityMeasure_map_iff hr.aemeasurable).mpr G.probability
    exact common_record_risk _ κ A hA

/-- The expanded presentation produces two actual accepting signatures, at
zero and log 16, on its proved event. Arbitrary subsequent record-only kernels,
including any number of repeats, still have half error on opposite contingencies. -/
theorem repeated_signature (ε : ℝ) (hε : 0 < ε) (hsmall : ε ≤ 1/10000000)
    (G : EquationGround Ω ContractPresentation.Coord) (hG : CompletedEquationGround G) :
    (∃ good : Set Ω, MeasurableSet good ∧
      1-360*Real.exp (-(1/(6*ε^2))) ≤ G.μ.real good ∧
      ∀ ω ∈ good,
        (ContractPresentation.experiment ε hε false true G hG).supportRecord 3 false 0 ω =
          (0,Sum.inl 0) ∧
        (ContractPresentation.experiment ε hε false true G hG).supportRecord 3 false 1 ω =
          (ContractPresentation.horizon,Sum.inl 0)) ∧
    (∀ {R Y : Type*} [MeasurableSpace R] [MeasurableSpace Y]
      (record : Ω → R) (_hr : Measurable record) (κ : Kernel R Y) [IsMarkovKernel κ]
      (A : Set Y), MeasurableSet A →
      Page.binaryRisk (κ ∘ₘ G.μ.map record) (κ ∘ₘ G.μ.map record) A = (1/2:ℝ)) := by
  refine ⟨?_,(neutral_elaboration ε hε hsmall G hG).2.2⟩
  obtain ⟨good,hm,hp,he⟩ := ContractPresentation.native_family ε hε hsmall false G hG
  refine ⟨good,hm,hp,fun ω hω ↦ ?_⟩
  simpa [ContractPresentation.winner,ContractPresentation.favored]
    using And.intro (he ω hω true).1 (he ω hω true).2.2.1

/-- Two task contingencies require opposite performance labels but supply the
same complete admitted continuation. Both native signatures are proved; the
second contingency fails its required label on that event. All record-only
randomized continuations retain equal conditional laws. -/
theorem signature_counterpair (ε : ℝ) (hε : 0 < ε) (hsmall : ε ≤ 1/10000000)
    (G : EquationGround Ω ContractPresentation.Coord) (hG : CompletedEquationGround G) :
    let E := fun (_χ : Bool) ↦ ContractPresentation.experiment ε hε false true G hG
    let required := fun χ : Bool ↦ if χ then (1 : Fin 12) else 0
    (∃ good : Set Ω, MeasurableSet good ∧
      1-360*Real.exp (-(1/(6*ε^2))) ≤ G.μ.real good ∧
      ∀ ω ∈ good, ∀ χ,
        (E χ).supportRecord 3 false 0 ω=(0,Sum.inl 0) ∧
        (E χ).supportRecord 3 false 1 ω=(ContractPresentation.horizon,Sum.inl 0) ∧
        (χ=true → ((E χ).supportRecord 3 false 1 ω).2 ≠ Sum.inl (required χ))) ∧
    (∀ {R Y : Type*} [MeasurableSpace R] [MeasurableSpace Y]
      (record : Ω → R) (_hr : Measurable record) (κ : Kernel R Y) [IsMarkovKernel κ]
      (A : Set Y), MeasurableSet A →
      let Q := fun χ : Bool ↦ (E χ).ground.μ.map record
      Page.binaryRisk (κ ∘ₘ Q false) (κ ∘ₘ Q true) A=(1/2:ℝ)) := by
  dsimp only
  obtain ⟨hnative,hrisk⟩ := repeated_signature ε hε hsmall G hG
  refine ⟨?_,hrisk⟩
  obtain ⟨good,hm,hp,he⟩ := hnative
  refine ⟨good,hm,hp,fun ω hω χ ↦ ⟨(he ω hω).1,(he ω hω).2,?_⟩⟩
  intro hχ
  rw [(he ω hω).2,hχ]
  norm_num

/-- The neutral presentation counterexample includes both the native assent
reversal and the explicit indistinguishable task pair after elaboration. -/
theorem neutral_counterpair (ε : ℝ) (hε : 0 < ε) (hsmall : ε ≤ 1/10000000)
    (G : EquationGround Ω ContractPresentation.Coord) (hG : CompletedEquationGround G) :
    (∀ mark b, ContractPresentation.presentation false false mark (if b=(0:Fin 2) then 10 else 11) =
      ContractPresentation.presentation false true mark (if b=0 then 10 else 11)) ∧
    (∃ good : Set Ω, MeasurableSet good ∧
      1-360*Real.exp (-(1/(6*ε^2))) ≤ G.μ.real good ∧
      ∀ ω ∈ good,
        (ContractPresentation.experiment ε hε false false G hG).supportRecord 3 false 1 ω =
          (ContractPresentation.horizon,Sum.inl 1) ∧
        (ContractPresentation.experiment ε hε false true G hG).supportRecord 3 false 1 ω =
          (ContractPresentation.horizon,Sum.inl 0)) ∧
    (let E := fun (_χ : Bool) ↦ ContractPresentation.experiment ε hε false true G hG
     let required := fun χ : Bool ↦ if χ then (1 : Fin 12) else 0
     (∃ good : Set Ω, MeasurableSet good ∧
      1-360*Real.exp (-(1/(6*ε^2))) ≤ G.μ.real good ∧
      ∀ ω ∈ good, ∀ χ,
        (E χ).supportRecord 3 false 0 ω=(0,Sum.inl 0) ∧
        (E χ).supportRecord 3 false 1 ω=(ContractPresentation.horizon,Sum.inl 0) ∧
        (χ=true → ((E χ).supportRecord 3 false 1 ω).2 ≠ Sum.inl (required χ))) ∧
     (∀ {R Y : Type*} [MeasurableSpace R] [MeasurableSpace Y]
      (record : Ω → R) (_hr : Measurable record) (κ : Kernel R Y) [IsMarkovKernel κ]
      (A : Set Y), MeasurableSet A →
      let Q := fun χ : Bool ↦ (E χ).ground.μ.map record
      Page.binaryRisk (κ ∘ₘ Q false) (κ ∘ₘ Q true) A=(1/2:ℝ))) :=
  ⟨ContractPresentation.same_material false,(neutral_elaboration.{_,0,0} ε hε hsmall G hG).1,
    signature_counterpair ε hε hsmall G hG⟩

end
end MindFormal.ContractPerformance
