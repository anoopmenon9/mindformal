import MindFormal.Example.RetellingSeparation.NativeScores
import MindFormal.Example.RetellingSeparation.CueNative
import MindFormal.Example.RetellingSeparation.SourceNative
import MindFormal.Example.RetellingSeparation.DelayContrasts
import MindFormal.Example.RetellingSeparation.JointEvent
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.RetellingSeparation
noncomputable section
open Set MeasureTheory
open scoped NNReal
attribute [local instance] Classical.decEq Classical.propDecidable

def familyUse : Fin 5 → Use := ![Use.original,Use.replacement,Use.none,Use.original,Use.none]
def familyQuery : Fin 5 → Bool := ![false,false,false,true,true]
def familyAnswer : Fin 5 → Contents := ![original,replacement,original,replacement,original]

theorem familyUse_regular (i : Fin 5) :
    familyUse i = Use.original ∨ familyUse i = Use.replacement ∨ familyUse i = Use.none := by
  fin_cases i <;> simp [familyUse]

variable {Ω : Type*} [MeasurableSpace Ω]

structure NativeOutcome (s : ℝ) (hs : 0 < s) (G : EquationGround Ω Sources)
    (hG : CompletedEquationGround G) (use : Use) (sourceQuery high : Bool) (ω : Ω) (answer :
      Contents) : Prop where
  answer_at_100 : ((((experiment s hs G hG use sourceQuery high preparation).supportHistory
    ω).native horizon false).search 1).event =
    some (100,answer)
  rating_at_200 : ((((experiment s hs G hG use sourceQuery high preparation).supportHistory
    ω).native horizon false).search 2).event =
    some (200,highOne)
  rating_at_300 : ((((experiment s hs G hG use sourceQuery high preparation).supportHistory
    ω).native horizon false).search 3).event =
    some (300,highTwo)
  scored_mean : nativeConfidenceMean s hs G hG use sourceQuery high ω = 7
  focus : ∀ t ∈ Icc (0 : ℝ) horizon,∀ i,
    ((experiment s hs G hG use sourceQuery high preparation).supportHistory ω).pulse t i = if i =
      event then 1 else 0
  event_value : ∀ t ∈ Icc (0 : ℝ) horizon,
    |((experiment s hs G hG use sourceQuery high preparation).supportHistory ω).v t event 0 ()-1|
      ≤ innovationAllowance
  margin : ∀ t ∈ Icc (0 : ℝ) horizon,
    2/5 < ((experiment s hs G hG use sourceQuery high preparation).supportHistory ω).x t event-
      ((experiment s hs G hG use sourceQuery high preparation).supportHistory ω).x t rival

variable (s : ℝ) (hs : 0 < s) (G : EquationGround Ω Sources) (hG : CompletedEquationGround G)

theorem family_answer (i : Fin 5) (ω : Ω)
    (hω : (experiment s hs G hG (familyUse i) (familyQuery i) false
      preparation).own.data.toPhysicalNoiseData.Good ω)
    (hb : ∀ t ≤ horizon, ∀ c,
      |((experiment s hs G hG (familyUse i) (familyQuery i) false preparation).supportHistory
        ω).driver t c| ≤ innovationAllowance) :
    ((((experiment s hs G hG (familyUse i) (familyQuery i) false preparation).supportHistory
      ω).native horizon false).search 1).event =
      some (100,familyAnswer i) := by
  fin_cases i
  · exact cue_original_native_answer s hs G hG false ω hω hb
  · exact cue_replacement_native_answer s hs G hG false ω hω hb
  · exact cue_none_native_answer s hs G hG false ω hω hb
  · exact source_practiced_native_answer s hs G hG false ω hω hb
  · exact source_unpracticed_native_answer s hs G hG false ω hω hb

theorem native_outcome (use : Use) (sourceQuery high : Bool) (ω : Ω)
    (hω : (experiment s hs G hG use sourceQuery high
      preparation).own.data.toPhysicalNoiseData.Good ω)
    (hb : ∀ t ≤ horizon, ∀ c,
      |((experiment s hs G hG use sourceQuery high preparation).supportHistory ω).driver t c| ≤
        innovationAllowance)
    (hu : use = Use.original ∨ use = Use.replacement ∨ use = Use.none)
    (answer : Contents)
    (he : ((((experiment s hs G hG use sourceQuery high preparation).supportHistory ω).native
      horizon false).search 1).event =
      some (100, answer)) : NativeOutcome s hs G hG use sourceQuery high ω answer := by
  have hratings := complete_native_ratings s hs G hG use sourceQuery high ω hω hb hu he
  exact ⟨he,hratings.1,hratings.2,
    (native_ratings_scored s hs G hG use sourceQuery high ω hω hb hu he).2,
    complete_native_focus s hs G hG use sourceQuery high ω hω hb hu,
    fun t ht ↦ event_value_retention s hs G hG use sourceQuery high ω hω hb t ht,
    fun t ht ↦ complete_confidence_margin s hs G hG use sourceQuery high ω hω hb hu t ht⟩

/-- One measurable event for the three old-cue runs and the two source
queries, with their actual original innovations and complete native records. -/
theorem first_family_event {failure : ℝ} (hf : 0 < failure) (hf1 : failure < 1 / 10) :
    let amp := noiseSize failure
    let hamp := noiseSize_positive hf hf1
    let E := fun i : Fin 5 ↦ experiment amp hamp G hG (familyUse i) (familyQuery i) false
      preparation
    ∃ good : Set Ω,MeasurableSet good ∧ 1-failure ≤ G.μ.real good ∧
      (∀ ω ∈ good,∀ i,
        (E i).own.data.toPhysicalNoiseData.Good ω ∧
        (∀ t ≤ horizon,∀ c,|((E i).supportHistory ω).driver t c| ≤ innovationAllowance) ∧
        NativeOutcome amp hamp G hG (familyUse i) (familyQuery i) false ω (familyAnswer i)) ∧
      (∀ ω ∈ good,
        20 < cueContrast ((E 0).supportHistory ω) delay ∧
        cueContrast ((E 1).supportHistory ω) delay < -18 ∧
        |cueContrast ((E 2).supportHistory ω) delay-2| < errorBudget/1000 ∧
        (0 < ((E 3).supportHistory ω).W delay original source-((E 3).supportHistory ω).W delay
          original otherSource ∧
          ((E 3).supportHistory ω).W delay original source-((E 3).supportHistory ω).W delay
            original otherSource < 1/100) ∧
        |(((E 4).supportHistory ω).W delay original source-((E 4).supportHistory ω).W delay
          original otherSource)-8| < errorBudget) := by
  dsimp only
  let amp := noiseSize failure
  let hamp := noiseSize_positive hf hf1
  let E := fun i : Fin 5 ↦ experiment amp hamp G hG (familyUse i) (familyQuery i) false preparation
  obtain ⟨good,hm,hp,hg⟩ := joint_run_event G hG hf hf1 familyUse familyQuery (fun _ ↦ false) (fun
    _ ↦ preparation)
  refine ⟨good,hm,hp,?_,?_⟩
  · intro ω hω i
    have hi := hg ω hω i
    exact ⟨hi.1,hi.2.1,native_outcome amp hamp G hG _ _ _ ω hi.1 hi.2.1 (familyUse_regular i)
      (familyAnswer i) (family_answer amp hamp G hG i ω hi.1 hi.2.1)⟩
  · intro ω hω
    have h0 := hg ω hω 0
    have h1 := hg ω hω 1
    have h2 := hg ω hω 2
    have h3 := hg ω hω 3
    have h4 := hg ω hω 4
    exact ⟨delay_preservation amp hamp G hG false false ω h0.1 h0.2.1,
      delay_replacement amp hamp G hG false false ω h1.1 h1.2.1,
      delay_little_change amp hamp G hG false false ω h2.1 h2.2.1,
      delay_source_contracted amp hamp G hG true false ω h3.1 h3.2.1,
      delay_source_retained amp hamp G hG true false ω h4.1 h4.2.1⟩

end
end MindFormal.RetellingSeparation
