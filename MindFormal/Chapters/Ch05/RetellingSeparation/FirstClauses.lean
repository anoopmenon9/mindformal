import MindFormal.Example.RetellingSeparation.SourceScores
import MindFormal.Chapters.Ch05.RetellingClauses
import MindFormal.Chapters.Ch05.OwnNoiseToolkit.NativeDetailClauses
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
namespace MindFormal.RetellingSeparation
noncomputable section
open Set MeasureTheory
open scoped NNReal
variable {Ω : Type*} [MeasurableSpace Ω]

/-- One completely admitted fifteen-content preparation, all original
innovations, and five actual native continuations through both ratings. -/
structure FamilyCertificate (s : ℝ) (hs : 0 < s) (G : EquationGround Ω Sources)
    (hG : CompletedEquationGround G) (failure : ℝ) (good : Set Ω) : Prop where
  measurable : MeasurableSet good
  probability : 1-failure ≤ G.μ.real good
  runs : ∀ ω ∈ good,∀ i : Fin 5,
    (experiment s hs G hG (familyUse i) (familyQuery i) false
      preparation).own.data.toPhysicalNoiseData.Good ω ∧
    (∀ t ≤ horizon,∀ c,
      |((experiment s hs G hG (familyUse i) (familyQuery i) false preparation).supportHistory
        ω).driver t c| ≤
        innovationAllowance) ∧
    NativeOutcome s hs G hG (familyUse i) (familyQuery i) false ω (familyAnswer i)
  preservation : ∀ ω ∈ good,
    20 < cueContrast ((experiment s hs G hG .original false false preparation).supportHistory ω)
      delay
  replacement : ∀ ω ∈ good,
    cueContrast ((experiment s hs G hG .replacement false false preparation).supportHistory ω)
      delay < -18
  little_change : ∀ ω ∈ good,
    |cueContrast ((experiment s hs G hG .none false false preparation).supportHistory ω) delay-2|
      < errorBudget/1000
  source_contraction : ∀ ω ∈ good,
    let R := (experiment s hs G hG .original true false preparation).supportHistory ω
    0 < R.W delay original source-R.W delay original otherSource ∧
      R.W delay original source-R.W delay original otherSource < 1/100
  source_retention : ∀ ω ∈ good,
    let R := (experiment s hs G hG .none true false preparation).supportHistory ω
    |(R.W delay original source-R.W delay original otherSource)-8| < errorBudget

theorem family_certificate (G : EquationGround Ω Sources) (hG : CompletedEquationGround G)
    {failure : ℝ} (hf : 0 < failure) (hf1 : failure < 1 / 10) :
    ∃ good,FamilyCertificate (noiseSize failure) (noiseSize_positive hf hf1) G hG failure good := by
  obtain ⟨good,hm,hp,hr,hh⟩ := first_family_event G hG hf hf1
  exact ⟨good,hm,hp,hr,fun ω hω ↦ (hh ω hω).1,fun ω hω ↦ (hh ω hω).2.1,
    fun ω hω ↦ (hh ω hω).2.2.1,fun ω hω ↦ (hh ω hω).2.2.2.1,
    fun ω hω ↦ (hh ω hω).2.2.2.2⟩

def PreservationWitness (G : EquationGround Ω Sources) (hG : CompletedEquationGround G)
    (failure : ℝ) : Prop :=
  ∃ (s : ℝ) (hs : 0 < s),InstanceAdmission (mind s) ∧
    ∃ good,FamilyCertificate s hs G hG failure good

theorem preservation_witness (G : EquationGround Ω Sources) (hG : CompletedEquationGround G)
    {failure : ℝ} (hf : 0 < failure) (hf1 : failure < 1 / 10) : PreservationWitness G hG failure :=
  ⟨noiseSize failure,noiseSize_positive hf hf1,admission (noiseSize_positive hf hf1),
    family_certificate G hG hf hf1⟩

def SourceWitness (G : EquationGround Ω Sources) (hG : CompletedEquationGround G)
    (failure : ℝ) : Prop :=
  ∃ (s : ℝ) (hs : 0 < s),InstanceAdmission (mind s) ∧
    ∃ good,FamilyCertificate s hs G hG failure good ∧
      (∀ ω ∈ good,7 < receiverClock s hs G hG .original true false ω original delay) ∧
      (1-2*failure ≤
        (∫ ω,nativeConsistency s hs G hG .none true false ω ∂G.μ)-
        (∫ ω,nativeConsistency s hs G hG .original true false ω ∂G.μ)) ∧
      (|(∫ ω,nativeConfidenceMean s hs G hG .original true false ω ∂G.μ)-7| ≤ 6*failure) ∧
      (|(∫ ω,nativeConfidenceMean s hs G hG .none true false ω ∂G.μ)-7| ≤ 6*failure) ∧
      |(∫ ω,nativeConfidenceMean s hs G hG .none true false ω ∂G.μ)-
        (∫ ω,nativeConfidenceMean s hs G hG .original true false ω ∂G.μ)| ≤ 12*failure

theorem source_witness (G : EquationGround Ω Sources) (hG : CompletedEquationGround G)
    {failure : ℝ} (hf : 0 < failure) (hf1 : failure < 1 / 10) : SourceWitness G hG failure := by
  let s := noiseSize failure
  let hs := noiseSize_positive hf hf1
  obtain ⟨good,hg⟩ := family_certificate G hG hf hf1
  have hscore := source_score_separation s hs G hG hg.measurable hg.probability (by
    intro ω hω
    exact ⟨(hg.runs ω hω 3).2.2,(hg.runs ω hω 4).2.2⟩)
  refine ⟨s,hs,admission hs,good,hg,?_,hscore⟩
  intro ω hω
  have hrun := hg.runs ω hω 3
  exact (delay_used_clock s hs G hG .original true false ω hrun.1 hrun.2.1 original (Or.inl
    ⟨rfl,rfl⟩)).1
end
end MindFormal.RetellingSeparation
