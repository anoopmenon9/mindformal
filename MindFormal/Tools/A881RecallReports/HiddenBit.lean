import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Probability.Independence.Basic

set_option linter.style.header false
set_option linter.style.longLine false

namespace MindFormal.A881RecallReports
noncomputable section
open Set MeasureTheory ProbabilityTheory

instance : MeasurableSpace (Option Bool) := ⊤
instance : DiscreteMeasurableSpace (Option Bool) := ⟨fun _ ↦ trivial⟩

def fairDetail : Measure Bool := bernoulliMeasure true false ⟨1 / 2, by norm_num⟩

instance : IsProbabilityMeasure fairDetail := by
  unfold fairDetail
  infer_instance

theorem fairDetail_singleton (z : Bool) : fairDetail.real {z} = 1 / 2 := by
  cases z <;> norm_num [fairDetail, bernoulliMeasure_real_apply]

/-- The bit is added to the ENTIRE original sample, rather than to a
finite observation or to a supplied posterior. -/
def hiddenLaw {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) : Measure (Ω × Bool) :=
  μ.prod fairDetail

instance {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (hiddenLaw μ) := by unfold hiddenLaw; infer_instance

theorem hidden_independent {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] : IndepFun (Prod.fst : Ω × Bool → Ω) Prod.snd (hiddenLaw μ) :=
  indepFun_prod measurable_id measurable_id

/-- All report branches are retained: `none` means the literal record
does not supply either declared answer. Conditioning on a positive binary
report yields chance accuracy, without a posterior premise. -/
theorem hidden_binary_accuracy {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (answer : Ω → Option Bool) (ha : Measurable answer) :
    (hiddenLaw μ).real {p | answer p.1 = some p.2} =
      (hiddenLaw μ).real {p | answer p.1 ≠ none} / 2 ∧
    (0 < μ.real {ω | answer ω ≠ none} →
      (hiddenLaw μ).real {p | answer p.1 = some p.2} /
        (hiddenLaw μ).real {p | answer p.1 ≠ none} = 1 / 2) := by
  let D : Set Ω := {ω | answer ω = some false}
  let E : Set Ω := {ω | answer ω = some true}
  have hD : MeasurableSet D := ha (measurableSet_singleton _)
  have hE : MeasurableSet E := ha (measurableSet_singleton _)
  have hde : Disjoint D E := by
    rw [disjoint_left]
    intro ω hd he
    simp only [D, E, mem_ofPred_eq] at hd he
    simp [hd] at he
  have hbinary : {ω | answer ω ≠ none} = D ∪ E := by
    ext ω
    cases h : answer ω with
    | none => simp [D, E, h]
    | some z => cases z <;> simp [D, E, h]
  have hcorrect : {p : Ω × Bool | answer p.1 = some p.2} =
      (D ×ˢ {false}) ∪ (E ×ˢ {true}) := by
    ext ⟨ω, z⟩
    cases z <;> simp [D, E]
  have hdisjoint : Disjoint (D ×ˢ ({false} : Set Bool)) (E ×ˢ ({true} : Set Bool)) :=
    disjoint_prod.mpr (Or.inl hde)
  have htotal : (hiddenLaw μ).real {p | answer p.1 ≠ none} = μ.real {ω | answer ω ≠ none} := by
    rw [show {p : Ω × Bool | answer p.1 ≠ none} = {ω | answer ω ≠ none} ×ˢ univ by
      ext p; simp]
    change (μ.prod fairDetail).real ({ω | answer ω ≠ none} ×ˢ univ) = _
    rw [measureReal_prod_prod, probReal_univ, mul_one]
  have hhalf : (hiddenLaw μ).real {p | answer p.1 = some p.2} =
      (hiddenLaw μ).real {p | answer p.1 ≠ none} / 2 := by
    rw [hcorrect, measureReal_union hdisjoint ((hE.prod (measurableSet_singleton _))),
      htotal, hbinary, measureReal_union hde hE]
    change (μ.prod fairDetail).real (D ×ˢ {false}) + (μ.prod fairDetail).real (E ×ˢ {true}) = _
    rw [measureReal_prod_prod, measureReal_prod_prod, fairDetail_singleton, fairDetail_singleton]
    ring
  refine ⟨hhalf, fun hpos ↦ ?_⟩
  rw [hhalf, htotal]
  field_simp [hpos.ne']

end
end MindFormal.A881RecallReports
