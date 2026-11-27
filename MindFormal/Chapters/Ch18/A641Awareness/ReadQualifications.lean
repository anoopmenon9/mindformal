import MindTag
import MindFormal.Equations.AdmittedMind
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.A641Awareness
noncomputable section
open Set
open scoped NNReal ENNReal
attribute [local instance] Classical.decEq Classical.propDecidable

variable {N n : ℕ} {T Λ J : Type*} [Fintype T] [Fintype Λ] [Fintype J]

/-- Physical qualification includes the unchanged action mask or the
separate attention awareness bar. An impossible read has requirement infinity. -/
def physicalQualification (f : NativeReadState n T → ℝ) (bar floor : ℝ)
    (enabled : Prop) (v : Fin n → T → ℝ) : Set ℝ≥0 :=
  {x | enabled ∧ floor ≤ (x : ℝ) ∧ bar ≤ f ⟨(x,v),x.coe_nonneg⟩}

def physicalRequirement (f : NativeReadState n T → ℝ) (bar floor : ℝ)
    (enabled : Prop) (v : Fin n → T → ℝ) : ℝ≥0∞ :=
  sInf ((fun x : ℝ≥0 ↦ (x : ℝ≥0∞)) '' physicalQualification f bar floor enabled v)

omit [Fintype T] in
theorem qualification_order {f : NativeReadState n T → ℝ} {bar floor : ℝ}
    {enabled : Prop} {v w : Fin n → T → ℝ}
    (h : ∀ x : ℝ≥0,f ⟨(x,v),x.coe_nonneg⟩ ≤ f ⟨(x,w),x.coe_nonneg⟩) :
    physicalQualification f bar floor enabled v ⊆ physicalQualification f bar floor enabled w ∧
    physicalRequirement f bar floor enabled w ≤ physicalRequirement f bar floor enabled v := by
  have hs : physicalQualification f bar floor enabled v ⊆
      physicalQualification f bar floor enabled w := by
    rintro x ⟨he,hx,hf⟩
    exact ⟨he,hx,hf.trans (h x)⟩
  exact ⟨hs,sInf_le_sInf (Set.image_mono hs)⟩

omit [Fintype T] in
theorem impossible_requirement {f : NativeReadState n T → ℝ} {bar floor : ℝ}
    {enabled : Prop} {v : Fin n → T → ℝ}
    (h : physicalQualification f bar floor enabled v=∅) :
    physicalRequirement f bar floor enabled v=⊤ := by
  simp only [physicalRequirement,h,Set.image_empty,sInf_empty]

/-- MC1's coordinate direction, uniform in all the other values. Both
set directions and extended requirements are asserted; empty sets are
handled by the same complete-lattice infimum, without a finite-threshold assumption. -/
def QualificationDirection (f : NativeReadState n T → ℝ) (bar floor : ℝ)
    (enabled : Prop) (b : Fin n) (t : T) : Prop :=
  (∀ (v : Fin n → T → ℝ) (a c : ℝ), a ≤ c →
    physicalQualification f bar floor enabled
      (Function.update v b (Function.update (v b) t a)) ⊆
      physicalQualification f bar floor enabled
        (Function.update v b (Function.update (v b) t c)) ∧
    physicalRequirement f bar floor enabled
      (Function.update v b (Function.update (v b) t c)) ≤
      physicalRequirement f bar floor enabled
        (Function.update v b (Function.update (v b) t a))) ∨
  (∀ (v : Fin n → T → ℝ) (a c : ℝ), a ≤ c →
    physicalQualification f bar floor enabled
      (Function.update v b (Function.update (v b) t c)) ⊆
      physicalQualification f bar floor enabled
        (Function.update v b (Function.update (v b) t a)) ∧
    physicalRequirement f bar floor enabled
      (Function.update v b (Function.update (v b) t a)) ≤
      physicalRequirement f bar floor enabled
        (Function.update v b (Function.update (v b) t c)))

omit [Fintype T] in
theorem read_direction {f : NativeReadState n T → ℝ} (hf : ReadValueMonotone f)
    (bar floor : ℝ) (enabled : Prop) (b : Fin n) (t : T) :
    QualificationDirection f bar floor enabled b t := by
  rcases hf b t with hm | hm
  · left
    intro v a c hac
    exact qualification_order (fun x ↦ hm x v hac)
  · right
    intro v a c hac
    exact qualification_order (fun x ↦ hm x v hac)

/-- P: the actual V read of an admitted mind, with its original action
mask and threshold. C: each signed value coordinate has exactly its
specified monotonic qualification/requirement direction, including infinity. -/
@[clause "21.11" 22]
theorem result_21_11_22_L645 (I : EquationInstance N n T Λ J)
    (hI : InstanceAdmission I) (i : Fin N) (b : Fin n) (t : T) :
    QualificationDirection I.reads.output I.reads.actionBar 0
      (I.reads.outputs i=true) b t :=
  read_direction hI.output_value_monotone _ _ _ b t

/-- The corresponding IV statement keeps the separate physical
awareness condition inside every qualification set. -/
@[clause "21.11" 23]
theorem result_21_11_23_L645 (I : EquationInstance N n T Λ J)
    (hI : InstanceAdmission I) (b : Fin n) (t : T) :
    QualificationDirection I.reads.attention I.reads.attentionBar
      I.reads.awarenessBar True b t :=
  read_direction hI.attention_value_monotone _ _ _ b t

end
end MindFormal.A641Awareness
