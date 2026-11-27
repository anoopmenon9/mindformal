import MindFormal.Tools.A695LogicPaper.ConditionalPayment
import MindFormal.Tools.SecurityGrid.Finite

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.A695LogicPaper.SecurityProgram
noncomputable section
open Set MeasureTheory
open scoped BigOperators
attribute [local instance] Classical.propDecidable Classical.decEq
variable {Ω A C : Type*} [MeasurableSpace Ω] [Fintype A] [Finite C]
  (μ : Measure Ω) [IsFiniteMeasure μ]

omit [IsFiniteMeasure μ] in
/-- A finite scored outcome is integrated on its actual measurable fibers. -/
theorem finite_outcome_integral (outcome : Ω → A)
    (hm : ∀ a,MeasurableSet {ω | outcome ω=a}) (pay : A → ℝ)
    (hi : Integrable (fun ω ↦ pay (outcome ω)) μ)
    {B : Set Ω} (hB : MeasurableSet B) :
    (∫ ω in B,pay (outcome ω) ∂μ)=∑ a,μ.real (B ∩ {ω | outcome ω=a})*pay a := by
  let cells := fun a ↦ B ∩ {ω | outcome ω=a}
  have hu : B=⋃ a,cells a := by ext ω; simp [cells]
  have hd : Pairwise (fun a b ↦ Disjoint (cells a) (cells b)) := by
    intro a b hab
    apply disjoint_left.mpr
    rintro ω ⟨_,ha⟩ ⟨_,hb⟩
    exact hab (ha.symm.trans hb)
  conv_lhs => rw [hu]
  rw [integral_iUnion_fintype (fun a ↦ hB.inter (hm a)) hd
    (fun _ ↦ hi.integrableOn)]
  apply Finset.sum_congr rfl
  intro a _
  have he : (∫ ω in cells a,pay (outcome ω) ∂μ)=∫ _ in cells a,pay a ∂μ := by
    apply setIntegral_congr_fun (hB.inter (hm a))
    intro ω hω
    exact congrArg pay hω.2
  rw [he,setIntegral_const,smul_eq_mul]

/-- Conditional independence is the printed implementation convention.
The finite identity retains its whole information event and the failure score. -/
theorem finite_private_payment [Nonempty C] (q : A → ℝ) (hq : FiniteDecision.Probability q)
    (pay : A → C → ℝ) (L U reject threshold : ℝ)
    (hpay : ∀ a b,L≤pay a b ∧ pay a b≤U)
    (hr : 0≤reject ∧ reject≤1)
    (hsecurity : ∀ b,threshold≤∑ a,q a*pay a b)
    (outcome : Ω → Option A × C)
    (hm : ∀ a,MeasurableSet {ω | outcome ω=a})
    (scored : Ω → ℝ) (hi : Integrable scored μ)
    (hs : ∀ ω,scored ω=(outcome ω).1.elim L (fun a ↦ pay a (outcome ω).2))
    {B : Set Ω} (hB : MeasurableSet B)
    (hjoint : ∀ a b,μ.real (B ∩ {ω | outcome ω=(some a,b)})=
      (1-reject)*q a*μ.real (B ∩ {ω | (outcome ω).2=b}))
    (hnone : μ.real (B ∩ {ω | (outcome ω).1=none})=reject*μ.real B) :
    (threshold-(U-L)*reject)*μ.real B≤∫ ω in B,scored ω ∂μ := by
  let _ := Fintype.ofFinite C
  let score : Option A × C → ℝ := fun z ↦ z.1.elim L (fun a ↦ pay a z.2)
  have he : scored=fun ω ↦ score (outcome ω) := funext hs
  have hex := finite_outcome_integral μ outcome hm score (he ▸ hi) hB
  rw [← he] at hex
  have hmcol : ∀ b,MeasurableSet {ω | (outcome ω).2=b} := by
    intro b
    have he : {ω | (outcome ω).2=b}=⋃ a : Option A,{ω | outcome ω=(a,b)} := by
      ext ω
      simp only [mem_ofPred_eq,mem_iUnion]
      constructor
      · intro h; exact ⟨(outcome ω).1,Prod.ext rfl h⟩
      · rintro ⟨a,ha⟩; exact congrArg Prod.snd ha
    rw [he]
    exact MeasurableSet.iUnion fun a ↦ hm (a,b)
  have hparts : (∑ b,μ.real (B ∩ {ω | (outcome ω).2=b}))=μ.real B := by
    have hu : B=⋃ b,B ∩ {ω | (outcome ω).2=b} := by ext ω; simp
    have hd : Pairwise (fun a b ↦ Disjoint
        (B ∩ {ω | (outcome ω).2=a}) (B ∩ {ω | (outcome ω).2=b})) := by
      intro a b hab
      apply disjoint_left.mpr
      rintro ω ⟨_,ha⟩ ⟨_,hb⟩
      exact hab (ha.symm.trans hb)
    conv_rhs => rw [hu]
    rw [measureReal_iUnion_fintype hd (fun b ↦ hB.inter (hmcol b))]
  have hnparts : (∑ b,μ.real (B ∩ {ω | outcome ω=(none,b)}))=reject*μ.real B := by
    have hu : B ∩ {ω | (outcome ω).1=none}=⋃ b,B ∩ {ω | outcome ω=(none,b)} := by
      ext ω
      simp only [mem_inter_iff,mem_ofPred_eq,mem_iUnion]
      constructor
      · rintro ⟨hω,hn⟩; exact ⟨(outcome ω).2,hω,Prod.ext hn rfl⟩
      · rintro ⟨b,hω,he⟩; exact ⟨hω,congrArg Prod.fst he⟩
    have hd : Pairwise (fun a b ↦ Disjoint
        (B ∩ {ω | outcome ω=(none,a)}) (B ∩ {ω | outcome ω=(none,b)})) := by
      intro a b hab
      apply disjoint_left.mpr
      rintro ω ⟨_,ha⟩ ⟨_,hb⟩
      exact hab (congrArg Prod.snd (ha.symm.trans hb))
    rw [← hnone,hu,measureReal_iUnion_fintype hd (fun b ↦ hB.inter (hm (none,b)))]
  have hex' : (∫ ω in B,scored ω ∂μ)=
      reject*μ.real B*L+(1-reject)*∑ b,μ.real (B ∩ {ω | (outcome ω).2=b})*
        (∑ a,q a*pay a b) := by
    rw [hex,Fintype.sum_prod_type,Fintype.sum_option]
    dsimp only [score,Option.elim_none,Option.elim_some]
    rw [← Finset.sum_mul,hnparts]
    congr 1
    rw [Finset.sum_comm,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b _
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    rw [hjoint]
    ring
  have hupper : threshold≤U := by
    let b : C := Classical.arbitrary C
    refine (hsecurity b).trans ?_
    calc
      (∑ a,q a*pay a b)≤∑ a,q a*U :=
        Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left (hpay a b).2 (hq.1 a)
      _ = U := by rw [← Finset.sum_mul,hq.2,one_mul]
  have hcols : threshold*μ.real B≤∑ b,μ.real (B ∩ {ω | (outcome ω).2=b})*
      (∑ a,q a*pay a b) := by
    calc
      threshold*μ.real B=∑ b,μ.real (B ∩ {ω | (outcome ω).2=b})*threshold := by
        rw [← Finset.sum_mul,hparts,mul_comm]
      _ ≤ _ := Finset.sum_le_sum fun b _ ↦
        mul_le_mul_of_nonneg_left (hsecurity b) measureReal_nonneg
  rw [hex']
  have h := mul_le_mul_of_nonneg_left hcols (sub_nonneg.mpr hr.2)
  have hu := mul_nonneg (sub_nonneg.mpr hupper) hr.1
  have hb := mul_nonneg hu (measureReal_nonneg (μ := μ) (s := B))
  nlinarith

end
end MindFormal.A695LogicPaper.SecurityProgram
