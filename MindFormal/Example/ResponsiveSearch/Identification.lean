import MindFormal.Example.ResponsiveSearch.Probability

set_option linter.style.header false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

/-! Two source-compatible responsive experiments share the complete prepared
state and prior input, while their native future verdicts or return times differ. -/
namespace MindFormal.ResponsiveSearch
noncomputable section
open Set MeasureTheory
open scoped NNReal
variable {Ω : Type*} [MeasurableSpace Ω]

/-- A concrete strictly positive source noise scale makes the joint event nonempty. -/
theorem error_small : error (1/10000) < 1/4 := by
  have h25 := Real.add_one_le_exp (25:ℝ)
  have he : (26:ℝ)^2 ≤ Real.exp 50 := by
    rw [show (50:ℝ)=25+25 by norm_num,Real.exp_add]
    nlinarith [Real.exp_pos (25:ℝ)]
  have hid : Real.exp (-50:ℝ)*Real.exp 50 = 1 := by rw [← Real.exp_add]; norm_num
  have hh : 36*Real.exp (-50:ℝ) < 1/4 := by
    nlinarith [Real.exp_pos (-50:ℝ)]
  norm_num only [error] at *
  exact (min_le_right _ _).trans_lt hh

/-- Before the origin the global input uses the origin's declared strict past. -/
theorem input_before_origin (R : PhysicalGlobalData 3 2 Unit Unit) {t : ℝ} (ht : t ≤ 0) :
    R.input t = R.input 0 := by
  unfold PhysicalGlobalData.input
  rw [Real.toNNReal_of_nonpos ht]
  simp only [max_eq_right ht,max_self]
  exact congrArg (fun H : ℝ≥0 ↦ R.read 0 (actionPast 0
    ((R.toFinite H).coupledHistory false).val)) Real.toNNReal_zero.symm

/-- The active useful and competing streams have identical complete prior data
and incompatible actual finite reach on a common positive-probability event. -/
theorem reach_not_identified (G : EquationGround Ω Coord) (hG : CompletedEquationGround G) :
    let E := fun b : Bool ↦ experiment (1/10000) (by norm_num) (1/4) (4/5) G hG
      (delayedWorld (1/10000) G (1/4) false (fun _ ↦ b) measurable_const)
    ∃ good : Set Ω, MeasurableSet good ∧ 0 < G.μ.real good ∧ ∀ ω ∈ good,
      ((E true).supportHistory ω).state 0 = ((E false).supportHistory ω).state 0 ∧
      (∀ t ≤ (0:ℝ), ((E true).supportHistory ω).input t =
        ((E false).supportHistory ω).input t) ∧
      ω ∈ hit (E true) ∧ ω ∉ hit (E false) := by
  let := G.probability
  let E := fun b : Bool ↦ experiment (1/10000) (by norm_num) (1/4) (4/5) G hG
    (delayedWorld (1/10000) G (1/4) false (fun _ ↦ b) measurable_const)
  obtain ⟨A,hA,pA,hA'⟩ := delayed_outcomes (1/10000) (by norm_num) G hG (1/4)
    ⟨le_rfl,by norm_num⟩ (fun _ ↦ true) measurable_const
  obtain ⟨B,hB,pB,hB'⟩ := delayed_outcomes (1/10000) (by norm_num) G hG (1/4)
    ⟨le_rfl,by norm_num⟩ (fun _ ↦ false) measurable_const
  have hm : 1-2*error (1/10000) ≤ G.μ.real (A ∩ B) := by
    have hca := probReal_add_probReal_compl (μ := G.μ) hA
    have hcb := probReal_add_probReal_compl (μ := G.μ) hB
    have hc := probReal_add_probReal_compl (μ := G.μ) (hA.inter hB)
    have hu := measureReal_union_le (μ := G.μ) Aᶜ Bᶜ
    rw [← compl_inter] at hu
    linarith
  refine ⟨A ∩ B,hA.inter hB,by linarith [error_small],?_⟩
  intro ω hω
  obtain ⟨_,_,_,hia,_,_,hha,_⟩ := hA' ω hω.1
  obtain ⟨_,_,_,hib,_,hmb,_,_⟩ := hB' ω hω.2
  refine ⟨?_,?_,?_,?_⟩
  · rw [actual_start,actual_start]
  · intro t ht
    rw [input_before_origin _ ht,input_before_origin _ ht]
    rw [hia 0 ⟨le_rfl,by norm_num⟩,hib 0 ⟨le_rfl,by norm_num⟩]
    norm_num
  · rw [hit_iff]
    exact ⟨1,⟨by norm_num,le_rfl⟩,by linarith [hha rfl]⟩
  · rw [hit_iff]
    rintro ⟨t,ht,hx⟩
    linarith [hmb rfl t ht]

/-- Every source delay is the exact first positive reserve return on its
native certificate. Two distinct delays therefore cannot be identified from
identical present state and past input. -/
theorem return_not_identified (G : EquationGround Ω Coord) (hG : CompletedEquationGround G)
    (d e : ℝ) (hd : d ∈ Icc (1/4:ℝ) (1/2)) (he : e ∈ Icc (1/4:ℝ) (1/2)) (hde : d ≠ e) :
    let E := fun t : ℝ ↦ experiment (1/10000) (by norm_num) (1/4) (4/5) G hG
      (delayedWorld (1/10000) G t false (fun _ ↦ true) measurable_const)
    ∃ good : Set Ω, MeasurableSet good ∧ 0 < G.μ.real good ∧ ∀ ω ∈ good,
      ((E d).supportHistory ω).state 0 = ((E e).supportHistory ω).state 0 ∧
      (∀ t ≤ (0:ℝ), ((E d).supportHistory ω).input t = ((E e).supportHistory ω).input t) ∧
      {t ∈ Icc (0:ℝ) 1 | 1/5 < ((E d).supportHistory ω).target 0 t} = Icc d 1 ∧
      {t ∈ Icc (0:ℝ) 1 | 1/5 < ((E e).supportHistory ω).target 0 t} = Icc e 1 ∧
      Icc d (1:ℝ) ≠ Icc e 1 := by
  let := G.probability
  let E := fun t : ℝ ↦ experiment (1/10000) (by norm_num) (1/4) (4/5) G hG
    (delayedWorld (1/10000) G t false (fun _ ↦ true) measurable_const)
  obtain ⟨A,hA,pA,hA'⟩ := delayed_outcomes (1/10000) (by norm_num) G hG d hd
    (fun _ ↦ true) measurable_const
  obtain ⟨B,hB,pB,hB'⟩ := delayed_outcomes (1/10000) (by norm_num) G hG e he
    (fun _ ↦ true) measurable_const
  have hm : 1-2*error (1/10000) ≤ G.μ.real (A ∩ B) := by
    have hca := probReal_add_probReal_compl (μ := G.μ) hA
    have hcb := probReal_add_probReal_compl (μ := G.μ) hB
    have hc := probReal_add_probReal_compl (μ := G.μ) (hA.inter hB)
    have hu := measureReal_union_le (μ := G.μ) Aᶜ Bᶜ
    rw [← compl_inter] at hu
    linarith
  refine ⟨A ∩ B,hA.inter hB,by linarith [error_small],?_⟩
  intro ω hω
  obtain ⟨_,_,_,hia,hra,_,_,_⟩ := hA' ω hω.1
  obtain ⟨_,_,_,hib,hrb,_,_,_⟩ := hB' ω hω.2
  refine ⟨?_,?_,?_,?_,?_⟩
  · rw [actual_start,actual_start]
  · intro t ht
    rw [input_before_origin _ ht,input_before_origin _ ht]
    rw [hia 0 ⟨le_rfl,by norm_num⟩,hib 0 ⟨le_rfl,by norm_num⟩]
    simp [not_le.mpr (show 0 < d by linarith [hd.1]),
      not_le.mpr (show 0 < e by linarith [he.1])]
  · ext t
    constructor
    · rintro ⟨ht,hx⟩; exact ⟨((hra t ht).mp hx).2,ht.2⟩
    · intro ht
      have ht' : t ∈ Icc (0:ℝ) 1 := ⟨by linarith [hd.1,ht.1],ht.2⟩
      exact ⟨ht',(hra t ht').mpr ⟨rfl,ht.1⟩⟩
  · ext t
    constructor
    · rintro ⟨ht,hx⟩; exact ⟨((hrb t ht).mp hx).2,ht.2⟩
    · intro ht
      have ht' : t ∈ Icc (0:ℝ) 1 := ⟨by linarith [he.1,ht.1],ht.2⟩
      exact ⟨ht',(hrb t ht').mpr ⟨rfl,ht.1⟩⟩
  · intro hh
    have hdmem : d ∈ Icc d (1:ℝ) := ⟨le_rfl,by linarith [hd.2]⟩
    have hemem : e ∈ Icc e (1:ℝ) := ⟨le_rfl,by linarith [he.2]⟩
    rw [hh] at hdmem
    rw [← hh] at hemem
    exact hde (le_antisymm hemem.1 hdmem.1)

end
end MindFormal.ResponsiveSearch
