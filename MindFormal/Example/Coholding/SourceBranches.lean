import MindFormal.Example.Coholding.SourceBounds
set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false

/-! L85: prove the full-pool activity branches used by the finite
remainder calculation, uniformly in all allowed native focus vectors. -/
namespace MindFormal.CoholdingSource
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators

theorem raw_input_ge_input (joint : Bool) {ε t : ℝ}
    (hε : ε ∈ Icc (0 : ℝ) (1/1000000))
    (ht : t ∈ Icc (0 : ℝ) (1/25000))
    (q : Fin 3 → ℝ) (hq : ∀ i, q i ∈ Icc (0 : ℝ) 1) (i : Fin 3) :
    sourceInput joint ε i ≤ rawReferenceInput joint ε t q i := by
  have hh : 0 ≤ ∑ j, mindRelation (approximate joint ε t) i j*
      mindActivity (approximate joint ε t) j :=
    Finset.sum_nonneg fun j _ ↦ mul_nonneg
      (coordinate_bounds joint hε ht (.inl (i,j))).1
      (coordinate_bounds joint hε ht (.inr (.inl j))).1
  unfold rawReferenceInput sourceDrive
  linarith [mul_nonneg (sq_nonneg ε) (hq i).1]

theorem associate_self_bound {ε t : ℝ}
    (hε : ε ∈ Icc (0 : ℝ) (1/1000000))
    (ht : t ∈ Icc (0 : ℝ) (1/25000)) :
    9/100 ≤ mindRelation (approximate true ε t) 2 2 := by
  have hc := reference_enclosure_check true (.inl (2,2))
  have hr := (RExpr.bound_sound referenceBox (physicalE true (.inl (2,2))) hc.1).1 _
    (reference_in_box hε ht)
  rw [eval_physicalE] at hr
  have hh : ((9/100 : ℚ) : ℝ) ≤
      (((physicalE true (.inl (2,2))).bound referenceBox).lo : ℝ) := by
    exact_mod_cast associate_enclosure_check
  norm_num at hh
  exact hh.trans hr.1

theorem joint_associate_input_bound {ε t : ℝ}
    (hε : ε ∈ Icc (0 : ℝ) (1/1000000))
    (ht : t ∈ Icc (0 : ℝ) (1/25000))
    (q : Fin 3 → ℝ) (hq : ∀ i, q i ∈ Icc (0 : ℝ) 1) :
    81/10000 ≤ rawReferenceInput true ε t q 2 := by
  have hh := Finset.single_le_sum
    (fun j (_ : j ∈ Finset.univ) ↦ mul_nonneg
      (coordinate_bounds true hε ht (.inl (2,j))).1
      (coordinate_bounds true hε ht (.inr (.inl j))).1)
    (Finset.mem_univ (2 : Fin 3))
  have hw := associate_self_bound hε ht
  have hx := held_activity_bounds true hε ht 2 (Or.inl rfl)
  have hm := mul_le_mul hw hx.1 (by norm_num : (0 : ℝ) ≤ 9/100)
    (coordinate_bounds true hε ht (.inl (2,2))).1
  have hu : 0 ≤ sourceDrive true ε q 2 :=
    add_nonneg (input_bounds true hε 2).1 (mul_nonneg (sq_nonneg ε) (hq 2).1)
  change mindRelation (approximate true ε t) 2 2*mindActivity (approximate true ε t) 2 ≤
    ∑ j, mindRelation (approximate true ε t) 2 j*mindActivity (approximate true ε t) j at hh
  unfold rawReferenceInput
  norm_num at hm
  linarith

theorem active_branch (joint : Bool) {ε t : ℝ}
    (hε : ε ∈ Icc (0 : ℝ) (1/1000000))
    (ht : t ∈ Icc (0 : ℝ) (1/25000))
    (q : Fin 3 → ℝ) (hq : ∀ i, q i ∈ Icc (0 : ℝ) 1) (i : Fin 3)
    (hi : joint = true ∨ i = 0) :
    0 ≤ rawReferenceInput joint ε t q i/referencePool joint ε t q-ε/6 := by
  have hp := pool_bounds joint hε ht q hq
  have hpp : 0 < referencePool joint ε t q := by linarith [hp.1]
  apply sub_nonneg.mpr
  apply (le_div_iff₀ hpp).mpr
  have he0 := hε.1
  have he1 := hε.2
  by_cases hi2 : i = 2
  · subst i
    have hj : joint = true := hi.resolve_right (by decide)
    subst joint
    have hh := joint_associate_input_bound hε ht q hq
    nlinarith [mul_le_mul_of_nonneg_left hp.2 (div_nonneg he0 (by norm_num : (0 : ℝ) ≤ 6))]
  · have hs : ε-ε^2 ≤ sourceInput joint ε i := by
      fin_cases i <;> cases joint <;> simp_all [sourceInput]
    have hh := hs.trans (raw_input_ge_input joint hε ht q hq i)
    nlinarith [mul_nonneg he0 (sub_nonneg.mpr he1),
      mul_le_mul_of_nonneg_left hp.2 (div_nonneg he0 (by norm_num : (0 : ℝ) ≤ 6))]

theorem single_inactive_inputs (ε t : ℝ) (q : Fin 3 → ℝ) :
    rawReferenceInput false ε t q 1 = ε^2*q 1 ∧
    rawReferenceInput false ε t q 2 =
      ε^2*q 2+ε*(1-t/200)*mindActivity (approximate false ε t) 0 := by
  constructor <;>
    norm_num [rawReferenceInput,sourceDrive,sourceInput,mindRelation,mindActivity,
      approximate,coefficient0,coefficient1,coefficient2,reval,Fin.sum_univ_succ]
  all_goals ring_nf
  all_goals simp

theorem inactive_branch {ε t : ℝ}
    (hε : ε ∈ Icc (0 : ℝ) (1/1000000))
    (ht : t ∈ Icc (0 : ℝ) (1/25000))
    (q : Fin 3 → ℝ) (hq : ∀ i, q i ∈ Icc (0 : ℝ) 1) (i : Fin 3) (hi : i ≠ 0) :
    rawReferenceInput false ε t q i/referencePool false ε t q-ε/6 ≤ 0 := by
  have hp := pool_bounds false hε ht q hq
  have hr := raw_input_nonnegative false hε ht q hq i
  have hdiv := div_le_self hr hp.1
  have hx := held_activity_bounds false hε ht 0 (Or.inr rfl)
  have he0 := hε.1
  have he1 := hε.2
  have ht0 := ht.1
  have ht1 := ht.2
  have hs : rawReferenceInput false ε t q i ≤ ε/6 := by
    fin_cases i
    · exact False.elim (hi rfl)
    · change rawReferenceInput false ε t q 1 ≤ ε/6
      rw [(single_inactive_inputs ε t q).1]
      nlinarith [mul_le_mul_of_nonneg_left (hq 1).2 (sq_nonneg ε),
        mul_nonneg he0 (sub_nonneg.mpr he1)]
    · change rawReferenceInput false ε t q 2 ≤ ε/6
      rw [(single_inactive_inputs ε t q).2]
      have hfac : 0 ≤ ε*(1-t/200) ∧ ε*(1-t/200) ≤ ε := by
        constructor
        · apply mul_nonneg he0; linarith
        · nlinarith [mul_nonneg he0 ht0]
      have hh := mul_le_mul hfac.2 hx.2
        (coordinate_bounds false hε ht (.inr (.inl 0))).1 he0
      nlinarith [mul_le_mul_of_nonneg_left (hq 2).2 (sq_nonneg ε),
        mul_nonneg he0 (sub_nonneg.mpr he1)]
  linarith

end
end MindFormal.CoholdingSource
