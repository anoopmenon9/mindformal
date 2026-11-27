import MindFormal.Example.Coholding.SourceTargetData
set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false

/-! L85: exact polynomial checks and quantified errors for the printed
target, link and full cutoff. No pool term is frozen or omitted. -/
namespace MindFormal.CoholdingSource
noncomputable section
open Set MeasureTheory RExpr
open scoped BigOperators NNReal

def sourceFocus : Fin 3 → ℝ := ![1,0,0]

theorem source_focus_bounds (i : Fin 3) : sourceFocus i ∈ Icc (0 : ℝ) 1 := by
  fin_cases i <;> norm_num [sourceFocus]

theorem source_focus_eq : sourceFocus = heldMode (some 0) := by
  funext i
  fin_cases i <;> norm_num [sourceFocus,heldMode]

def referenceJ (ε t : ℝ) : ℝ := rawReferenceInput false ε t sourceFocus 0
def referenceR (ε t : ℝ) : ℝ :=
  1+rawReferenceInput false ε t sourceFocus 1+rawReferenceInput false ε t sourceFocus 2
def referenceY (ε t : ℝ) : ℝ := mindActivity (approximate true ε t) 1
def referenceLink (ε t : ℝ) : ℝ := mindRelation (approximate true ε t) 0 1
def referenceU (ε t : ℝ) : ℝ :=
  rawReferenceInput true ε t sourceFocus 0-referenceJ ε t-referenceY ε t*referenceLink ε t
def referenceL (ε t : ℝ) : ℝ :=
  rawReferenceInput true ε t sourceFocus 1+rawReferenceInput true ε t sourceFocus 2-
    rawReferenceInput false ε t sourceFocus 1-rawReferenceInput false ε t sourceFocus 2
def referenceCutoff (ε t : ℝ) : ℝ :=
  (referenceJ ε t*referenceL ε t/referenceR ε t-referenceU ε t)/referenceY ε t
def referenceTargetDifference (ε t : ℝ) : ℝ :=
  rawReferenceInput true ε t sourceFocus 0/referencePool true ε t sourceFocus-
    rawReferenceInput false ε t sourceFocus 0/referencePool false ε t sourceFocus

set_option maxHeartbeats 4000000 in
-- Three complete two-arm products expand to rational polynomials of degree nine.
/-- Checking the three complete-pool numerators, not decimal samples. -/
theorem printed_target_factorization (k : Fin 3) (ε : ℝ) :
    rawReferenceInput true ε (ε*comparisonScale k) sourceFocus 0*
        referencePool false ε (ε*comparisonScale k) sourceFocus-
      rawReferenceInput false ε (ε*comparisonScale k) sourceFocus 0*
        referencePool true ε (ε*comparisonScale k) sourceFocus-
      ε*(targetLeading k : ℝ)*referencePool true ε (ε*comparisonScale k) sourceFocus*
        referencePool false ε (ε*comparisonScale k) sourceFocus =
      ε^2*reval (targetRemainder k) ε := by
  fin_cases k <;>
    norm_num [comparisonScale,targetLeading,targetRemainder,target0Remainder,target15Remainder,
      target40Remainder,rawReferenceInput,referencePool,sourceDrive,sourceInput,sourceFocus,
      mindActivity,mindRelation,approximate,coefficient0,coefficient1,coefficient2,reval,
      Fin.sum_univ_succ] <;> ring

set_option maxHeartbeats 4000000 in
-- The cutoff includes both full pools and the changing direct-link contribution.
theorem printed_cutoff_factorization (ε : ℝ) :
    referenceJ ε (15*ε)*referenceL ε (15*ε)-referenceU ε (15*ε)*referenceR ε (15*ε)-
      ε*(103/4000)*referenceR ε (15*ε)*referenceY ε (15*ε) =
      ε^2*reval cutoff15Remainder ε := by
  norm_num [referenceJ,referenceL,referenceU,referenceR,referenceY,referenceLink,rawReferenceInput,
    sourceDrive,sourceInput,sourceFocus,mindActivity,mindRelation,approximate,
    coefficient0,coefficient1,coefficient2,reval,Fin.sum_univ_succ,cutoff15Remainder]
  ring

theorem printed_link_factorization (ε : ℝ) :
    referenceLink ε (15*ε)-(3/40)*ε = ε^2*reval link15Remainder ε := by
  norm_num [referenceLink,mindRelation,approximate,coefficient0,coefficient1,coefficient2,
    reval,link15Remainder]
  ring

theorem printed_poly_bound (cs : List ℚ) (hc : pabs cs (1/1000000) ≤ 1000000)
    {ε : ℝ} (hε : ε ∈ Icc (0 : ℝ) (1/1000000)) :
    |reval cs ε| ≤ 1000000 := by
  have he : |ε| ≤ ((1/1000000 : ℚ) : ℝ) := by
    rw [abs_of_nonneg hε.1]
    norm_num
    exact hε.2
  have hb := abs_reval_le cs (by norm_num : (0 : ℚ) ≤ 1/1000000) he
  have hh : (pabs cs (1/1000000) : ℝ) ≤ 1000000 := by exact_mod_cast hc
  exact hb.trans hh

theorem scaled_time_box {ε : ℝ} (hε : ε ∈ Icc (0 : ℝ) (1/1000000)) (k : Fin 3) :
    ε*(comparisonScale k : ℝ) ∈ Icc (0 : ℝ) (1/25000) := by
  fin_cases k <;> norm_num [comparisonScale] <;> constructor <;> nlinarith [hε.1,hε.2]

/-- The target difference has its source leading term with a uniform,
explicit O(epsilon squared) remainder at 0, 15 epsilon and 40 epsilon. -/
theorem printed_target_bound (k : Fin 3) {ε : ℝ}
    (hε : ε ∈ Icc (0 : ℝ) (1/1000000)) :
    |referenceTargetDifference ε (ε*comparisonScale k)-ε*(targetLeading k : ℝ)| ≤
      1000000*ε^2 := by
  have ht := scaled_time_box hε k
  have hj := (pool_bounds true hε ht sourceFocus source_focus_bounds).1
  have hs := (pool_bounds false hε ht sourceFocus source_focus_bounds).1
  have hp : 1 ≤ referencePool true ε (ε*comparisonScale k) sourceFocus*
      referencePool false ε (ε*comparisonScale k) sourceFocus := by nlinarith
  have hid : referenceTargetDifference ε (ε*comparisonScale k)-ε*(targetLeading k : ℝ) =
      (ε^2*reval (targetRemainder k) ε)/
        (referencePool true ε (ε*comparisonScale k) sourceFocus*
          referencePool false ε (ε*comparisonScale k) sourceFocus) := by
    rw [←printed_target_factorization]
    unfold referenceTargetDifference
    field_simp [show referencePool true ε (ε*comparisonScale k) sourceFocus ≠ 0 by linarith,
      show referencePool false ε (ε*comparisonScale k) sourceFocus ≠ 0 by linarith]
  rw [hid,abs_div,abs_of_nonneg (by linarith : 0 ≤ referencePool true ε (ε*comparisonScale k) sourceFocus*
      referencePool false ε (ε*comparisonScale k) sourceFocus)]
  apply (div_le_self (abs_nonneg _) hp).trans
  rw [abs_mul,abs_of_nonneg (sq_nonneg ε)]
  nlinarith [mul_le_mul_of_nonneg_left
    (printed_poly_bound _ (printed_remainder_check.1 k) hε) (sq_nonneg ε)]

theorem printed_cutoff_denominator {ε : ℝ}
    (hε : ε ∈ Icc (0 : ℝ) (1/1000000)) :
    9/100 ≤ referenceR ε (15*ε)*referenceY ε (15*ε) := by
  have ht : 15*ε ∈ Icc (0 : ℝ) (1/25000) := by
    constructor <;> nlinarith [hε.1,hε.2]
  have h1 := raw_input_nonnegative false hε ht sourceFocus source_focus_bounds 1
  have h2 := raw_input_nonnegative false hε ht sourceFocus source_focus_bounds 2
  have hy := (held_activity_bounds true hε ht 1 (Or.inl rfl)).1
  have hr : 1 ≤ referenceR ε (15*ε) := by unfold referenceR; linarith
  change 9/100 ≤ referenceY ε (15*ε) at hy
  exact (by norm_num : (9/100 : ℝ) = 1*(9/100)).trans_le
    (mul_le_mul hr hy (by norm_num) (by linarith))

theorem printed_cutoff_bound {ε : ℝ}
    (hε : ε ∈ Icc (0 : ℝ) (1/1000000)) :
    |referenceCutoff ε (15*ε)-(103/4000)*ε| ≤ 100000000*ε^2 := by
  have hp := printed_cutoff_denominator hε
  have hr : referenceR ε (15*ε) ≠ 0 := by
    intro hr
    rw [hr,zero_mul] at hp
    norm_num at hp
  have hy : referenceY ε (15*ε) ≠ 0 := by
    intro hy
    rw [hy,mul_zero] at hp
    norm_num at hp
  have hid : referenceCutoff ε (15*ε)-(103/4000)*ε =
      (ε^2*reval cutoff15Remainder ε)/(referenceR ε (15*ε)*referenceY ε (15*ε)) := by
    rw [←printed_cutoff_factorization]
    unfold referenceCutoff
    field_simp [hr,hy]
  rw [hid,abs_div,abs_of_nonneg (by linarith : 0 ≤ referenceR ε (15*ε)*referenceY ε (15*ε))]
  apply (div_le_iff₀ (by linarith : 0 < referenceR ε (15*ε)*referenceY ε (15*ε))).mpr
  rw [abs_mul,abs_of_nonneg (sq_nonneg ε)]
  have hb := printed_poly_bound _ printed_remainder_check.2.1 hε
  nlinarith [mul_le_mul_of_nonneg_left hb (sq_nonneg ε),
    mul_le_mul_of_nonneg_left hp (show 0 ≤ 100000000*ε^2 by positivity)]

theorem printed_link_bound {ε : ℝ}
    (hε : ε ∈ Icc (0 : ℝ) (1/1000000)) :
    |referenceLink ε (15*ε)-(3/40)*ε| ≤ 1000000*ε^2 := by
  rw [printed_link_factorization,abs_mul,abs_of_nonneg (sq_nonneg ε)]
  nlinarith [mul_le_mul_of_nonneg_left
    (printed_poly_bound _ printed_remainder_check.2.2.1 hε) (sq_nonneg ε)]

end
end MindFormal.CoholdingSource
