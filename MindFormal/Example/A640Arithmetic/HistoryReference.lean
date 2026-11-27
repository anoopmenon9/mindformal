import MindFormal.Example.A640Arithmetic.HistoryQueryFields
import MindFormal.Run.A640Arithmetic.Activity

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A640Arithmetic.History
noncomputable section
open Set MeasureTheory TaskPreparations
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

/-- The printed checking solution with the physically prepared z start.
No other reference coordinate or target is changed by this decaying term. -/
def queryReference (t : ℝ) (i : Fin 8) : ℝ :=
  checkingRef (3/2) (1/10) t i+(if i=5 then (17/25)*Real.exp (-t) else 0)

theorem query_reference_start : queryReference 0=preparationActivity := by
  funext i
  fin_cases i <;> norm_num [queryReference,preparationActivity,checkingRef,H,J,K]

theorem query_reference_continuous : Continuous queryReference := by
  apply continuous_pi
  intro i
  have hf : Continuous (fun t : ℝ ↦ checkingRef (3/2) (1/10) t i) := by
    simpa only [Function.comp_def] using
      (continuous_apply i).comp (checking_reference_continuous (3/2) (1/10)).1
  by_cases hi : i=5
  · subst i
    simp only [queryReference,ite_true]
    convert hf.add
      ((continuous_const : Continuous (fun _ : ℝ ↦ (17/25:ℝ))).mul
        (Real.continuous_exp.comp continuous_neg)) using 1
    funext r
    rfl
  · simpa only [queryReference,hi,ite_false,add_zero] using
      hf

theorem query_reference_deriv (t : ℝ) (i : Fin 8) :
    HasDerivAt (fun r ↦ queryReference r i)
      (checkingTarget (3/2) (1/10) t i-queryReference t i) t := by
  by_cases hi : i=5
  · subst i
    have hh := (checking_deriv (3/2) (1/10) t (5:Fin 8)).add
      ((((hasDerivAt_id t).neg.exp).const_mul (17/25)))
    convert hh using 1
    · funext r
      simp only [queryReference,ite_true,Pi.add_apply,Pi.neg_apply,id_eq]
    · simp only [queryReference,ite_true,Pi.neg_apply,id_eq]
      ring
  · simpa only [queryReference,hi,ite_false,add_zero] using checking_deriv (3/2) (1/10) t i

theorem query_reference_conv (i : Fin 8) (t : ℝ) (ht : 0 ≤ t) :
    queryReference t i=expConv 1 (queryReference 0 i) (fun r ↦ checkingTarget (3/2) (1/10) r i) t :=
  reference_convolution _ _ ((continuous_apply i).comp (checking_reference_continuous (3/2) (1/10)).2)
    (fun r ↦ query_reference_deriv r i) ht

theorem query_reference_raw (t : ℝ) (i : Fin 8) :
    queryRaw true (queryReference t) i=checkingRaw (3/2) (1/10) t i := by
  unfold queryRaw
  rw [post_trained]
  have he : ∑ j,(checkingLinks (3/2) i j : ℝ)*queryReference t j=
      ∑ j,(checkingLinks (3/2) i j : ℝ)*checkingRef (3/2) (1/10) t j := by
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : j=5
    · subst j
      fin_cases i <;> norm_num [checkingLinks]
    · simp only [queryReference,hj,ite_false,add_zero]
  rw [he]
  simpa only [Rat.cast_div,Rat.cast_ofNat] using checking_raw (3/2) (1/10) t i

theorem query_reference_branch {t : ℝ} (ht : 0 ≤ t) (i : Fin 8) :
    (checkingCoreInput (1/10) i=0 ∧ ∀ j,(checkingLinks (3/2) i j : ℝ)=0) ∨
      1 ≤ checkingCoreInput (1/10) i+∑ j,(checkingLinks (3/2) i j : ℝ)*queryReference t j := by
  by_cases hi : i.val < 6
  · right
    have hh := (checking_raw_nonnegative (strength:=3/2) (χ:=1/10)
      (by norm_num) (by norm_num) ht (by norm_num) (by norm_num)).2 i hi
    rw [← query_reference_raw t i] at hh
    simpa only [queryRaw,post_trained] using hh
  · left
    have hi' : i=6 ∨ i=7 := by omega
    rcases hi' with rfl | rfl <;> simp [checkingCoreInput,checkingLinks]

theorem query_reference_target {t : ℝ} (ht : 0 ≤ t) (i : Fin 8) :
    referenceTarget (checkingCoreInput (1/10))
      (fun i j ↦ (checkingLinks (3/2) i j : ℝ)) (queryReference t) i=
        checkingTarget (3/2) (1/10) t i := by
  unfold referenceTarget
  have he := query_reference_raw t i
  dsimp only [queryRaw] at he
  rw [post_trained] at he
  rw [he]
  have hn := checking_target_nonnegative (strength:=3/2) (χ:=1/10)
    (by norm_num) (by norm_num) ht (by norm_num) (by norm_num) i
  fin_cases i <;> norm_num [checkingRaw,checkingTarget] at hn ⊢ <;>
    rw [max_eq_left (by linarith)] <;> ring

end
end MindFormal.A640Arithmetic.History
