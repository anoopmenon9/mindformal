import MindFormal.Example.A640SharedReports.QueryClosure
import MindFormal.Example.A640SharedReports.QueryApproximation
import MindFormal.Tools.A617Judgment.PulseBounds

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A640SharedReports.Source
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

def pairBankAllowance:ℝ:=6/1000000000+413/10000000000+queryWriteAllowance

variable {H:ℝ≥0} (R:LearningReference (comparisonData false) H)

/-- The complete pool is compared with its second iterate while the acquired
bank continues writing. The input is the delivered pair of physical labels. -/
theorem ref_conjunction_enclosure {a h δ:ℝ} (ha:0≤a) (hh:0≤h) (hH:a+h≤H)
    (hδ:0≤δ) (P Q:Bool) (hxstart:∀ i,refX R a i≤1/5)
    (hu:∀ s∈Ioo a (a+h),R.input s=queryWord P Q)
    (hx:∀ s∈Ioo a (a+h),∀ i,|refX R s i|≤1/5)
    (hW:∀ s∈Ioo a (a+h),∀ i j,|refW R s i j-1/100000|≤δ):
    ∀ t∈Icc 0 h,∀ i,|refX R (a+t) i-querySecond P Q i|≤
      (1/5)*Real.exp (-1000000*(1-12*(1/100000))*t)+
        (12*δ*(1/5)+15/10000000000)/(1-12*(1/100000)):=by
  apply ref_query_enclosure R ha hh hH (by positivity) (by norm_num) (by norm_num)
    (by norm_num) (querySecond P Q)
  · intro i
    apply abs_le.mpr
    have hy:=query_second_bounds P Q i
    have hn:=ref_activity_nonnegative R a i
    constructor <;> linarith [hxstart i,hy.1,hy.2]
  · intro s hs i
    rw [ref_full_target,hu s hs]
    simp only [Bool.false_eq_true,ite_false]
    have hw:=full_target_bank_distance (by norm_num : (0:ℝ)<1) hδ (by norm_num : (0:ℝ)≤1/5)
      (queryWord P Q) (refX R s) (refW R s) (fun _ _ ↦ 1/100000) (hx s hs) (hW s hs) i
    have hd:=full_target_activity_distance (by norm_num : (0:ℝ)<1) (by norm_num : (0:ℝ)≤1/100000)
      (queryWord P Q) (refX R s) (querySecond P Q) (fun _ _ ↦ 1/100000)
      (fun _ _ ↦ by norm_num) i
    simp only [div_one] at hw hd
    have hr:=query_second_residual P Q i
    have h1:=abs_sub_le (fullTarget 1 (queryWord P Q) (refX R s) (refW R s) i)
      (fullTarget 1 (queryWord P Q) (refX R s) (fun _ _ ↦ 1/100000) i) (querySecond P Q i)
    have h2:=abs_sub_le (fullTarget 1 (queryWord P Q) (refX R s) (fun _ _ ↦ 1/100000) i)
      (fullTarget 1 (queryWord P Q) (querySecond P Q) (fun _ _ ↦ 1/100000) i) (querySecond P Q i)
    change _≤12*δ*(1/5)+15/10000000000+12*(1/100000)*‖refX R s-querySecond P Q‖
    nlinarith

theorem conjunction_error_numeric {t:ℝ} (ht:(22/1000000:ℝ)≤t):
    (1/5)*Real.exp (-1000000*(1-12*(1/100000))*t)+
      (12*pairBankAllowance*(1/5)+15/10000000000)/(1-12*(1/100000))<12/100000000:=by
  have he:Real.exp (-1000000*(1-12*(1/100000))*t)≤Real.exp (-20:ℝ):=
    Real.exp_le_exp.mpr (by linarith)
  have hp:Real.exp (-20:ℝ)≤(2/5:ℝ)^20:=by
    have hh:Real.exp (-20:ℝ)=Real.exp (-1:ℝ)^20:=by
      rw [← Real.exp_nat_mul];norm_num
    rw [hh]
    exact pow_le_pow_left₀ (Real.exp_pos _).le A617Judgment.exp_neg_one_upper 20
  have hbound:=he.trans hp
  norm_num [pairBankAllowance,queryWriteAllowance] at hbound ⊢
  nlinarith

/-- Strict h margins, before paying the subsequent native state corridor. -/
theorem ref_conjunction_read {a t:ℝ} (ha:0≤a) (ht:0≤t) (hH:a+t≤H)
    (htread:(22/1000000:ℝ)≤t) (P Q:Bool) (hxstart:∀ i,refX R a i≤1/5)
    (hu:∀ s∈Ioo a (a+t),R.input s=queryWord P Q)
    (hx:∀ s∈Ioo a (a+t),∀ i,|refX R s i|≤1/5)
    (hW:∀ s∈Ioo a (a+t),∀ i j,|refW R s i j-1/100000|≤pairBankAllowance):
    |refX R (a+t) 2-querySecond P Q 2|<12/100000000 ∧
    ((P && Q) = true → 115/100000000<refX R (a+t) 2) ∧
    ((P && Q) = false → refX R (a+t) 2<86/100000000):=by
  have hb:=ref_conjunction_enclosure R ha ht hH
    (by norm_num [pairBankAllowance,queryWriteAllowance]) P Q hxstart hu hx hW t ⟨ht,le_rfl⟩ 2
  have he:=hb.trans_lt (conjunction_error_numeric htread)
  refine ⟨he,?_,?_⟩
  · intro hp
    have hh:=(query_second_conjunction P Q).1 hp
    linarith [(abs_lt.mp he).1]
  · intro hp
    have hh:=(query_second_conjunction P Q).2 hp
    linarith [(abs_lt.mp he).2]

end
end MindFormal.A640SharedReports.Source
