import MindFormal.Tools.A640Standards.KernelError

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A640SharedReports
noncomputable section
open Set MeasureTheory ProbabilityTheory A617Market Page A640Standards.KernelError

variable {Y:Type*} [MeasurableSpace Y]

/-- Both free probabilities are verified from the complete marked laws.
The 2/d price does not require the stronger gap Delta<Q(free). -/
theorem conditional_event_lowerfree
    (P Q:Measure Y) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (free event:Set Y) (hf:MeasurableSet free) (he:MeasurableSet event)
    {d Δ:ℝ} (hd:0<d) (hP:d ≤ P.real free) (hQ:d ≤ Q.real free)
    (error:totalVariation P Q ≤ Δ) :
    |P.real (free∩event)/P.real free-Q.real (free∩event)/Q.real free| ≤ 2*Δ/d := by
  have hp:0<P.real free:=hd.trans_le hP
  have hq:0<Q.real free:=hd.trans_le hQ
  have hn:=((totalVariation_attained P Q).2 (free∩event) (hf.inter he)).trans error
  have hm:=((totalVariation_attained P Q).2 free hf).trans error
  have hΔ:0 ≤ Δ:=(totalVariation_nonnegative P Q).trans error
  have hqr:0 ≤ Q.real (free∩event)/Q.real free:=div_nonneg measureReal_nonneg hq.le
  have hq1:Q.real (free∩event)/Q.real free ≤ 1:=
    (div_le_one hq).mpr (measureReal_mono inter_subset_left)
  have identity:P.real (free∩event)/P.real free-Q.real (free∩event)/Q.real free=
      ((P.real (free∩event)-Q.real (free∩event))+
        (Q.real (free∩event)/Q.real free)*(Q.real free-P.real free))/P.real free:=by
    field_simp
    ring
  rw [identity,abs_div,abs_of_pos hp]
  calc
    _ ≤ (Δ+Δ)/P.real free:=by
      apply div_le_div_of_nonneg_right _ hp.le
      apply (abs_add_le _ _).trans
      apply add_le_add hn
      rw [abs_mul,abs_of_nonneg hqr,abs_sub_comm]
      exact (mul_le_mul_of_nonneg_left hm hqr).trans (by nlinarith)
    _ ≤ 2*Δ/d:=by
      rw [show Δ+Δ=2*Δ by ring]
      exact div_le_div_of_nonneg_left (by positivity) hd hP

theorem conditional_tv_lowerfree
    (P Q:Measure Y) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (free:Set Y) (hf:MeasurableSet free) {d Δ:ℝ}
    (hd:0<d) (hP:d ≤ P.real free) (hQ:d ≤ Q.real free)
    (error:totalVariation P Q ≤ Δ) :
    totalVariation (cond P free) (cond Q free) ≤ min 1 (2*Δ/d) := by
  have hnP:P free≠0:=by
    intro he
    rw [measureReal_def,he,ENNReal.toReal_zero] at hP
    linarith
  have hnQ:Q free≠0:=by
    intro he
    rw [measureReal_def,he,ENNReal.toReal_zero] at hQ
    linarith
  have:=cond_isProbabilityMeasure hnP
  have:=cond_isProbabilityMeasure hnQ
  refine le_min (tv_le_one _ _) ?_
  let s:=densityDecision (cond P free) (cond Q free)
  have hs:=densityDecision_measurable (cond P free) (cond Q free)
  have he:=conditional_event_lowerfree P Q free s hf hs hd hP hQ error
  rw [← conditional_real P free s hf,← conditional_real Q free s hf] at he
  rw [(totalVariation_attained (cond P free) (cond Q free)).1]
  exact (le_abs_self _).trans (by simpa only [abs_sub_comm] using he)

/-- A loss advantage is transferred only after paying BOTH complete
protocol allowances. Smaller loss is better; there is no sign in group size. -/
theorem strict_stationary_transfer {actual₁ actual₂ reference₁ reference₂ charge₁ charge₂:ℝ}
    (h₁:|actual₁-reference₁| ≤ charge₁) (h₂:|actual₂-reference₂| ≤ charge₂)
    (gap:charge₁+charge₂<reference₂-reference₁) : actual₁<actual₂ := by
  linarith [(abs_le.mp h₁).2,(abs_le.mp h₂).1]

end
end MindFormal.A640SharedReports
