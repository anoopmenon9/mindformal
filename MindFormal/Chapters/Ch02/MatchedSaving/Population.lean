import MindFormal.Chapters.Ch02.MatchedSaving.Pool
set_option linter.style.header false

namespace MindFormal.MatchedSaving
noncomputable section
open Set MeasureTheory
open scoped symmDiff
variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]

/-- M5: preparations, including their two cutoffs, are drawn before assignment.
Only the high tie boundary needs removing in this subtraction; the source
also excludes the low tie boundary when identifying first-act yes sets. -/
theorem preparation_gap (r RL RH : Ω → ℝ)
    (high : MeasurableSet {ω | r ω < RH ω})
    (nested : ∀ ω, RH ω < RL ω)
    (noHighAtom : μ.real {ω | r ω = RH ω} = 0) :
    μ.real {ω | r ω < RL ω} - μ.real {ω | r ω < RH ω} =
      μ.real {ω | RH ω < r ω ∧ r ω < RL ω} := by
  have sub : {ω | r ω < RH ω} ⊆ {ω | r ω < RL ω} :=
    fun ω h ↦ h.trans (nested ω)
  have hd := measureReal_sdiff sub high (μ := μ)
  have eqset : ({ω | r ω < RL ω} \ {ω | r ω < RH ω}) \ {ω | r ω = RH ω} =
      {ω | RH ω < r ω ∧ r ω < RL ω} := by
    ext ω
    simp only [mem_sdiff, mem_ofPred_eq]
    constructor
    · rintro ⟨⟨hl, hn⟩, he⟩
      exact ⟨lt_of_le_of_ne (le_of_not_gt hn) (Ne.symm he), hl⟩
    · rintro ⟨hh, hl⟩
      exact ⟨⟨hl, not_lt_of_ge hh.le⟩, ne_of_gt hh⟩
  rw [← hd, ← eqset]
  exact (measureReal_sdiff_null noHighAtom).symm

/-- M5's necessity and sufficiency is a statement about preparation mass,
not a fitted distribution or the activity-share change alone. -/
theorem positive_gap_iff (r RL RH : Ω → ℝ)
    (high : MeasurableSet {ω | r ω < RH ω})
    (nested : ∀ ω, RH ω < RL ω)
    (noHighAtom : μ.real {ω | r ω = RH ω} = 0) :
    μ.real {ω | r ω < RH ω} < μ.real {ω | r ω < RL ω} ↔
      0 < μ.real {ω | RH ω < r ω ∧ r ω < RL ω} := by
  rw [← preparation_gap μ r RL RH high nested noHighAtom]
  exact sub_pos.symm

/-- M9: disagreement is charged to one union of failed certificates and
boundary preparations. No independence between those events is required.
This measure lemma does not construct the native disagreement inclusion. -/
theorem union_transfer {yes reference bad strip : Set Ω}
    (hy : MeasurableSet yes) (hr : MeasurableSet reference)
    (disagreement : yes ∆ reference ⊆ bad ∪ strip)
    {eps w : ℝ} (hb : μ.real bad ≤ eps) (hw : μ.real strip ≤ w) :
    |μ.real yes - μ.real reference| ≤ eps + w := by
  calc
    _ ≤ μ.real (yes ∆ reference) := 
      abs_measureReal_sub_le_measureReal_symmDiff hy.nullMeasurableSet hr.nullMeasurableSet
    _ ≤ μ.real (bad ∪ strip) := measureReal_mono disagreement
    _ ≤ μ.real bad + μ.real strip := measureReal_union_le _ _
    _ ≤ eps + w := add_le_add hb hw

/-- M10's all-trial subtraction, with omissions still included in the
probability space. This algebra does not assume or prove a native event law. -/
theorem all_trial_gap {pL pH pL0 pH0 zL zH : ℝ}
    (hL : |pL - pL0| ≤ zL) (hH : |pH - pH0| ≤ zH) :
    pL0 - pH0 - zL - zH ≤ pL - pH := by
  have h1 := (abs_le.mp hL).1
  have h2 := (abs_le.mp hH).2
  linarith

/-- M10: the error on retained trials and the omission mass share the
numerator allowance. This avoids charging the same omission twice. -/
theorem reply_numerator {p p0 retained recordedRef discrepancy omitted : ℝ}
    (hp0 : p0 ∈ Icc (0 : ℝ) 1)
    (hret : retained + omitted = 1)
    (href : 0 ≤ p0 - recordedRef ∧ p0 - recordedRef ≤ omitted)
    (hdisc : |p - recordedRef| ≤ discrepancy) :
    |p - p0 * retained| ≤ discrepancy + omitted := by
  have hnon : 0 ≤ omitted := le_trans href.1 href.2
  have hc : |recordedRef - p0 * retained| ≤ omitted := by
    rw [abs_le]
    have heq : retained = 1 - omitted := by linarith
    rw [heq]
    constructor <;> nlinarith [href.1, href.2, mul_nonneg hp0.1 hnon,
      mul_le_mul_of_nonneg_right hp0.2 hnon]
  calc
    _ ≤ |p - recordedRef| + |recordedRef - p0 * retained| := abs_sub_le _ _ _
    _ ≤ discrepancy + omitted := add_le_add hdisc hc

/-- M10's denominator correction once the common native event has supplied
the combined numerator budget and the retained-mass lower bound. -/
theorem reply_correction {p p0 retained zeta : ℝ}
    (hz : zeta < 1) (hret : 1 - zeta ≤ retained)
    (hnum : |p - p0 * retained| ≤ zeta) :
    |p / retained - p0| ≤ zeta / (1 - zeta) := by
  have hden : 0 < 1 - zeta := sub_pos.mpr hz
  have hp : 0 < retained := hden.trans_le hret
  have hz0 : 0 ≤ zeta := (abs_nonneg _).trans hnum
  calc
    _ = |(p - p0 * retained) / retained| := by congr 1; field_simp
    _ = |p - p0 * retained| / retained := by rw [abs_div, abs_of_pos hp]
    _ ≤ zeta / retained := div_le_div_of_nonneg_right hnum hp.le
    _ ≤ zeta / (1 - zeta) := div_le_div_of_nonneg_left hz0 hden hret

/-- M10's stricter positive margin for the binary-completed instrument. -/
theorem positive_reply_gap {qL qH pL0 pH0 zL zH : ℝ}
    (hL : |qL - pL0| ≤ zL / (1 - zL))
    (hH : |qH - pH0| ≤ zH / (1 - zH))
    (margin : 0 < pL0 - pH0 - zL / (1 - zL) - zH / (1 - zH)) : qH < qL := by
  have h := all_trial_gap hL hH
  linarith

end
end MindFormal.MatchedSaving
