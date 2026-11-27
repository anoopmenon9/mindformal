import MindFormal.Chapters.Ch12.FeeCalibration
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false
namespace MindFormal.LeadConfidence
noncomputable section
open Set MeasureTheory

/-- OC1.16 with its actual completion/bin denominator. The two event
inclusions are supplied by the native tube, and need no independence from
the failed preparation, stream, report, or tail event. -/
theorem completed_intervals {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (D C A B good : Set Ω) (hD : MeasurableSet D) (hg : MeasurableSet good)
    (Q : Ω → ℝ) (hQi : IntegrableOn Q D μ)
    (range : ∀ ω ∈ D, Q ω ∈ Icc (1/2:ℝ) 1)
    {q ε dQ : ℝ} (hq : q ∈ Icc (1/2:ℝ) 1) (he : ε < 1) (hdQ : 0 ≤ dQ)
    (mass : 1-ε ≤ μ.real good) (complete : good ⊆ D)
    (sufficient : ∀ ω ∈ good, ω ∈ A → ω ∈ C)
    (necessary : ∀ ω ∈ good, ω ∈ C → ω ∈ B)
    (rating : ∀ ω ∈ good, |Q ω-q| ≤ dQ) :
    1-ε ≤ μ.real D ∧ 0 < μ.real D ∧
      max 0 (μ.real A-ε) ≤ μ.real (D ∩ C)/μ.real D ∧
      μ.real (D ∩ C)/μ.real D ≤ min 1 ((μ.real B+ε)/(1-ε)) ∧
      |(∫ ω in D,Q ω ∂μ)/μ.real D-q| ≤ (dQ+ε/2)/(1-ε) ∧
      q-min 1 ((μ.real B+ε)/(1-ε))-(dQ+ε/2)/(1-ε) ≤
        (∫ ω in D,Q ω ∂μ)/μ.real D-μ.real (D ∩ C)/μ.real D ∧
      (∫ ω in D,Q ω ∂μ)/μ.real D-μ.real (D ∩ C)/μ.real D ≤
        q-max 0 (μ.real A-ε)+(dQ+ε/2)/(1-ε) := by
  have hε : 0 ≤ ε := by have := mass.trans (measureReal_le_one (μ := μ)); linarith
  have hden : 1-ε ≤ μ.real D := mass.trans (measureReal_mono complete)
  have hp : 0 < 1-ε := sub_pos.mpr he
  have hD0 : 0 < μ.real D := hp.trans_le hden
  have hD1 : μ.real D ≤ 1 := measureReal_le_one
  have hbad : μ.real goodᶜ ≤ ε := by
    have := probReal_add_probReal_compl (μ := μ) hg
    linarith
  have hlo : μ.real A-ε ≤ μ.real (D ∩ C) := by
    have hs : A ⊆ (D ∩ C) ∪ goodᶜ := by
      intro ω ha
      by_cases hω : ω ∈ good
      · exact Or.inl ⟨complete hω,sufficient ω hω ha⟩
      · exact Or.inr hω
    have := (measureReal_mono (μ := μ) hs).trans (measureReal_union_le _ _)
    linarith
  have hhi : μ.real (D ∩ C) ≤ μ.real B+ε := by
    have hs : D ∩ C ⊆ B ∪ goodᶜ := by
      intro ω ha
      by_cases hω : ω ∈ good
      · exact Or.inl (necessary ω hω ha.2)
      · exact Or.inr hω
    exact ((measureReal_mono (μ := μ) hs).trans (measureReal_union_le _ _)).trans
      (add_le_add le_rfl hbad)
  have hnum0 : 0 ≤ μ.real (D ∩ C) := measureReal_nonneg
  have hl : max 0 (μ.real A-ε) ≤ μ.real (D ∩ C)/μ.real D := by
    apply max_le (div_nonneg hnum0 hD0.le)
    exact hlo.trans ((le_div_iff₀ hD0).mpr (mul_le_of_le_one_right hnum0 hD1))
  have hu : μ.real (D ∩ C)/μ.real D ≤ min 1 ((μ.real B+ε)/(1-ε)) := by
    apply le_min
    · exact (div_le_one hD0).mpr (measureReal_mono inter_subset_left)
    · exact (div_le_div_of_nonneg_right hhi hD0.le).trans
        (div_le_div_of_nonneg_left (add_nonneg measureReal_nonneg hε) hp hden)
  have hqerr := (Judgment.fee_conditioning μ D C C good hD hg Q hQi range q ε dQ
    hq he hdQ mass complete (fun _ _ ↦ Iff.rfl) rating).2.2.1
  have hqq := abs_le.mp hqerr
  exact ⟨hden,hD0,hl,hu,hqerr,by linarith,by linarith⟩

/-- OC1.17 retains both confidence errors and both accuracy endpoints.
A scale difference is explicit when the compared scales are unmatched. -/
theorem paired_gap_margin {qh qe ph pe Qh Qe Ah Ae Dh De : ℝ}
    (hc : |Qh-qh| ≤ Dh) (he : |Qe-qe| ≤ De)
    (hard : Ah ≤ ph) (easy : pe ≤ Ae) :
    (qh-qe)+pe-ph-De-Dh ≤ (Qh-Ah)-(Qe-Ae) := by
  have hh := abs_le.mp hc
  have hh' := abs_le.mp he
  linarith

/-- Both binary readings are the identical signed excess. -/
theorem binary_excess (confidence accuracy : ℝ) :
    confidence-accuracy=(1-accuracy)-(1-confidence) := by ring

end
end MindFormal.LeadConfidence
