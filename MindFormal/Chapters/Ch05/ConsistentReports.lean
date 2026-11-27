import MindFormal.Chapters.Ch05.RecallProbes
set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal
noncomputable section
open Set MeasureTheory
open scoped NNReal
attribute [local instance] Classical.propDecidable

variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]
  {𝒩 : NoiseCase Ω (CoordinateIndex (Fin N) n T Λ) J}

/-- 05.23 (23.3)--(23.5): outside a measurable cutoff band the supplied
reference/native margins identify the actual report. The probability error
is corridor failure plus the band's preparation mass, without independence.
The band is not treated as a failure of the constructed stochastic corridor. -/
theorem learningRun_event_band (C : LearningRun Ω N n T Λ J 𝒩) {m : ℕ} (P : ReportPlan C m)
    (band : Set Ω) (hband : MeasurableSet band)
    (calibration : ∀ z ∈ C.good, z ∉ band → P.MarginsAt z)
    (event : Ω → (Fin m → Fin N ⊕ Unit) → Prop) :
    |C.data.μ.real {z | event z (P.observed z)}-
      C.data.μ.real {z | event z (P.label z)}| ≤ C.control.failure+C.data.μ.real band := by
  have _hm := (learningRun_good_spec C).1.inter hband.compl
  have hc : (C.good ∩ bandᶜ)ᶜ = C.goodᶜ ∪ band := by
    ext z
    simp only [mem_compl_iff,mem_inter_iff,mem_union]
    tauto
  have hf : C.data.μ.real (C.good ∩ bandᶜ)ᶜ ≤ C.control.failure+C.data.μ.real band := by
    rw [hc]
    have hu := measureReal_union_le (μ := C.data.μ) C.goodᶜ band
    have hf := (learningRun_good_spec C).2.2
    linarith
  have h := criterion_probability_sandwich C.data.μ (C.good ∩ bandᶜ)
    {z | event z (P.label z)} {z | event z (P.label z)} {z | event z (P.observed z)} hf
    (fun z hz ↦ by
      change event z (P.observed z)
      rw [reportPlan_plan_agreement_at C P z hz.1.1 (calibration z hz.1.1 hz.1.2)]
      exact hz.2)
    (fun z hz ↦ by
      have he := reportPlan_plan_agreement_at C P z hz.1.1 (calibration z hz.1.1 hz.1.2)
      simpa [he] using hz.2)
  exact abs_le.mpr ⟨by linarith [h.1],by linarith [h.2]⟩

/-- 05.23 (23.5): each observed original-detail indicator comes from
an actual native slot. Measurability is proved from the constructed history,
so bounded report integrability is available independently of the corridor. -/
theorem learningRun_original_measurable (C : LearningRun Ω N n T Λ J 𝒩)
    (P : ReportPlan C 1) (original : Fin N) :
    MeasurableSet {z | P.observed z 0 = .inl original} := by
  have hi : MeasurableSet ({Sum.inl original} : Set (Fin N ⊕ Unit)) := by
    simpa only [Set.image_singleton] using
      (measurableSet_singleton original).inl_image (β := Unit)
  exact ((learningRun_record_measurable C (P.slot 0)).snd) hi

/-- 05.23 (23.4)--(23.5): actual finite consistent-detail count, with
each distinct original detail scored once at its declared native answer slot. -/
def nativeDetailCount (C : LearningRun Ω N n T Λ J 𝒩) {d : ℕ}
    (P : Fin d → ReportPlan C 1) (original : Fin d → Fin N) (z : Ω) : ℝ :=
  ∑ j, {z | (P j).observed z 0 = .inl (original j)}.indicator (fun _ ↦ (1 : ℝ)) z

/-- 05.23 (23.5) finite clause: simultaneously, every detail outside
its declared replacement uncertainty band follows its reference native label,
except with corridor probability epsilon. replacementReadCalibration names
the missing full-II decay, competing-output difference, lower-start and all-
rival native-margin derivation. Uncertain details are left uncertain here. -/
theorem live_05_23 (C : LearningRun Ω N n T Λ J 𝒩) {d : ℕ}
    (P : Fin d → ReportPlan C 1) (K : Fin d → Ω → ℝ) (advantage width : ℝ)
    (replacementReadCalibration : ∀ j z, z ∈ C.good →
      ¬(|K j z-advantage| ≤ width) → (P j).MarginsAt z) :
    1-C.control.failure ≤ C.data.μ.real {z | ∀ j,
      ¬(|K j z-advantage| ≤ width) → (P j).observed z = (P j).label z} := by
  refine (learningRun_good_spec C).2.1.trans (measureReal_mono ?_)
  intro z hz j hj
  exact reportPlan_plan_agreement_at C (P j) z hz (replacementReadCalibration j z hz hj)

/-- 05.23 (23.4)--(23.5) separate mean clause: the actual native count
is within 2d*LK*Delta+BC*epsilon of d*F(w0 exp(-gamma D)). Actual indicator
UI is explicit. replacementLaw supplies measurable preparation marginals;
replacementDensityBandCalibration supplies the exact missing CDF-density
band-mass step. replacementReadCalibration supplies full-state native
margins outside each band, and referenceCutoff identifies the reference
original/replacement decision. No independence across details is required. -/
theorem live_05_23_mean (C : LearningRun Ω N n T Λ J 𝒩) {d : ℕ}
    (P : Fin d → ReportPlan C 1) (original : Fin d → Fin N) (K : Fin d → Ω → ℝ)
    (w0 gamma delay width density BC : ℝ) (F : ℝ → ℝ) (hBC : (d : ℝ) ≤ BC)
    (replacementLaw : ∀ j, Measurable (K j) ∧
      C.data.μ.real {z | K j z ≤ w0*Real.exp (-gamma*delay)} = F (w0*Real.exp (-gamma*delay)))
    (replacementDensityBandCalibration : ∀ j,
      C.data.μ.real {z | |K j z-w0*Real.exp (-gamma*delay)| ≤ width} ≤ 2*density*width)
    (replacementReadCalibration : ∀ j z, z ∈ C.good →
      ¬(|K j z-w0*Real.exp (-gamma*delay)| ≤ width) → (P j).MarginsAt z)
    (referenceCutoff : ∀ j z, (P j).label z 0 = .inl (original j) ↔
      K j z ≤ w0*Real.exp (-gamma*delay))
    (actualUI : ∀ j, Integrable
      ({z | (P j).observed z 0 = .inl (original j)}.indicator (fun _ ↦ (1 : ℝ))) C.data.μ) :
    |(∫ z, nativeDetailCount C P original z ∂C.data.μ)-
      (d : ℝ)*F (w0*Real.exp (-gamma*delay))| ≤
      2*(d : ℝ)*density*width+BC*C.control.failure := by
  let u := w0*Real.exp (-gamma*delay)
  have hp (j : Fin d) : |C.data.μ.real {z | (P j).observed z 0 = .inl (original j)}-F u| ≤
      C.control.failure+2*density*width := by
    have hm : MeasurableSet {z | |K j z-u| ≤ width} :=
      measurableSet_le (((replacementLaw j).1.sub_const u).abs) measurable_const
    have h := learningRun_event_band C (P j) {z | |K j z-u| ≤ width} hm
      (replacementReadCalibration j) (fun _ v ↦ v 0 = .inl (original j))
    have he : {z | (P j).label z 0 = .inl (original j)} = {z | K j z ≤ u} := by
      ext z; exact referenceCutoff j z
    rw [he,(replacementLaw j).2] at h
    have hb := replacementDensityBandCalibration j
    exact h.trans (by linarith)
  have hi : (∫ z, nativeDetailCount C P original z ∂C.data.μ) =
      ∑ j, C.data.μ.real {z | (P j).observed z 0 = .inl (original j)} := by
    rw [show (fun z ↦ nativeDetailCount C P original z) =
      (fun z ↦ ∑ j : Fin d,
        {z | (P j).observed z 0 = .inl (original j)}.indicator (fun _ ↦ (1 : ℝ)) z) from rfl]
    rw [integral_finsetSum _ (fun j _ ↦ actualUI j)]
    apply Finset.sum_congr rfl
    intro j _
    rw [integral_indicator_const _ (learningRun_original_measurable C (P j) (original j))]
    simp
  rw [hi]
  have he : (∑ j, C.data.μ.real {z | (P j).observed z 0 = .inl (original j)})-(d : ℝ)*F u =
      ∑ j, (C.data.μ.real {z | (P j).observed z 0 = .inl (original j)}-F u) := by
    simp [Finset.sum_sub_distrib]
  change |(∑ j, C.data.μ.real {z | (P j).observed z 0 = .inl (original j)})-(d : ℝ)*F u| ≤ _
  rw [he]
  have hb : |∑ j, (C.data.μ.real {z | (P j).observed z 0 = .inl (original j)}-F u)| ≤
      (d : ℝ)*(C.control.failure+2*density*width) := by
    calc
      _ ≤ ∑ j, |C.data.μ.real {z | (P j).observed z 0 = .inl (original j)}-F u| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j : Fin d, (C.control.failure+2*density*width) :=
        Finset.sum_le_sum (fun j _ ↦ hp j)
      _ = _ := by simp; ring
  have hf : 0 ≤ C.control.failure := measureReal_nonneg.trans (learningRun_good_spec C).2.2
  have he' := mul_le_mul_of_nonneg_right hBC hf
  nlinarith

/-- 05.23 (23.8) separate confidence mean: the actual two-answer
rating gap is at least (bH-bL)(1-epsilon)-6epsilon. Both rating integrals
are explicit UI assumptions; the globally six-point adverse difference is
the declared seven-point scale. Reference bin separation and full all-rival
native calibration remain supplied intermediate steps of this row. -/
theorem live_05_23_confidence_mean (C : LearningRun Ω N n T Λ J 𝒩)
    (high low : ReportPlan C 2) (rating : Ω → (Fin 2 → Fin N ⊕ Unit) → ℝ)
    {bH bL : ℝ} (hgap : bL ≤ bH)
    (confidenceAllRivalsBinCalibration : high.Margins ∧ low.Margins)
    (referenceBinSeparation : ∀ z ∈ C.good,
      bH-bL ≤ high.predicted rating z-low.predicted rating z)
    (ratingScale : ∀ z v, rating z v ∈ Icc 1 7)
    (highUI : Integrable (high.read rating) C.data.μ)
    (lowUI : Integrable (low.read rating) C.data.μ) :
    (bH-bL)*(1-C.control.failure)-6*C.control.failure ≤
      (∫ z, high.read rating z ∂C.data.μ)-(∫ z, low.read rating z ∂C.data.μ) := by
  apply reportPlan_read_gap_mean C high low confidenceAllRivalsBinCalibration.1
    confidenceAllRivalsBinCalibration.2 rating rating (sub_nonneg.mpr hgap)
    (by norm_num) referenceBinSeparation _ highUI lowUI
  intro z
  have hh := (ratingScale z (high.observed z)).1
  have hl := (ratingScale z (low.observed z)).2
  change -6 ≤ rating z (high.observed z)-rating z (low.observed z)
  linarith

end
end MindFormal
