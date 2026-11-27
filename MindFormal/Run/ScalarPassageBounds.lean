import MindFormal.Run.ScalarHitMeasurability
import MindFormal.Tools.BrownianMaximal
set_option linter.style.header false

namespace MindFormal
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal

/-- 02.20 / SE1, B6: explicit finite-horizon maximal-deviation allowance for reflected
constant-noise OU. Its source is the Gaussian Brownian exponential maximal
bound and the dissipative factor two, not an exact first-passage formula. -/
def scalarPassageFailure (H : ℝ≥0) (σ gap : ℝ) : ℝ :=
  2 * Real.exp (-gap^2 / (8*σ^2*H))

/-- 02.20 / SE1, B6: upper passage bound, clipped to one. It is informative when the
reference's maximum over the horizon is strictly below the threshold. -/
def scalarPassageUpper (H ν : ℝ≥0) (σ start target a : ℝ) : ℝ :=
  if max start (referenceActivity ν target start H) < a then
    min 1 (scalarPassageFailure H σ (a-max start (referenceActivity ν target start H)))
  else 1

/-- 02.20 / SE1, B6: lower passage bound, clipped to zero. It is informative after the
reference has crossed the threshold, with a positive endpoint margin. -/
def scalarPassageLower (H ν : ℝ≥0) (σ start target a : ℝ) : ℝ :=
  if a < referenceActivity ν target start H then
    max 0 (1-scalarPassageFailure H σ (referenceActivity ν target start H-a))
  else 0

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} {H : ℝ≥0} {σ start target : ℝ}

/-- 02.20 / SE1, B6 pathwise-to-Brownian adapter. On a supplied Brownian probability
space, take H>=0, a nonnegative rate/start/target, and any continuous driver
family whose centered values are AE exactly sigma times that Brownian path
on the whole horizon. The CONSTRUCTED reflected OU path stays within twice
the absolute loaded Brownian supremum of its exponential reference, AE
simultaneously in time. Sigma is constant; no independent copy is introduced. -/
theorem scalarOU_brownian_deviation (hB : IsBrownianReal B μ) (ν : ℝ≥0)
    (hs : 0 ≤ start) (hT : 0 ≤ target) (w : Ω → C(HorizonTime (H : ℝ), ℝ))
    (he : ∀ᵐ z ∂μ, ∀ t : HorizonTime (H : ℝ),
      w z t-w z ⟨0,le_rfl,H.coe_nonneg⟩ = σ*B ⟨t,t.property.1⟩ z) :
    ∀ᵐ z ∂μ, ∀ t : HorizonTime (H : ℝ),
      |scalarOU H.coe_nonneg ν target start (w z) t-referenceActivity ν target start t| ≤
        2*pathSupAbs B H σ z := by
  filter_upwards [hB.cont,he] with z hz hez
  have hb : BddAbove ((fun s ↦ |σ*B s z|) '' Icc 0 H) :=
    isCompact_Icc.bddAbove_image (hz.const_mul σ).abs.continuousOn
  have hd (s : HorizonTime (H : ℝ)) : |σ*B ⟨s,s.property.1⟩ z| ≤ pathSupAbs B H σ z :=
    le_csSup hb ⟨⟨s,s.property.1⟩,⟨zero_le,s.property.2⟩,rfl⟩
  have hn : 0 ≤ pathSupAbs B H σ z :=
    (abs_nonneg _).trans (hd ⟨0,le_rfl,H.coe_nonneg⟩)
  intro t
  exact scalarOU_reference_deviation H.coe_nonneg ν hT hs (w z) t hn
    (fun s _ ↦ by rw [hez s]; exact hd s)

/-- 02.20 / SE1, B6 below-target finite-time upper bound. On a probability space with
a supplied Brownian process, H>0, sigma>0, rate>=0 and start,target>=0, the
constructed reflected OU hits level a with probability at most
min(1,2 exp(-(a-max(start,m(H)))^2/(8 sigma^2 H))) when that gap is positive,
and at most one otherwise. Here m(H)=target+(start-target)exp(-nu H).
The driver is a continuous version of the SAME sigma B, identified
AE simultaneously in time. No passage estimate is a premise. -/
theorem scalarOU_passage_upper [IsProbabilityMeasure μ] (hB : IsBrownianReal B μ)
    (hH : 0 < H) (ν : ℝ≥0) (hσ : 0 < σ) (hs : 0 ≤ start) (hT : 0 ≤ target)
    (w : Ω → C(HorizonTime (H : ℝ), ℝ)) (a : ℝ)
    (he : ∀ᵐ z ∂μ, ∀ t : HorizonTime (H : ℝ),
      w z t-w z ⟨0,le_rfl,H.coe_nonneg⟩ = σ*B ⟨t,t.property.1⟩ z) :
    μ.real {z | scalarHit a (scalarOU H.coe_nonneg ν target start (w z))} ≤
      scalarPassageUpper H ν σ start target a := by
  classical
  unfold scalarPassageUpper
  split_ifs with hgap
  · apply le_min measureReal_le_one
    let gap := a-max start (referenceActivity ν target start H)
    have hg : 0 < gap := sub_pos.mpr hgap
    have hsub : {z | scalarHit a (scalarOU H.coe_nonneg ν target start (w z))} ≤ᵐ[μ]
        {z | gap/2 ≤ pathSupAbs B H σ z} := by
      filter_upwards [scalarOU_brownian_deviation hB ν hs hT w he] with z hz
      rintro ⟨t,ht⟩
      have hd := (abs_le.mp (hz t)).2
      have hp := scalarReference_peak ν target start t.property
      change gap/2 ≤ pathSupAbs B H σ z
      dsimp [gap]
      linarith
    have hm : μ.real {z | scalarHit a (scalarOU H.coe_nonneg ν target start (w z))} ≤
        μ.real {z | gap/2 ≤ pathSupAbs B H σ z} := by
      exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hsub)
    apply hm.trans
    have hb := brownian_maximal_bound hB H hH σ (gap/2) hσ (half_pos hg)
    convert hb using 1
    unfold scalarPassageFailure
    congr 2
    dsimp [gap]
    ring
  · exact measureReal_le_one

/-- 02.20 / SE1, B6 above-target finite-time lower bound. Under the preceding Brownian
and positive-horizon/noise hypotheses, with a MEASURABLE continuous driver
family, the constructed reflected OU hits level a with probability at least
max(0,1-2 exp(-(m(H)-a)^2/(8 sigma^2 H))) when m(H)>a, and at least zero
otherwise. For target>a this gives a bound after deterministic crossing;
the reference is not asserted to be the reflected mean. -/
theorem scalarOU_passage_lower [IsProbabilityMeasure μ] (hB : IsBrownianReal B μ)
    (hH : 0 < H) (ν : ℝ≥0) (hσ : 0 < σ) (hs : 0 ≤ start) (hT : 0 ≤ target)
    (w : Ω → C(HorizonTime (H : ℝ), ℝ)) (hw : Measurable w) (a : ℝ)
    (he : ∀ᵐ z ∂μ, ∀ t : HorizonTime (H : ℝ),
      w z t-w z ⟨0,le_rfl,H.coe_nonneg⟩ = σ*B ⟨t,t.property.1⟩ z) :
    scalarPassageLower H ν σ start target a ≤
      μ.real {z | scalarHit a (scalarOU H.coe_nonneg ν target start (w z))} := by
  classical
  unfold scalarPassageLower
  split_ifs with hgap
  · apply max_le measureReal_nonneg
    let hit := {z | scalarHit a (scalarOU H.coe_nonneg ν target start (w z))}
    have hh : MeasurableSet hit := scalarHit_measurable
      (scalarOU_measurable H.coe_nonneg ν target (fun _ ↦ start) w measurable_const hw) a
    let gap := referenceActivity ν target start H-a
    have hg : 0 < gap := sub_pos.mpr hgap
    have hsub : hitᶜ ≤ᵐ[μ] {z | gap/2 ≤ pathSupAbs B H σ z} := by
      filter_upwards [scalarOU_brownian_deviation hB ν hs hT w he] with z hz
      intro hznot
      have hnot : scalarOU H.coe_nonneg ν target start (w z) ⟨H,H.coe_nonneg,le_rfl⟩ < a :=
        lt_of_not_ge (fun h ↦ hznot ⟨⟨H,H.coe_nonneg,le_rfl⟩,h⟩)
      have hd := (abs_le.mp (hz ⟨H,H.coe_nonneg,le_rfl⟩)).1
      change gap/2 ≤ pathSupAbs B H σ z
      dsimp [gap]
      linarith
    have hm : μ.real hitᶜ ≤ μ.real {z | gap/2 ≤ pathSupAbs B H σ z} :=
      ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hsub)
    have hb : μ.real hitᶜ ≤ scalarPassageFailure H σ gap := by
      apply hm.trans
      have hb := brownian_maximal_bound hB H hH σ (gap/2) hσ (half_pos hg)
      convert hb using 1
      unfold scalarPassageFailure
      congr 2
      ring
    have hc := probReal_add_probReal_compl (μ := μ) hh
    change 1-scalarPassageFailure H σ gap ≤ μ.real hit
    linarith
  · exact measureReal_nonneg

end
end MindFormal
