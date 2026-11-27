import MindFormal.Chapters.Ch07Concepts.FeatureWidthTail
set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false

namespace MindFormal.FeatureWidth
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal
open ItoFiltration ReflectedOU

def allowance (ν χ H ε : ℝ) : ℝ := Real.sqrt (8*variance ν χ H*Real.log (2/ε))
def denominator (ν H : ℝ) : ℝ := 1-Real.exp (-ν*H)
def needed (ν start α H : ℝ) : ℝ :=
  (α-start*Real.exp (-ν*H))/denominator ν H

theorem denominator_pos {ν H : ℝ} (hν : 0 < ν) (hH : 0 < H) : 0 < denominator ν H := by
  exact sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith))

theorem allowance_pos {ν χ H ε : ℝ} (hν : 0 < ν) (hχ : 0 < χ)
    (hH : 0 < H) (hε : 0 < ε) (hε' : ε < 1/2) : 0 < allowance ν χ H ε := by
  apply Real.sqrt_pos.mpr
  have hV : 0 < variance ν χ H := clock_pos hν hχ hH
  have hl : 0 < Real.log (2/ε) := Real.log_pos ((lt_div_iff₀ hε).mpr (by linarith))
  positivity

theorem priced_allowance {ν χ H ε : ℝ} (hν : 0 < ν) (hχ : 0 < χ)
    (hH : 0 < H) (hε : 0 < ε) (hε' : ε < 1/2) :
    2*Real.exp (-(allowance ν χ H ε/2)^2/(2*variance ν χ H)) = ε := by
  have hV : 0 < variance ν χ H := clock_pos hν hχ hH
  have hl : 0 < Real.log (2/ε) := Real.log_pos ((lt_div_iff₀ hε).mpr (by linarith))
  have hs := Real.sq_sqrt (show 0 ≤ 8*variance ν χ H*Real.log (2/ε) by positivity)
  have he : -(allowance ν χ H ε/2)^2/(2*variance ν χ H) = -Real.log (2/ε) := by
    unfold allowance
    field_simp
    nlinarith [hs]
  rw [he,Real.exp_neg,Real.exp_log (div_pos (by norm_num) hε)]
  field_simp

theorem endpoint_high {ν H start α b target : ℝ} (hν : 0 < ν) (hH : 0 < H)
    (ht : needed ν start α H+b/denominator ν H ≤ target) :
    α+b ≤ referenceActivity ν target start H := by
  have hd := denominator_pos hν hH
  have hh : (α-start*Real.exp (-ν*H)+b)/denominator ν H ≤ target := by
    simpa only [needed,add_div] using ht
  have hh' := (div_le_iff₀ hd).mp hh
  unfold referenceActivity denominator at *
  nlinarith

theorem endpoint_low {ν H start α b target : ℝ} (hν : 0 < ν) (hH : 0 < H)
    (ht : target ≤ needed ν start α H-b/denominator ν H) :
    referenceActivity ν target start H ≤ α-b := by
  have hd := denominator_pos hν hH
  have hh : target ≤ (α-start*Real.exp (-ν*H)-b)/denominator ν H := by
    simpa only [needed,sub_div] using ht
  have hh' := (le_div_iff₀ hd).mp hh
  unfold referenceActivity denominator at *
  nlinarith

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : Unit → ℝ≥0 → Ω → ℝ}

/-- CC2.3 lower-target deadline implication. The deterministic maximum
includes both the entering and endpoint activities; initial clearance is paid. -/
theorem passage_upper (hB : BrownianFiltration μ ℱ B) {H : ℝ≥0} (hH : 0 < H)
    (ν : ℝ≥0) (hν : 0 < (ν : ℝ)) {χ ε start α target : ℝ}
    (hχ : 0 < χ) (hε : 0 < ε) (hε' : ε < 1/2) (hs : 0 ≤ start) (hT : 0 ≤ target)
    (w : Ω → C(HorizonTime (H : ℝ),ℝ))
    (he : ∀ᵐ ω ∂μ, ∀ t : HorizonTime (H : ℝ),
      w ω t = χ*(B () ⟨t,t.property.1⟩ ω-B () 0 ω))
    (hclear : allowance ν χ H ε < α-start)
    (ht : target ≤ needed ν start α H-allowance ν χ H ε/denominator ν H) :
    μ.real {ω | scalarHit α (scalarOU H.coe_nonneg ν target start (w ω))} ≤ ε := by
  let b := allowance (ν : ℝ) χ H ε
  have hb : 0 < b := allowance_pos hν hχ hH hε hε'
  have hend := endpoint_low hν hH ht
  have hcap (t : HorizonTime (H : ℝ)) : referenceActivity ν target start t ≤ α-b :=
    (scalarReference_peak ν target start t.property).trans
      (max_le (by dsimp [b]; linarith) hend)
  have hsub : {ω | scalarHit α (scalarOU H.coe_nonneg ν target start (w ω))} ≤ᵐ[μ]
      {ω | ∃ t ≤ H, b/2 ≤ |integralProcess ν χ (B ()) t ω|} := by
    filter_upwards [he] with ω hω hhit
    by_contra hn
    have hw0 : w ω ⟨0,le_rfl,H.coe_nonneg⟩ = 0 := by
      have h := hω ⟨0,le_rfl,H.coe_nonneg⟩
      change w ω ⟨0,le_rfl,H.coe_nonneg⟩ = χ*(B () 0 ω-B () 0 ω) at h
      simpa only [sub_self,mul_zero] using h
    have hw (s : HorizonTime (H : ℝ)) : |lift H.coe_nonneg ν (w ω) s| < b/2 := by
      rw [lift_noise ν χ (w ω) ω hω s]
      exact lt_of_not_ge (fun ha ↦ hn ⟨⟨s,s.property.1⟩,s.property.2,ha⟩)
    obtain ⟨t,ht'⟩ := hhit
    have hd := weighted_deviation_strict H.coe_nonneg ν hs hT (w ω) hw0 hw t
    have hc := hcap t
    linarith [(abs_lt.mp hd).2]
  have hm := ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hsub)
  have htail := weighted_tail hB hν hχ hH (half_pos hb)
  exact (hm.trans htail).trans_eq (priced_allowance hν hχ hH hε hε')

/-- CC2.3 higher-target deadline implication. The endpoint alone supplies
the required crossing margin; the actual weak-threshold hit is measured. -/
theorem passage_lower (hB : BrownianFiltration μ ℱ B) {H : ℝ≥0} (hH : 0 < H)
    (ν : ℝ≥0) (hν : 0 < (ν : ℝ)) {χ ε start α target : ℝ}
    (hχ : 0 < χ) (hε : 0 < ε) (hε' : ε < 1/2) (hs : 0 ≤ start) (hT : 0 ≤ target)
    (w : Ω → C(HorizonTime (H : ℝ),ℝ)) (hw : Measurable w)
    (he : ∀ᵐ ω ∂μ, ∀ t : HorizonTime (H : ℝ),
      w ω t = χ*(B () ⟨t,t.property.1⟩ ω-B () 0 ω))
    (ht : needed ν start α H+allowance ν χ H ε/denominator ν H ≤ target) :
    1-ε ≤ μ.real {ω | scalarHit α (scalarOU H.coe_nonneg ν target start (w ω))} := by
  let b := allowance (ν : ℝ) χ H ε
  let hit := {ω | scalarHit α (scalarOU H.coe_nonneg ν target start (w ω))}
  have hh : MeasurableSet hit := scalarHit_measurable
    (scalarOU_measurable H.coe_nonneg ν target (fun _ ↦ start) w measurable_const hw) α
  have hb : 0 < b := allowance_pos hν hχ hH hε hε'
  have hend := endpoint_high hν hH ht
  change α+b ≤ referenceActivity ν target start H at hend
  have hsub : hitᶜ ≤ᵐ[μ] {ω | ∃ t ≤ H, b/2 ≤ |integralProcess ν χ (B ()) t ω|} := by
    filter_upwards [he] with ω hω hnot
    by_contra hn
    have hw0 : w ω ⟨0,le_rfl,H.coe_nonneg⟩ = 0 := by
      have h := hω ⟨0,le_rfl,H.coe_nonneg⟩
      change w ω ⟨0,le_rfl,H.coe_nonneg⟩ = χ*(B () 0 ω-B () 0 ω) at h
      simpa only [sub_self,mul_zero] using h
    have hw' (s : HorizonTime (H : ℝ)) : |lift H.coe_nonneg ν (w ω) s| < b/2 := by
      rw [lift_noise ν χ (w ω) ω hω s]
      exact lt_of_not_ge (fun ha ↦ hn ⟨⟨s,s.property.1⟩,s.property.2,ha⟩)
    have hd := weighted_deviation_strict H.coe_nonneg ν hs hT (w ω) hw0 hw'
      ⟨H,H.coe_nonneg,le_rfl⟩
    apply hnot
    refine ⟨⟨H,H.coe_nonneg,le_rfl⟩,?_⟩
    linarith [(abs_lt.mp hd).1]
  have hm := ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hsub)
  have htail := weighted_tail hB hν hχ hH (half_pos hb)
  have hfail : μ.real hitᶜ ≤ ε :=
    (hm.trans htail).trans_eq (priced_allowance hν hχ hH hε hε')
  have hc := probReal_add_probReal_compl (μ := μ) hh
  change 1-ε ≤ μ.real hit
  linarith

end
end MindFormal.FeatureWidth
