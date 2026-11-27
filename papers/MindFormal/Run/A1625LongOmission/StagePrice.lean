/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/
import MindFormal.Tools.A946PageInterpreter.LineControls
import MindFormal.Tools.DeterministicBrownianShift.PastTube
import MindFormal.Tools.BrownianAbsorption.Anisotropic

set_option linter.style.header false
set_option linter.style.longLine false

namespace MindFormal.A1625LongOmission
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal
open BrownianAbsorption DeterministicBrownianShift DeterministicBrownianShift.Joint
open A946PageInterpreter (lineControl lineControl_primitive lineControl_energy lineControl_integral)

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ]

private def linePath (L : ℝ≥0) (c : ℝ) : C(Icc (0 : ℝ≥0) L, ℝ) :=
  ⟨fun t ↦ c * (t : ℝ≥0), by fun_prop⟩

/-- Straight control uses only the original terminal evaluation in the density.
Pairing the signs on the symmetric centered tube retains the first power of its mass. -/
theorem straight_tube_price {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B μ)
    (hm : ∀ t, Measurable (B t)) (hc : ∀ ω, Continuous (B · ω))
    {L : ℝ≥0} (hL : 0 < L) {r : ℝ} (hr : 0 < r) (c : ℝ) :
    survivalSeries (ell (L : ℝ) r) * Real.exp (-(L : ℝ) * c^2 / 2) ≤
      μ.real {ω | ∀ t ≤ L, |B t ω - c * (t : ℝ)| < r} := by
  let h := scalarBrownianFiltration hB hm
  let W := BrownianTube.horizonPath B hc L
  let D : Set C(Icc (0 : ℝ≥0) L, ℝ) := {w | ‖w‖ < r}
  have hD : MeasurableSet D := measurableSet_lt continuous_norm.measurable measurable_const
  have hW : Measurable W := BrownianTube.measurable_horizonPath hm hc L
  let A := W ⁻¹' D
  have hA : MeasurableSet A := hD.preimage hW
  let S (a : ℝ) := (fun ω ↦ W ω - linePath L a) ⁻¹' D
  have hS (a : ℝ) : S a = {ω | ∀ t ≤ L, |B t ω - a * (t : ℝ)| < r} := by
    ext ω
    change ‖W ω - linePath L a‖ < r ↔ _
    rw [ContinuousMap.norm_lt_iff _ hr]
    constructor
    · intro he t ht
      exact he ⟨t, bot_le, ht⟩
    · intro he t
      exact he t t.2.2
  have hcenter : μ.real A = survivalSeries (ell (L : ℝ) r) := by
    have hzero : linePath L 0 = 0 := by ext t; simp [linePath]
    have he : A = tube B L r := by simpa [A, S, hzero, tube] using hS 0
    rw [he, brownian_measure_tube_eq_series hB hL hr]
  have hpath : ∀ᵐ ω ∂μ, sourcePaths h L ω () = W ω := by
    filter_upwards [common_source_version h] with ω hv
    ext t
    exact hv () t
  have hprice (a : ℝ) :
      μ.real (S a) = ∫ ω in A, Real.exp (-a * B L ω - (L : ℝ) * a^2 / 2) ∂μ := by
    let f := lineControl L (fun _ : Unit ↦ -a)
    let X := linearIntegral h L f
    let Q := energy L f
    let ν := tilt μ X Q
    have hQ : (Q : ℝ) = (L : ℝ) * a^2 := by
      simp [Q, f, lineControl_energy]
    have hX : (X : Ω → ℝ) =ᵐ[μ] fun ω ↦ -a * B L ω := by
      simpa [X, f, h] using lineControl_integral h L (fun _ : Unit ↦ -a)
    have hgauss : HasLaw X (gaussianReal 0 Q) μ := by
      simpa only [X, Q, linearIntegral_eq] using integral_hasLaw h L f
    let F : C(Icc (0 : ℝ≥0) L, ℝ) → C(Icc (0 : ℝ≥0) L, ℝ) :=
      fun x ↦ x - linePath L a
    have hF : Measurable F := measurable_id.sub_const _
    have hl := ((((corrected_paths_law h L f).comp (measurable_pi_apply ())).comp hF).measure_mem_eq hD)
    have hright : ((fun ω ↦ F (sourcePaths h L ω ())) ⁻¹' D) =ᵐ[μ] S a :=
      hpath.mono fun ω hw ↦ by
        change (F (sourcePaths h L ω ()) ∈ D) = (W ω - linePath L a ∈ D)
        rw [hw]
    have hleft : ((fun ω ↦ F (correctedPaths h L f ω ())) ⁻¹' D) =ᵐ[ν] A := by
      filter_upwards [(tilt_equivalent hgauss).1.ae_le hpath] with ω hw
      have he : F (correctedPaths h L f ω ()) = W ω := by
        ext t
        change continuousSource h () t ω - primitive L f () t - a * (t : ℝ≥0) =
          W ω t
        rw [lineControl_primitive _ _ _ _ t.2.2, ← hw]
        change continuousSource h () t ω - -a * (t : ℝ≥0) - a * (t : ℝ≥0) =
          continuousSource h () t ω
        ring
      change (F (correctedPaths h L f ω ()) ∈ D) = (W ω ∈ D)
      rw [he]
    change ν ((fun ω ↦ F (correctedPaths h L f ω ())) ⁻¹' D) =
      μ ((fun ω ↦ F (sourcePaths h L ω ())) ⁻¹' D) at hl
    rw [measure_congr hleft, measure_congr hright] at hl
    have hν : ν.real A = ∫ ω in A, density X Q ω ∂μ := by
      dsimp only [ν, Measure.real, tilt]
      rw [withDensity_apply _ hA]
      exact (integral_eq_lintegral_of_nonneg_ae
        (.of_forall fun ω ↦ (density_pos X Q ω).le)
        (integrable_density hgauss).integrableOn.aestronglyMeasurable).symm
    rw [← show ν.real A = μ.real (S a) from congrArg ENNReal.toReal hl, hν]
    apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae hX] with ω hx
    rw [density, hx, hQ]
  have hsym : μ.real (S (-c)) = μ.real (S c) := by
    have hmNeg (t : ℝ≥0) : Measurable (fun ω ↦ -B t ω) := (hm t).neg
    have hneg := hB.neg.toIsPreBrownianReal.hasLaw_gaussianLimit
      (Measurable.of_eval hmNeg).aemeasurable
    have hpos := hB.toIsPreBrownianReal.hasLaw_gaussianLimit
      (Measurable.of_eval hm).aemeasurable
    have hd : IdentDistrib (fun ω ↦ -W ω) W μ μ :=
      ⟨hW.neg.aemeasurable, hW.aemeasurable, BrownianTube.map_horizonPath_eq
        hmNeg hm (fun ω ↦ (hc ω).neg) hc (hneg.map_eq.trans hpos.map_eq.symm) L⟩
    have heq := (hd.comp (measurable_id.sub_const (linePath L c))).measure_mem_eq hD
    have hv : {ω | -W ω - linePath L c ∈ D} = S (-c) := by
      ext ω
      change ‖-W ω - linePath L c‖ < r ↔ ‖W ω - linePath L (-c)‖ < r
      rw [show linePath L (-c) = -(linePath L c) from by ext t; simp [linePath, neg_mul]]
      rw [sub_neg_eq_add, ← neg_add_eq_sub, ← neg_add, norm_neg, add_comm (linePath L c)]
    change μ {ω | -W ω - linePath L c ∈ D} = μ (S c) at heq
    rw [hv] at heq
    exact congrArg ENNReal.toReal heq
  have hint (a : ℝ) :
      IntegrableOn (fun ω ↦ Real.exp (-a * B L ω - (L : ℝ) * a^2 / 2)) A μ := by
    let f := lineControl L (fun _ : Unit ↦ -a)
    have hf : HasLaw (linearIntegral h L f)
        (gaussianReal 0 (energy L f)) μ := by
      simpa only [linearIntegral_eq] using integral_hasLaw h L f
    apply (integrable_density hf).integrableOn.congr
    filter_upwards [ae_restrict_of_ae (lineControl_integral h L (fun _ : Unit ↦ -a))]
      with ω hw
    simpa [f, h, density, lineControl_energy] using
      congrArg (fun x : ℝ ↦ Real.exp (x - (energy L f : ℝ) / 2)) hw
  have hconst : IntegrableOn (fun _ : Ω ↦ 2 * Real.exp (-(L : ℝ) * c^2 / 2)) A μ :=
    integrableOn_const (measure_ne_top _ _)
  have hav := setIntegral_mono_on hconst ((hint c).add (hint (-c))) hA (by
    intro ω _
    have h₁ := Real.add_one_le_exp (-c * B L ω)
    have h₂ := Real.add_one_le_exp (c * B L ω)
    have he : 2 ≤ Real.exp (-c * B L ω) + Real.exp (c * B L ω) := by linarith
    have hp := mul_le_mul_of_nonneg_right he
      (Real.exp_pos (-(L : ℝ) * c^2 / 2)).le
    rw [add_mul, ← Real.exp_add, ← Real.exp_add] at hp
    simp only [Pi.add_apply, neg_neg, neg_sq]
    convert hp using 4 <;> ring)
  simp only [Pi.add_apply] at hav
  rw [integral_add (hint c) (hint (-c)), ← hprice c, ← hprice (-c), hsym,
    integral_const, measureReal_def, Measure.restrict_apply_univ, ← measureReal_def,
    smul_eq_mul, hcenter] at hav
  rw [← hS c]
  linarith

variable {I : Type*} [Fintype I] {ℱ : Filtration ℝ≥0 mΩ}
  {B : I → ℝ≥0 → Ω → ℝ}

/-- The measurable closed tube is tested at rational elapsed times. -/
def tubeGrid (L : ℝ≥0) (G a : I → ℝ) (h : ℝ) : Set (I → ℝ≥0 → ℝ) :=
  pastShiftedGrid (fun i t w ↦ w i t) L G (fun i t ↦ a i * t) h

omit [Fintype I] in
private theorem mem_tubeGrid {L : ℝ≥0} {G a : I → ℝ} {h : ℝ} {w : I → ℝ≥0 → ℝ} :
    w ∈ tubeGrid L G a h ↔ ∀ i, ∀ q : ℚ, 0 ≤ (q : ℝ) → (q : ℝ) ≤ L →
      |G i * w i (Real.toNNReal (q : ℝ)) - a i * (q : ℝ)| ≤ h :=
  Iff.rfl

omit [Fintype I] in
private theorem tubeGrid_measurable [Countable I] (L : ℝ≥0) (G a : I → ℝ) (h : ℝ) :
    MeasurableSet (tubeGrid L G a h) := by
  simp only [tubeGrid, pastShiftedGrid, ofPred_forall]
  refine MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun q ↦
    MeasurableSet.iInter fun _ ↦ MeasurableSet.iInter fun _ ↦ ?_
  have he : Measurable (fun w : I → ℝ≥0 → ℝ ↦ w i (Real.toNNReal (q : ℝ))) :=
    (measurable_pi_apply (Real.toNNReal (q : ℝ))).comp (measurable_pi_apply i)
  exact measurableSet_le ((he.const_mul (G i)).sub_const (a i * q)).abs measurable_const

omit [IsProbabilityMeasure μ] [Fintype I] in
theorem future_grid_measurable [Countable I] (hB : BrownianFiltration μ ℱ B)
    (s L : ℝ≥0) (G a : I → ℝ) (h : ℝ) :
    MeasurableSet[ℱ (s + L)] (BrownianFiltration.future B s ⁻¹' tubeGrid L G a h) := by
  let : MeasurableSpace Ω := ℱ (s + L)
  simp only [tubeGrid, pastShiftedGrid, ofPred_forall, preimage_iInter]
  refine MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun q ↦
    MeasurableSet.iInter fun _ ↦ MeasurableSet.iInter fun hq ↦ ?_
  have ht : Real.toNNReal (q : ℝ) ≤ L := Real.toNNReal_le_iff_le_coe.mpr hq
  have hs : s + Real.toNNReal (q : ℝ) ≤ s + L := add_le_add (le_refl s) ht
  have hm₁ := BrownianFiltration.measurable_le (mΩ := mΩ) hB i hs
  have hm₂ := BrownianFiltration.measurable_le (mΩ := mΩ) hB i
    (show s ≤ s + L from le_self_add)
  exact measurableSet_le (((hm₁.sub hm₂).const_mul (G i)).sub_const (a i * q)).abs measurable_const

omit [IsProbabilityMeasure μ] [Fintype I] in
theorem future_grid_allTime [Countable I] (hB : BrownianFiltration μ ℱ B)
    (s L : ℝ≥0) (G a : I → ℝ) (h : ℝ) :
    ∀ᵐ ω ∂μ, BrownianFiltration.future B s ω ∈ tubeGrid L G a h →
      ∀ i t, t ≤ L → |G i * BrownianFiltration.future B s ω i t - a i * (t : ℝ)| ≤ h := by
  filter_upwards [ae_all_iff.mpr fun i ↦ (hB.brownian i).cont] with ω hc hw
  let f (i : I) (t : ℝ≥0) := G i * BrownianFiltration.future B s ω i t - a i * (t : ℝ)
  have hf : ∀ i, Continuous (f i) := by
    intro i
    exact (((hc i).comp (continuous_const.add continuous_id)).sub continuous_const).const_mul _
      |>.sub (NNReal.continuous_coe.const_mul _)
  have hg : f ∈ rationalTube L 1 h := by
    intro i q hq₀ hq
    simpa only [f, one_mul, Real.coe_toNNReal _ hq₀] using mem_tubeGrid.mp hw i q hq₀ hq
  simpa only [one_mul, f] using rationalTube_allTime hf hg

/-- The exact exponential payment in each coordinate uses the given radius and slope. -/
def gridPrice (L : ℝ≥0) (G a : I → ℝ) (h : ℝ) : ℝ :=
  (8 / (3 * Real.pi)) ^ Fintype.card I *
    Real.exp (-(L : ℝ) * ∑ i, (Real.pi^2 * (G i)^2 / (8 * h^2) + (a i)^2 / (2 * (G i)^2)))

theorem gridPrice_pos (L : ℝ≥0) (G a : I → ℝ) (h : ℝ) :
    0 < gridPrice L G a h := by
  unfold gridPrice
  positivity

private theorem gridPrice_product (L : ℝ≥0) (G a : I → ℝ) {h : ℝ}
    (hh : 0 < h) (hG : ∀ i, 0 < G i) :
    gridPrice L G a h =
      ∏ i, (8 / (3 * Real.pi)) * Real.exp (-(ell (L : ℝ) (h / G i))) *
        Real.exp (-(L : ℝ) * (a i / G i)^2 / 2) := by
  unfold gridPrice
  simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
  rw [← Real.exp_sum, ← Real.exp_sum, mul_assoc, ← Real.exp_add]
  congr 2
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  unfold ell
  field_simp [hh.ne', (hG i).ne']
  ring

private theorem full_grid_price (hB : BrownianFiltration μ ℱ B) {L : ℝ≥0} (hL : 0 < L)
    (G a : I → ℝ) {h : ℝ} (hh : 0 < h) (hG : ∀ i, 0 < G i) :
    gridPrice L G a h ≤ μ.real ((fun ω i t ↦ B i t ω) ⁻¹' tubeGrid L G a h) := by
  let W := continuousSource hB
  let C (i : I) := tube (fun t ω ↦ W i t ω - (a i / G i) * (t : ℝ)) L (h / G i)
  have hc (i : I) : ∀ ω, Continuous (W i · ω) := continuousSource_continuous hB i
  have hm (i : I) (t : ℝ≥0) : Measurable (W i t) := continuousSource_measurable hB i t
  have hi : iIndepFun (fun i ω t ↦ W i t ω) μ := hB.joint_independent.congr fun i ↦ by
    filter_upwards [common_source_version hB] with ω hω
    exact funext fun t ↦ (hω i t).symm
  have hC (i : I) : MeasurableSet[MeasurableSpace.comap (fun ω t ↦ W i t ω) inferInstance] (C i) := by
    let : MeasurableSpace Ω := MeasurableSpace.comap (fun ω t ↦ W i t ω) inferInstance
    apply measurableSet_tube _ (fun ω ↦ (hc i ω).sub (NNReal.continuous_coe.const_mul _))
    intro t
    exact ((measurable_pi_apply t).comp
      (show Measurable (fun ω t ↦ W i t ω) from Measurable.of_comap_le le_rfl)).sub_const _
  have hprice (i : I) :
      (8 / (3 * Real.pi)) * Real.exp (-ell (L : ℝ) (h / G i)) *
        Real.exp (-(L : ℝ) * (a i / G i)^2 / 2) ≤ μ.real (C i) := by
    have ha := ell_pos (show (0 : ℝ) < L by exact_mod_cast hL) (div_pos hh (hG i))
    have he : Real.exp (-9 * ell (L : ℝ) (h / G i)) ≤ Real.exp (-ell (L : ℝ) (h / G i)) :=
      Real.exp_le_exp.mpr (by linarith)
    have hc : (8 / (3 * Real.pi)) * Real.exp (-ell (L : ℝ) (h / G i)) ≤
        lowerFactor (ell (L : ℝ) (h / G i)) := by
      unfold lowerFactor
      have hp := Real.pi_pos
      calc
        _ = (4 / Real.pi) *
          (Real.exp (-ell (L : ℝ) (h / G i)) - Real.exp (-ell (L : ℝ) (h / G i)) / 3) := by
            field_simp
            ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    refine (mul_le_mul_of_nonneg_right (hc.trans (lowerFactor_le_series ha))
      (Real.exp_pos _).le).trans ?_
    exact straight_tube_price (hB.brownian i).toIsPreBrownianReal.isBrownianReal_mk
      (hm i) (continuousSource_continuous hB i) hL (div_pos hh (hG i)) _
  have hsub : (⋂ i, C i) ≤ᵐ[μ] ((fun ω i t ↦ B i t ω) ⁻¹' tubeGrid L G a h) := by
    filter_upwards [common_source_version hB] with ω hv hw
    change (fun i t ↦ B i t ω) ∈ tubeGrid L G a h
    apply mem_tubeGrid.mpr
    intro i q hq₀ hq
    have ht : Real.toNNReal (q : ℝ) ≤ L := Real.toNNReal_le_iff_le_coe.mpr hq
    have hp := mem_iInter.mp hw i (Real.toNNReal (q : ℝ)) ht
    change |W i (Real.toNNReal (q : ℝ)) ω - (a i / G i) * (Real.toNNReal (q : ℝ) : ℝ)| <
      h / G i at hp
    rw [Real.coe_toNNReal _ hq₀, show W i (Real.toNNReal (q : ℝ)) ω = _ from hv i _] at hp
    have hmul := (lt_div_iff₀ (hG i)).mp hp
    have he : (W i (Real.toNNReal (q : ℝ)) ω - (a i / G i) * (q : ℝ)) * G i =
        G i * B i (Real.toNNReal (q : ℝ)) ω - a i * (q : ℝ) := by
      rw [show W i (Real.toNNReal (q : ℝ)) ω = _ from hv i _]
      field_simp [(hG i).ne']
    rw [← he, abs_mul, abs_of_pos (hG i), show W i (Real.toNNReal (q : ℝ)) ω = _ from hv i _]
    exact hmul.le
  calc
    _ ≤ ∏ i, μ.real (C i) := by
      rw [gridPrice_product L G a hh hG]
      exact Finset.prod_le_prod₀ (fun i _ ↦ by positivity) (fun i _ ↦ hprice i)
    _ = μ.real (⋂ i, C i) := by
      rw [Measure.real, hi.meas_iInter hC, ENNReal.toReal_prod]
      rfl
    _ ≤ _ := ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hsub)

/-- The same single-stage price applies on every event in the full entering information. -/
theorem future_grid_price (hB : BrownianFiltration μ ℱ B) (s : ℝ≥0)
    {L : ℝ≥0} (hL : 0 < L) (G a : I → ℝ) {h : ℝ} (hh : 0 < h) (hG : ∀ i, 0 < G i)
    {A : Set Ω} (hA : MeasurableSet[ℱ s] A) :
    ENNReal.ofReal (gridPrice L G a h) * μ A ≤
      μ (A ∩ BrownianFiltration.future B s ⁻¹' tubeGrid L G a h) := by
  let T := tubeGrid L G a h
  have hT : MeasurableSet T := tubeGrid_measurable L G a h
  have hm : MeasurableSet[MeasurableSpace.comap (BrownianFiltration.future B s) inferInstance]
      (BrownianFiltration.future B s ⁻¹' T) := ⟨T, hT, rfl⟩
  rw [((hB.future_indep s).symm.indepSet_of_measurableSet hA hm).measure_inter_eq_mul]
  rw [mul_comm (μ A)]
  gcongr
  have he : μ (BrownianFiltration.future B s ⁻¹' T) =
      μ ((fun ω i t ↦ B i t ω) ⁻¹' T) := by
    rw [← Measure.map_apply (hB.measurable_future s) hT,
      ← Measure.map_apply (Measurable.of_eval fun i ↦ Measurable.of_eval (hB.measurable i)) hT,
      hB.map_future s, hB.map_paths]
  rw [he, ← ENNReal.ofReal_toReal (measure_ne_top _ _)]
  exact ENNReal.ofReal_le_ofReal (full_grid_price hB hL G a hh hG)

end
end MindFormal.A1625LongOmission
