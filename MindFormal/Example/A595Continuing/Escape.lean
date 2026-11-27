import MindFormal.Example.A595Continuing.Template
import MindFormal.Example.UnconfinedLearning.EnteringContrast
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 256

/-! ST13--ST14 on the full residual-current constructor, followed by the
moment-free invariant obstruction. In particular the entering bit, pulse
and both refractory durations are never replaced by their empty values.
The Gaussian distribution is derived from the original finite source law.
-/
namespace MindFormal.A595Continuing
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators

open UnconfinedLearning (Coord contrast valueCoord contrastVariance)

def currentContrast (s : State) : ℝ := contrast (s.1 ()).1.val

theorem currentContrast_measurable : Measurable currentContrast :=
  UnconfinedLearning.contrast_measurable.comp
    (measurable_subtype_coe.comp (((measurable_pi_apply ()).comp measurable_fst).fst))

def sourceContrast (ε : ℝ) (t : ℝ≥0) (w : Source) : ℝ :=
  ε * ((w (.inl (valueCoord 0)) t - w (.inl (valueCoord 0)) 0) -
    (w (.inl (valueCoord 1)) t - w (.inl (valueCoord 1)) 0)/2)

theorem sourceContrast_measurable (ε : ℝ) (t : ℝ≥0) :
    Measurable (sourceContrast ε t) := by
  unfold sourceContrast
  fun_prop

variable {Ω : Type*} [MeasurableSpace Ω]

theorem driver_value (ε : ℝ) (hε : 0 < ε) (G : EquationGround Ω Coord)
    (complete : CompletedEquationGround G) (H : ℝ≥0) (w : Source)
    (t : HorizonTime (H : ℝ)) (b : Fin 2) :
    (program .escape ε hε G complete H).driver w () t (valueCoord b) =
      ε * (w (.inl (valueCoord b)) ⟨t,t.property.1⟩ - w (.inl (valueCoord b)) 0) := by
  change (∑ j : Coord, (UnconfinedLearning.mind ε).amplitude (0,0,0) (valueCoord b) j *
    (w (.inl j) ⟨t,t.property.1⟩ - w (.inl j) 0)) = _
  simp [UnconfinedLearning.mind, valueCoord]

/-- Both original III writers cancel only in the contrast. The ordinary
activity regulator remains in the residual solution; value rows have none. -/
theorem residual_contrast (ε : ℝ) (hε : 0 < ε) (G : EquationGround Ω Coord)
    (complete : CompletedEquationGround G) (H : ℝ≥0) (s : State) (w : Source)
    (t : HorizonTime (H : ℝ)) :
    let R := (program .escape ε hε G complete H).residual (s,w)
    contrast (R.path () t).val = currentContrast s + sourceContrast ε ⟨t,t.property.1⟩ w := by
  let R := (program .escape ε hε G complete H).residual (s,w)
  have h0 := R.coordinate_equation () t (valueCoord 0)
  have h1 := R.coordinate_equation () t (valueCoord 1)
  have hi : (∫ r in (0 : ℝ)..(t : ℝ), R.forcing () r (valueCoord 0)) =
      (∫ r in (0 : ℝ)..(t : ℝ), R.forcing () r (valueCoord 1)) / 2 := by
    rw [← intervalIntegral.integral_div]
    apply intervalIntegral.integral_congr
    intro r _
    have h := UnconfinedLearning.writer_cancellation ε (R.input R.history () r)
      (R.pulse R.history () r)
      ((R.memberResponse R.history ()).IccExtend R.equations.horizon_nonneg r)
    change R.forcing () r (valueCoord 0) - R.forcing () r (valueCoord 1) / 2 = 0 at h
    linarith
  have hd b : (R.equations.member ()).driver t (valueCoord b) =
      ε * (w (.inl (valueCoord b)) ⟨t,t.property.1⟩ - w (.inl (valueCoord b)) 0) :=
    driver_value ε hε G complete H w t b
  rw [hi, hd 0] at h0
  rw [hd 1] at h1
  simp [ResidualGroupData.push, valueCoord, mindFloor] at h0 h1
  change R.memberResponse R.history () t (valueCoord 0) -
    R.memberResponse R.history () t (valueCoord 1) / 2 =
    (R.equations.member ()).start.val (valueCoord 0) -
    (R.equations.member ()).start.val (valueCoord 1) / 2 + sourceContrast ε ⟨t,t.property.1⟩ w
  dsimp only [sourceContrast, valueCoord]
  linear_combination h0 - h1 / 2

theorem update_contrast (ε : ℝ) (hε : 0 < ε) (G : EquationGround Ω Coord)
    (complete : CompletedEquationGround G) (H : ℝ≥0) (s : State) (w : Source) :
    currentContrast ((program .escape ε hε G complete H).update (s,w)) =
      currentContrast s + sourceContrast ε H w :=
  residual_contrast ε hε G complete H s w ⟨H,H.coe_nonneg,le_rfl⟩

theorem sourceContrast_law (ε : ℝ) (hε : 0 < ε) (G : EquationGround Ω Coord)
    (complete : CompletedEquationGround G) (H : ℝ≥0) :
    HasLaw (sourceContrast ε H) (gaussianReal 0 (contrastVariance ε H))
      (freshLaw .escape ε hε G complete) := by
  let W := nativeWorld .escape ε G false
  have hm : Measurable (fun ω ↦ (W.world.sources ω : Source)) :=
    W.world.sourceLaw.continuousSources_measurable complete
  have hn : HasLaw (fun ω ↦ sourceContrast ε H (W.world.sources ω))
      (gaussianReal 0 (contrastVariance ε H)) G.μ := by
    apply (UnconfinedLearning.contrast_increment_law ε G 0 H).congr
    filter_upwards [W.world.sourceLaw.continuousSources_eq] with ω he
    have h0 b : W.world.sources ω (.inl (valueCoord b)) 0 = G.brownian (valueCoord b) 0 ω :=
      he _ _
    have hH b : W.world.sources ω (.inl (valueCoord b)) H = G.brownian (valueCoord b) H ω :=
      he _ _
    simp only [sourceContrast, h0, hH, zero_add, UnconfinedLearning.brownian]
    have hs : Real.sqrt (5/4 : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
    field_simp [hs]
    ring
  refine ⟨(sourceContrast_measurable ε H).aemeasurable, ?_⟩
  change (G.μ.map W.world.sources).map (sourceContrast ε H) = _
  rw [Measure.map_map (sourceContrast_measurable ε H) hm]
  exact hn.map_eq

/-- A hypothetical invariant of the full current-state transition would
make its real contrast invariant under fresh nondegenerate Gaussian addition.
Characteristic-function continuity contradicts this for EVERY probability,
including those with no first or second moment. -/
theorem no_invariant (ε : ℝ) (hε : 0 < ε) (G : EquationGround Ω Coord)
    (complete : CompletedEquationGround G) (H : ℝ≥0) (hH : 0 < H)
    (π : Measure State) [IsProbabilityMeasure π] :
    ¬ (program .escape ε hε G complete H).Invariant (freshLaw .escape ε hε G complete) π := by
  let P := program .escape ε hε G complete H
  let ν : Measure Source := freshLaw .escape ε hε G complete
  have : IsProbabilityMeasure ν := freshLaw_probability .escape ε hε G complete
  have hi : IndepFun (fun p : State × Source ↦ currentContrast p.1)
      (fun p ↦ sourceContrast ε H p.2) (π.prod ν) :=
    indepFun_prod currentContrast_measurable (sourceContrast_measurable ε H)
  have hY : HasLaw (fun p : State × Source ↦ sourceContrast ε H p.2)
      (gaussianReal 0 (contrastVariance ε H)) (π.prod ν) :=
    (sourceContrast_law ε hε G complete H).comp
      (measurePreserving_snd (μ := π) (ν := ν)).hasLaw
  have hv : 0 < contrastVariance ε H := by
    change 0 < 5*ε^2*(H:ℝ)/4
    positivity
  have hn := not_identDistrib_add_gaussian
    (currentContrast_measurable.comp measurable_fst).aemeasurable hi hY hv
  intro hπ
  have hd : IdentDistrib P.update Prod.fst (π.prod ν) (π.prod ν) := by
    refine ⟨P.update_measurable.aemeasurable, measurable_fst.aemeasurable, ?_⟩
    rw [P.invariant_update ν π hπ, Measure.map_fst_prod, measure_univ, one_smul]
  apply hn
  convert (hd.symm.comp currentContrast_measurable) using 1
  funext p
  exact (update_contrast ε hε G complete H p.1 p.2).symm

end
end MindFormal.A595Continuing
