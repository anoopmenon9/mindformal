import MindFormal.Tools.CompanionNativeSupport.SourceSplit
import MindFormal.Tools.A773ChangeOfMeasure.PolarPair
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.CompanionNativeSupport
noncomputable section
open Set MeasureTheory ProbabilityTheory A699Shared A773ChangeOfMeasure
open DeterministicBrownianShift.Joint
open scoped NNReal ENNReal

variable {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
  {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›} {B : Unit → ℝ≥0 → Ω → ℝ}

/-- An affine private Brownian endpoint has no atoms at positive time,
even after adding an arbitrary fixed continuous score path. -/
theorem affine_endpoint_atom (hB : BrownianFiltration μ ℱ B) (H : ℝ≥0)
    {G : ℝ} (hG : 0 < G) (f : C(HorizonTime (H : ℝ), ℝ))
    (t : HorizonTime (H : ℝ)) (ht : 0 < (t : ℝ)) (a : ℝ) :
    μ {ω | (f + loadedCompactPath G H (sourcePaths hB H ω ())) t = a} = 0 := by
  let Φ := fun w : C(Icc (0 : ℝ≥0) H, ℝ) ↦ (f + loadedCompactPath G H w) t
  have hm : Measurable Φ := (ContinuousMap.measurable_eval t).comp
    (measurable_const.add (loadedCompactPath_measurable G H))
  apply source_functional_atom_null hB H Φ hm a
  intro w r s hrs hr hs
  have he (v : ℝ) : Φ (w + compactLinearPath H v) = Φ w + G * v * (t : ℝ) := by
    simp only [Φ,ContinuousMap.add_apply,loadedCompactPath,ContinuousMap.coe_mk,
      compactLinearPath,NNReal.coe_zero]
    change f t + G * ((w ⟨⟨t,t.property.1⟩,bot_le,t.property.2⟩ + v*(t : ℝ)) -
      (w ⟨0,bot_le,bot_le⟩ + v*0)) =
        f t + G*(w ⟨⟨t,t.property.1⟩,bot_le,t.property.2⟩-w ⟨0,bot_le,bot_le⟩) +
          G*v*(t : ℝ)
    ring
  rw [he] at hr hs
  have hh : 0 < G * (s-r) * (t : ℝ) := mul_pos (mul_pos hG (sub_pos.mpr hrs)) ht
  nlinarith

/-- A first hit determined by the other sources cannot coincide with
the first hit of an affine private Brownian score. Arbitrary dependence
within the complementary bank is allowed. -/
theorem independent_affine_hits (hB : BrownianFiltration μ ℱ B) (H : ℝ≥0)
    (R : Ω → X) (hmR : Measurable R)
    (hind : IndepFun R (fun ω ↦ sourcePaths hB H ω ()) μ)
    (g f : X → C(HorizonTime (H : ℝ), ℝ)) (hmg : Measurable g) (hmf : Measurable f)
    (α : ℝ) (hg0 : ∀ x, g x ⟨0, le_rfl, H.coe_nonneg⟩ < α)
    (hf0 : ∀ x, f x ⟨0, le_rfl, H.coe_nonneg⟩ < α) {G : ℝ} (hG : 0 < G) :
    μ {ω | compactFirstHit H.coe_nonneg α (g (R ω)) =
      compactFirstHit H.coe_nonneg α
        (f (R ω) + loadedCompactPath G H (sourcePaths hB H ω ())) ∧
      compactFirstHit H.coe_nonneg α (g (R ω)) ≤ H} = 0 := by
  let Y := C(Icc (0 : ℝ≥0) H, ℝ)
  let Z : Ω → X × Y := fun ω ↦ (R ω,sourcePaths hB H ω ())
  let A : Set (X × Y) := {p | compactFirstHit H.coe_nonneg α (g p.1) =
    compactFirstHit H.coe_nonneg α (f p.1 + loadedCompactPath G H p.2) ∧
      compactFirstHit H.coe_nonneg α (g p.1) ≤ H}
  have hmV : Measurable (fun ω ↦ sourcePaths hB H ω ()) :=
    (measurable_pi_apply ()).comp (sourcePaths_measurable hB H)
  have hg := (compactFirstHit_measurable H.coe_nonneg α).comp hmg
  have hf : Measurable (fun p : X × Y ↦ compactFirstHit H.coe_nonneg α
      (f p.1 + loadedCompactPath G H p.2)) :=
    (compactFirstHit_measurable H.coe_nonneg α).comp
      ((hmf.comp measurable_fst).add ((loadedCompactPath_measurable G H).comp measurable_snd))
  have hA : MeasurableSet A :=
    (measurableSet_eq_fun (hg.comp measurable_fst) hf).inter
      (measurableSet_le (hg.comp measurable_fst) measurable_const)
  have hlaw : μ.map Z = (μ.map R).prod (μ.map (fun ω ↦ sourcePaths hB H ω ())) :=
    (indepFun_iff_map_prod_eq_prod_map_map hmR.aemeasurable hmV.aemeasurable).mp hind
  change μ (Z ⁻¹' A) = 0
  rw [← Measure.map_apply (hmR.prodMk hmV) hA,hlaw,Measure.prod_apply hA]
  refine (lintegral_congr fun x ↦ ?_).trans lintegral_zero
  by_cases hx : compactFirstHit H.coe_nonneg α (g x) ≤ H
  · obtain ⟨t,ht,_,_⟩ := compactFirstHit_attained H α (g x) hx
    have htp : 0 < (t : ℝ) := by
      by_contra hn
      have ht0 : t = ⟨0,le_rfl,H.coe_nonneg⟩ :=
        Subtype.ext (le_antisymm (le_of_not_gt hn) t.property.1)
      have hz : compactFirstHit H.coe_nonneg α (g x) = 0 := by
        simpa only [ht0,horizonClock,Real.toNNReal_zero,ENNReal.coe_zero] using ht
      exact (not_le.mpr (hg0 x)) ((compactFirstHit_zero_iff H.coe_nonneg α (g x)).mp hz)
    have hme : Measurable (fun v : Y ↦ (f x + loadedCompactPath G H v) t) :=
      (ContinuousMap.measurable_eval t).comp
        (measurable_const.add (loadedCompactPath_measurable G H))
    apply measure_mono_null (t := {v | (f x + loadedCompactPath G H v) t = α})
    · intro v hv
      have hh : compactFirstHit H.coe_nonneg α (f x + loadedCompactPath G H v) =
          horizonClock t := hv.1.symm.trans ht
      apply compactFirstHit_eq_level H α _ _ t hh
      simpa only [ContinuousMap.add_apply,loadedCompactPath_zero_at,add_zero] using hf0 x
    · rw [Measure.map_apply hmV (measurableSet_eq_fun hme measurable_const)]
      exact affine_endpoint_atom hB H hG (f x) t htp α
  · apply measure_mono_null (t := ∅) _ measure_empty
    intro v hv
    exact absurd hv.2 hx

end
end MindFormal.CompanionNativeSupport
