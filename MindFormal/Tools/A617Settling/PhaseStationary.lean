import MindFormal.Tools.A617Settling.ConstantAverages
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.Prod
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

/-! Averaging a unit-shift component over its phase produces an invariant
probability for every real time. The native semiflow may project immediate
events at time zero; no identity-at-zero premise is imposed. -/
namespace MindFormal.A617Settling.FlowAverage
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal
attribute [local instance] Classical.propDecidable Classical.decEq
variable {S : Type*} [MeasurableSpace S]

def unitPhase : Measure ℝ := volume.restrict (Ioc 0 1)

instance unitPhase_probability : IsProbabilityMeasure unitPhase :=
  ⟨by simp [unitPhase, Real.volume_Ioc]⟩

def phaseLaw (F : ℝ≥0 → S → S) (ρ : Measure S) : Measure S :=
  (unitPhase.prod ρ).map (fun p ↦ F p.1.toNNReal p.2)

theorem phase_map_measurable {F : ℝ≥0 → S → S}
    (hm : Measurable (fun p : ℝ≥0 × S ↦ F p.1 p.2)) :
    Measurable (fun p : ℝ × S ↦ F p.1.toNNReal p.2) :=
  hm.comp (measurable_fst.real_toNNReal.prodMk measurable_snd)

theorem phaseLaw_probability {F : ℝ≥0 → S → S} {ρ : Measure S}
    [IsProbabilityMeasure ρ] (hm : Measurable (fun p : ℝ≥0 × S ↦ F p.1 p.2)) :
    IsProbabilityMeasure (phaseLaw F ρ) :=
  (Measure.isProbabilityMeasure_map_iff (phase_map_measurable hm).aemeasurable).mpr
    inferInstance

theorem phaseLaw_integral {F : ℝ≥0 → S → S} {ρ : Measure S}
    [IsProbabilityMeasure ρ] (hm : Measurable (fun p : ℝ≥0 × S ↦ F p.1 p.2))
    {f : S → ℝ} (hf : Measurable f) {C : ℝ} (hb : ∀ x, |f x| ≤ C) :
    (∫ x, f x ∂phaseLaw F ρ) = ∫ t in 0..1, ∫ x, f (F t.toNNReal x) ∂ρ := by
  rw [phaseLaw, integral_map (phase_map_measurable hm).aemeasurable hf.aestronglyMeasurable]
  rw [integral_prod]
  · exact (intervalIntegral.integral_of_le zero_le_one).symm
  · exact Integrable.of_bound (hf.comp (phase_map_measurable hm)).aestronglyMeasurable C
      (.of_forall fun p ↦ by simpa only [Real.norm_eq_abs] using hb (F p.1.toNNReal p.2))

theorem periodic_halfline_integral (J : ℝ≥0 → ℝ)
    (hp : ∀ t, J (t + 1) = J t) (c : ℝ≥0) :
    (∫ t in 0..1, J (t.toNNReal+c)) = ∫ t in 0..1, J t.toNNReal := by
  have hn (t : ℝ≥0) (n : ℕ) : J (t+n) = J t := by
    induction n with
    | zero => simp
    | succ n ih => simpa only [Nat.cast_add, Nat.cast_one, ← add_assoc, hp] using ih
  let g : ℝ → ℝ := fun t ↦ J ⟨Int.fract t, Int.fract_nonneg t⟩
  have hg : Function.Periodic g 1 := fun t ↦ by simp [g, Int.fract_add_one]
  have he (t : ℝ) (ht : 0 ≤ t) : g t = J t.toNNReal := by
    have hh : (⟨Int.fract t, Int.fract_nonneg t⟩ : ℝ≥0) + (⌊t⌋₊ : ℕ) =
        t.toNNReal := by
      apply Subtype.ext
      change Int.fract t + (⌊t⌋₊ : ℝ) = (t.toNNReal : ℝ)
      rw [Real.coe_toNNReal t ht, natCast_floor_eq_intCast_floor ht]
      exact Int.fract_add_floor t
    rw [← hh, hn]
  calc
    _ = ∫ t in 0..1, g (t+c) := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [uIcc_of_le (show (0 : ℝ) ≤ 1 by norm_num)] at ht
      have ht0 : 0 ≤ t := ht.1
      change J (t.toNNReal+c) = g (t+(c : ℝ))
      rw [he _ (add_nonneg ht0 c.coe_nonneg)]
      congr 1
      apply Subtype.ext
      change (t.toNNReal : ℝ)+(c : ℝ) = ((t+(c : ℝ)).toNNReal : ℝ)
      rw [Real.coe_toNNReal _ ht0, Real.coe_toNNReal _ (add_nonneg ht0 c.coe_nonneg)]
    _ = ∫ t in (c : ℝ)..(c : ℝ)+1, g t := by
      simpa only [zero_add, add_comm (1 : ℝ)] using
        (intervalIntegral.integral_comp_add_right g (c : ℝ) (a := 0) (b := 1))
    _ = ∫ t in 0..1, g t := by simpa using hg.intervalIntegral_add_eq c 0
    _ = _ := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [uIcc_of_le (show (0 : ℝ) ≤ 1 by norm_num)] at ht
      exact he t ht.1

theorem phaseLaw_preserves [MeasurableSpace.CountablyGenerated S]
    {F : ℝ≥0 → S → S} {ρ : Measure S} [IsProbabilityMeasure ρ]
    (hm : Measurable (fun p : ℝ≥0 × S ↦ F p.1 p.2))
    (ha : ∀ s t x, F t (F s x) = F (s+t) x)
    (hρ : MeasurePreserving (F 1) ρ ρ) (c : ℝ≥0) :
    MeasurePreserving (F c) (phaseLaw F ρ) (phaseLaw F ρ) := by
  have hFc (t : ℝ≥0) : Measurable (F t) := hm.comp (measurable_const.prodMk measurable_id)
  have : IsProbabilityMeasure (phaseLaw F ρ) := phaseLaw_probability hm
  refine ⟨hFc c, ?_⟩
  apply ErgodicComponents.measure_eq_of_test_integrals S
  intro K
  let f := ErgodicComponents.test S K
  have hf : Measurable f := ErgodicComponents.test_measurable S K
  have hb : ∀ x, |f x| ≤ 1 := ErgodicComponents.test_bound S K
  rw [integral_map (hFc c).aemeasurable hf.aestronglyMeasurable]
  have hfc : Measurable (fun x ↦ f (F c x)) := hf.comp (hFc c)
  change (∫ x, f (F c x) ∂phaseLaw F ρ) = ∫ x, f x ∂phaseLaw F ρ
  rw [phaseLaw_integral hm hfc (fun x ↦ hb (F c x)),
    phaseLaw_integral hm hf hb]
  simp_rw [ha]
  refine periodic_halfline_integral (fun t ↦ ∫ x, f (F t x) ∂ρ) ?_ c
  intro t
  calc
    (∫ x, f (F (t+1) x) ∂ρ) = ∫ x, f (F t (F 1 x)) ∂ρ := by
      simp_rw [ha, add_comm (1 : ℝ≥0)]
    _ = ∫ x, f (F t x) ∂ρ.map (F 1) :=
      (integral_map hρ.measurable.aemeasurable
        ((hf.comp (hFc t)).aestronglyMeasurable)).symm
    _ = _ := by rw [hρ.map_eq]

end
end MindFormal.A617Settling.FlowAverage
