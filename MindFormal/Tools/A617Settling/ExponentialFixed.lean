import MindFormal.Tools.A617Settling.ExponentialObservation
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.MeanValue
set_option linter.style.header false

/-! A bounded function fixed by every forward exponential average is constant. -/
namespace MindFormal.A617Settling
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology

theorem exp_tail_fixed_constant (h : ℝ → ℝ) (hm : Measurable h)
    (M : ℝ) (hb : ∀ t, 0 ≤ t → ‖h t‖ ≤ M)
    (he : ∀ t, 0 ≤ t → h t = Real.exp t *
      ∫ u in Ioi t, Real.exp (-u) * h u) :
    ∀ t, 0 ≤ t → h t = h 0 := by
  let k : ℝ → ℝ := (Ioi (0 : ℝ)).indicator (fun u ↦ Real.exp (-u)*h u)
  have hki : IntegrableOn (fun u ↦ Real.exp (-u)*h u) (Ioi (0 : ℝ)) :=
    (integrableOn_exp_neg_Ioi 0).mul_bdd hm.aestronglyMeasurable
      ((ae_restrict_mem measurableSet_Ioi).mono (fun u hu ↦ hb u hu.le))
  have hk : Integrable k := (integrable_indicator_iff measurableSet_Ioi).mpr hki
  have hkm : Measurable k := (Real.measurable_exp.comp measurable_neg |>.mul hm).indicator
    measurableSet_Ioi
  let C := ∫ u in Ioi (0 : ℝ), k u
  let F : ℝ → ℝ := fun t ↦ Real.exp t * (C - ∫ u in (0 : ℝ)..t, k u)
  have hFc : Continuous F := Real.continuous_exp.mul
    (continuous_const.sub (hk.continuous_primitive 0))
  have hrep (t : ℝ) (ht : 0 ≤ t) : h t = F t := by
    have htail : (∫ u in Ioi t, k u) = ∫ u in Ioi t, Real.exp (-u)*h u := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro u hu
      exact indicator_of_mem (lt_of_le_of_lt ht hu) _
    have hd := intervalIntegral.integral_Ioi_sub_Ioi hk.integrableOn ht
    have hh := he t ht
    rw [← htail] at hh
    dsimp only [F]
    rw [← hd]
    dsimp only [C]
    linarith
  have hd (t : ℝ) (ht : 0 < t) : HasDerivAt F 0 t := by
    have heq : k =ᶠ[𝓝 t] (fun u ↦ Real.exp (-u)*F u) := by
      filter_upwards [Ioi_mem_nhds ht] with u hu
      dsimp only [k]
      rw [indicator_of_mem hu, hrep u hu.le]
    have hkc : ContinuousAt k t :=
      (((Real.continuous_exp.comp continuous_neg).mul hFc).continuousAt).congr
        heq.symm
    have hp := intervalIntegral.integral_hasDerivAt_right (a := 0) hk.intervalIntegrable
      hkm.stronglyMeasurable.stronglyMeasurableAtFilter hkc
    have hcanc : Real.exp t * k t = h t := by
      dsimp only [k]
      rw [indicator_of_mem (show t ∈ Ioi (0 : ℝ) from ht), ← mul_assoc, ← Real.exp_add]
      simp
    have hh := hrep t ht.le
    have hf := (Real.hasDerivAt_exp t).mul ((hasDerivAt_const t C).sub hp)
    convert hf using 1
    change 0 = Real.exp t * (C - ∫ u in (0 : ℝ)..t, k u) + Real.exp t * (0-k t)
    dsimp only [F] at hh
    nlinarith
  have hconst : EqOn F (fun _ ↦ F 1) (Ioi (0 : ℝ)) := by
    intro t ht
    exact isOpen_Ioi.is_const_of_deriv_eq_zero (convex_Ioi 0).isPreconnected
      (fun u hu ↦ (hd u hu).differentiableAt.differentiableWithinAt)
      (fun u hu ↦ (hd u hu).deriv) ht (by norm_num)
  have hc := hconst.closure hFc continuous_const
  rw [closure_Ioi] at hc
  intro t ht
  exact (hrep t ht).trans ((hc ht).trans ((hc (by change (0 : ℝ) ≤ 0; exact le_rfl)).symm.trans
    (hrep 0 le_rfl).symm))

end
end MindFormal.A617Settling
