import MindFormal.Tools.StieltjesTimeIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
set_option linter.style.header false

namespace MindFormal.OwnNoiseToolkit
noncomputable section
open Set MeasureTheory Filter Topology
open MathFin.ItoIntegralL2
open scoped NNReal

theorem integrableOn_nnreal_of_intervalIntegrable (T : ℝ≥0) (v : ℝ → ℝ)
    (hv : IntervalIntegrable v volume 0 T) :
    IntegrableOn (fun s : ℝ≥0 ↦ v s) (Ioc 0 T) timeMeasure := by
  have he := measurableEmbedding_nnrealCoe
  have himg : NNReal.toReal '' Ioc 0 T = Ioc (0 : ℝ) T := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨by exact_mod_cast hy.1, by exact_mod_cast hy.2⟩
    · rintro ⟨hx, hT⟩
      exact ⟨⟨x, hx.le⟩, ⟨by exact_mod_cast hx, by exact_mod_cast hT⟩, rfl⟩
  change Integrable (v ∘ NNReal.toReal) ((volume.comap NNReal.toReal).restrict (Ioc 0 T))
  rw [he.restrict_comap, himg, ← he.integrable_map_iff, he.map_comap,
    Measure.restrict_restrict he.measurableSet_range]
  have hs : Set.range NNReal.toReal ∩ Ioc (0 : ℝ) T = Ioc (0 : ℝ) T :=
    Set.inter_eq_right.mpr fun x hx ↦ ⟨⟨x, hx.1.le⟩, rfl⟩
  rw [hs]
  exact hv.1

/-- Absolute continuity gives precisely the finite-horizon path regularity
needed by the existing Stieltjes integral; no continuous derivative is used. -/
theorem regularity_of_absolutelyContinuous (T : ℝ≥0) (w : ℝ → ℝ)
    (hw : AbsolutelyContinuousOnInterval w 0 T) :
    ContinuousOn (fun t : ℝ≥0 ↦ w t) (Icc 0 T) ∧
      BoundedVariationOn (fun t : ℝ≥0 ↦ w t) (Icc 0 T) := by
  have hm : MapsTo NNReal.toReal (Icc 0 T) (uIcc (0 : ℝ) T) := by
    simpa only [uIcc_of_le T.coe_nonneg] using
      (show MapsTo NNReal.toReal (Icc 0 T) (Icc (0 : ℝ) T) from
        fun t ht ↦ ⟨t.coe_nonneg, ht.2⟩)
  refine ⟨hw.continuousOn.comp NNReal.continuous_coe.continuousOn hm, ?_⟩
  exact ne_top_of_le_ne_top hw.boundedVariationOn
    (eVariationOn.comp_le_of_monotoneOn w NNReal.toReal
      (fun _ _ _ _ h ↦ h) hm)

/-- An AC factor with merely integrable a.e. derivative has its Stieltjes
correction equal to the ordinary time integral against that derivative. -/
theorem localIntegral_eq_intervalIntegral_of_absolutelyContinuous
    (T : ℝ≥0) (w v : ℝ → ℝ) (g : ℝ≥0 → ℝ)
    (hw : AbsolutelyContinuousOnInterval w 0 T)
    (hv : IntervalIntegrable v volume 0 T)
    (hd : ∀ᵐ x, x ∈ uIcc (0 : ℝ) T → HasDerivAt w (v x) x)
    (hg : ContinuousOn g (Icc 0 T)) :
    StieltjesParts.localIntegral T (fun t ↦ w t) g =
      ∫ x in (0 : ℝ)..(T : ℝ), g x.toNNReal * v x := by
  have hreg := regularity_of_absolutelyContinuous T w hw
  rw [StieltjesParts.localIntegral_eq_timeIntegral T (fun t ↦ w t) g
    (fun t ↦ v t) hreg.2 hreg.1 hg
    (integrableOn_nnreal_of_intervalIntegrable T v hv) ?_]
  · rw [setIntegral_Ioc_timeMeasure]
    apply intervalIntegral.integral_congr
    intro x hx
    have hx0 : 0 ≤ x := (uIcc_of_le T.coe_nonneg ▸ hx).1
    simp only [Real.toNNReal_of_nonneg hx0, NNReal.coe_mk]
  · intro a b hab hbT
    rw [StieltjesParts.setIntegral_timeMeasure_eq_interval v hab]
    have hsub : uIcc (a : ℝ) b ⊆ uIcc (0 : ℝ) T := by
      rw [uIcc_of_le (show (a : ℝ) ≤ b from hab), uIcc_of_le T.coe_nonneg]
      exact Icc_subset_Icc a.coe_nonneg hbT
    rw [← (hw.mono hsub).integral_deriv_eq_sub]
    apply intervalIntegral.integral_congr_ae
    filter_upwards [hd] with x hx hxab
    exact (hx (hsub (uIoc_subset_uIcc hxab))).deriv

/-- Exponentiating an AC path preserves AC on a compact horizon. The bound
used in the proof is obtained from the path itself, not supplied globally. -/
theorem exp_absolutelyContinuous {w : ℝ → ℝ} {a b : ℝ}
    (hw : AbsolutelyContinuousOnInterval w a b) :
    AbsolutelyContinuousOnInterval (fun s ↦ Real.exp (w s)) a b := by
  obtain ⟨C, hC⟩ := hw.exists_bound
  have hK : LipschitzOnWith ⟨Real.exp C, (Real.exp_pos C).le⟩ Real.exp (Icc (-C) C) :=
    (convex_Icc (-C) C).lipschitzOnWith_of_nnnorm_hasDerivWithin_le
      (fun x _ ↦ (Real.hasDerivAt_exp x).hasDerivWithinAt) (fun x hx ↦ by
        change ‖Real.exp x‖ ≤ Real.exp C
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos x)]
        exact Real.exp_le_exp.mpr hx.2)
  exact hK.comp_absolutelyContinuousOnInterval
    (fun x hx ↦ abs_le.mp (hC x hx)) hw

/-- Accumulated pathwise loss, with no continuity premise on its density. -/
def integratedLoss (loss : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..t, loss s

/-- The forward finite-variation factor. -/
def integratedLossFactor (loss : ℝ → ℝ) (t : ℝ) : ℝ :=
  Real.exp (integratedLoss loss t)

theorem integratedLoss_ac (T : ℝ≥0) (loss : ℝ → ℝ)
    (hl : IntervalIntegrable loss volume 0 T) :
    AbsolutelyContinuousOnInterval (integratedLoss loss) 0 T :=
  hl.absolutelyContinuousOnInterval_intervalIntegral (by simp)

theorem integratedLossFactor_ac (T : ℝ≥0) (loss : ℝ → ℝ)
    (hl : IntervalIntegrable loss volume 0 T) :
    AbsolutelyContinuousOnInterval (integratedLossFactor loss) 0 T :=
  exp_absolutelyContinuous (integratedLoss_ac T loss hl)

theorem integratedLossFactor_ae_deriv (T : ℝ≥0) (loss : ℝ → ℝ)
    (hl : IntervalIntegrable loss volume 0 T) :
    ∀ᵐ x, x ∈ uIcc (0 : ℝ) T → HasDerivAt (integratedLossFactor loss)
      (loss x * integratedLossFactor loss x) x := by
  filter_upwards [hl.ae_hasDerivAt_integral] with x hx hxt
  have hu : HasDerivAt (integratedLoss loss) (loss x) x := hx hxt 0 (by simp)
  change HasDerivAt (fun y : ℝ ↦ Real.exp (integratedLoss loss y))
    (loss x * Real.exp (integratedLoss loss x)) x
  simpa only [mul_comm] using hu.exp

/-- F2.3's analytic bridge for merely integrable pathwise loss. Adaptation,
original stochastic integral identification and joint stop removal are
separate native obligations. -/
theorem accumulatedLoss_factor (T : ℝ≥0) (loss : ℝ → ℝ)
    (hl : IntervalIntegrable loss volume 0 T) (g : ℝ≥0 → ℝ)
    (hg : ContinuousOn g (Icc 0 T)) :
    ContinuousOn (fun t : ℝ≥0 ↦ integratedLossFactor loss t) (Icc 0 T) ∧
      BoundedVariationOn (fun t : ℝ≥0 ↦ integratedLossFactor loss t) (Icc 0 T) ∧
      StieltjesParts.localIntegral T (fun t ↦ integratedLossFactor loss t) g =
        ∫ x in (0 : ℝ)..(T : ℝ),
          g x.toNNReal * (loss x * integratedLossFactor loss x) := by
  have hw : AbsolutelyContinuousOnInterval (integratedLossFactor loss) 0 T :=
    integratedLossFactor_ac T loss hl
  have hreg := regularity_of_absolutelyContinuous T (integratedLossFactor loss) hw
  have hv : IntervalIntegrable (fun x ↦ loss x * integratedLossFactor loss x) volume 0 T :=
    hl.mul_continuousOn hw.continuousOn
  exact ⟨hreg.1, hreg.2,
    localIntegral_eq_intervalIntegral_of_absolutelyContinuous T (integratedLossFactor loss)
      (fun x ↦ loss x * integratedLossFactor loss x) g hw hv
      (integratedLossFactor_ae_deriv T loss hl) hg⟩

end
end MindFormal.OwnNoiseToolkit
