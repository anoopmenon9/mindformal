/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/
import MindFormal.Run.A1648OwnNoiseOmission.Scalar
import MindFormal.Run.A1625LongOmission.MomentWindow
import MindFormal.Run.A1043LongRunAttention.Stage

set_option linter.style.header false
set_option linter.style.longLine false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A1648OwnNoiseOmission
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter GroupsWorld ItoFiltration A699Shared A891MomentSupport
open A1029AttentionTiming A695LearningValue CompanionBounds DeterministicBrownianShift.Joint
open A1043LongRunAttention (reference_le_max)
open A1046GeneralNoiseAttention (compactOUDriver_measurable)
open A1625LongOmission (activityLoading activityLoading_norm)
open MathFin.ItoIntegralL2 (timeMeasure)
open scoped NNReal ENNReal

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  {E : NativeRun (N := N) (n := n) (T := T) (Λ := Λ) hB} {G : Fin N → ℝ}
  (C : ActivityNoise E G)

theorem activity_integral (i : Fin N) (H : ℝ≥0) :
    ∀ᵐ ω ∂μ, ∀ t ≤ H,
      G i * activityDriver E G i t ω =
      rowCont C.brownian H (constantOriginalRow H (activityLoading G i)) t ω := by
  filter_upwards [constantOriginalRow_integral C.brownian H (activityLoading G i),
    (C.brownian.brownian i).eval_zero_ae_eq_zero] with ω hload hz t ht
  rw [hload t, min_eq_left ht]
  classical
  simp [activityLoading, ite_mul, hz]

/-- Content `i`'s loaded original-source window after `s`, through `r`. -/
def winNoise (i : Fin N) (s r : ℝ≥0) (ω : Ω) :
    C(HorizonTime (r : ℝ), ℝ) :=
  compactOUDriver (activityLoading G i) r (sourceWindow C.brownian s r ω)

private theorem winNoise_eq (i : Fin N) (s r : ℝ≥0) :
    ∀ᵐ ω ∂μ, ∀ u : HorizonTime (r : ℝ),
      winNoise C i s r ω u = G i *
        (activityDriver E G i (s + u.val.toNNReal) ω - activityDriver E G i s ω) := by
  filter_upwards [sourceWindow_original C.brownian s r] with ω hs u
  have hrt : ((realTime r u : Icc (0 : ℝ≥0) r) : ℝ≥0) = u.val.toNNReal := by
    exact Subtype.ext (Real.coe_toNNReal _ u.property.1).symm
  simp [winNoise, compactOUDriver, activityLoading, hs, hrt]

theorem winNoise_measurable (i : Fin N) (s r : ℝ≥0) : Measurable (winNoise C i s r) :=
  (compactOUDriver_measurable _ _).comp (sourceWindow_measurable C.brownian s r)

/-- The window's squared sup norm has finite mean by Doob's inequality. -/
theorem winNoise_square_finite (i : Fin N) (s r : ℝ≥0) :
    (∫⁻ ω, ‖winNoise C i s r ω‖ₑ ^ 2 ∂μ) < ⊤ := by
  set hB := C.brownian
  set L := activityLoading G i
  have hid := ((sourceWindow_identDistrib hB s r).comp (compactOUDriver_measurable L r)).comp
    (show Measurable (fun w : C(HorizonTime (r : ℝ), ℝ) ↦ ‖w‖ₑ ^ 2) by fun_prop)
  change (∫⁻ ω, ((fun w : C(HorizonTime (r : ℝ), ℝ) ↦ ‖w‖ₑ ^ 2) ∘
    compactOUDriver L r ∘ sourceWindow hB s r) ω ∂μ) < ⊤
  rw [hid.lintegral_eq]
  set S : Ω → ℝ≥0∞ := fun ω ↦
    ⨆ t ≤ r, ‖rowCont hB r (constantOriginalRow r L) t ω - rowCont hB r 0 t ω‖ₑ
  have hmax := rowCont_maximal_sub hB r (constantOriginalRow r L) 0
  have hle : ∀ᵐ ω ∂μ, ‖compactOUDriver L r (sourcePaths hB r ω)‖ₑ ≤ S ω := by
    filter_upwards [common_source_version hB, constantOriginalRow_integral hB r L,
      rowCont_loading_zero hB r] with ω hs hc hz
    have hpt (w : HorizonTime (r : ℝ)) :
        ‖compactOUDriver L r (sourcePaths hB r ω) w‖ₑ ≤ S ω := by
      have hw : (⟨w, w.2.1⟩ : ℝ≥0) ≤ r := w.2.2
      refine le_trans ?_ (le_iSup₂ (f := fun t (_ : t ≤ r) ↦
        ‖rowCont hB r (constantOriginalRow r L) t ω - rowCont hB r 0 t ω‖ₑ) _ hw)
      rw [hz, sub_zero, hc, min_eq_left hw]
      simp only [compactOUDriver, ContinuousMap.sum_apply, ContinuousMap.smul_apply,
        ContinuousMap.sub_apply, ContinuousMap.comp_apply, ContinuousMap.const_apply,
        smul_eq_mul, sourcePaths, BrownianTube.horizonPath, ContinuousMap.coe_mk]
      apply le_of_eq
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hs j _, hs j 0]
      rfl
    rcases eq_or_ne (S ω) ⊤ with htop | htop
    · rw [htop]; exact le_top
    · rw [← ofReal_norm, ← ENNReal.ofReal_toReal htop]
      apply ENNReal.ofReal_le_ofReal
      apply ContinuousMap.norm_le _ ENNReal.toReal_nonneg |>.mpr
      intro w
      have h := hpt w
      rw [← ofReal_norm, ← ENNReal.ofReal_toReal htop] at h
      exact (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp h
  change (∫⁻ ω, ‖compactOUDriver L r (sourcePaths hB r ω)‖ₑ ^ 2 ∂μ) < ⊤
  refine (lintegral_mono_ae (hle.mono fun ω hw ↦ pow_le_pow_left' hw 2)).trans_lt ?_
  exact hmax.trans_lt (ENNReal.mul_lt_top (by norm_num) ENNReal.ofReal_lt_top)

theorem winNoise_integrable (i : Fin N) (s r : ℝ≥0) :
    Integrable (fun ω ↦ ‖winNoise C i s r ω‖) μ := by
  refine ⟨((winNoise_measurable C i s r).norm).aestronglyMeasurable, ?_⟩
  unfold HasFiniteIntegral
  simp only [enorm_norm]
  calc ∫⁻ ω, ‖winNoise C i s r ω‖ₑ ∂μ
      ≤ ∫⁻ ω, (1 + ‖winNoise C i s r ω‖ₑ ^ 2) ∂μ := by
        apply lintegral_mono fun ω ↦ ?_
        set x := ‖winNoise C i s r ω‖ₑ
        rcases le_total x 1 with h | h
        · exact h.trans le_self_add
        · calc
            x = x * 1 := (mul_one _).symm
            _ ≤ x * x := by gcongr
            _ = x ^ 2 := (sq _).symm
            _ ≤ _ := le_add_self
    _ = 1 + ∫⁻ ω, ‖winNoise C i s r ω‖ₑ ^ 2 ∂μ := by
        rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
    _ < ⊤ := ENNReal.add_lt_top.mpr ⟨ENNReal.one_lt_top, winNoise_square_finite C i s r⟩

/-- The same window domination as in the stopped-moment proof, obtained
by setting the line slope to zero on the actual complete run. -/
theorem act_window_bound (floor : A674GeneralNoise.FloorOnly E) (i : Fin N) (s r : ℝ≥0) :
    ∀ᵐ ω ∂μ, ∀ t : ℝ≥0, s ≤ t → t ≤ s + r →
      act E i t ω ≤ act E i s ω + (1 - (member E).drift.activity.g) + 2 * ‖winNoise C i s r ω‖ := by
  filter_upwards [winNoise_eq C i s r, slope_window C, scalar_dynamics C floor,
    act_nonneg E] with ω hw hs hd hn t hst htr
  have hg := (actTarget_bounds E i s ω).1.trans_lt (actTarget_bounds E i s ω).2
  have hu : 0 ≤ (t : ℝ) - s := sub_nonneg.mpr hst
  have hb := (hs hd i s t 0 ‖winNoise C i s r ω‖ hst (norm_nonneg _) (by
    intro v hv
    let u : HorizonTime (r : ℝ) := ⟨v - s, sub_nonneg.mpr hv.1, by
      have ht := hv.2
      have : (t : ℝ) ≤ s + r := by exact_mod_cast htr
      linarith⟩
    have he : s + u.val.toNNReal = v.toNNReal := by
      apply NNReal.eq
      rw [NNReal.coe_add, Real.coe_toNNReal _ u.property.1,
        Real.coe_toNNReal _ (s.coe_nonneg.trans hv.1)]
      change (s : ℝ) + (v - s) = v
      ring
    simpa only [hw u, he, Real.norm_eq_abs, zero_mul, sub_zero] using
      (winNoise C i s r ω).norm_coe_le_norm u)).2
  simp only [zero_div, add_zero] at hb
  have hmax : max (act E i s ω) (1 - (member E).drift.activity.g) ≤
      act E i s ω + (1 - (member E).drift.activity.g) :=
    max_le (le_add_of_nonneg_right hg.le) (le_add_of_nonneg_left (hn i s))
  exact hb.trans (add_le_add_left (max_le
    ((reference_le_max (member E).drift.activity.ν_pos.le hu).trans hmax)
    (add_nonneg (hn i s) hg.le)) _)

end
end MindFormal.A1648OwnNoiseOmission
