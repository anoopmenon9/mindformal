/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/
import MindFormal.Run.A1625LongOmission.Activity

set_option linter.style.header false
set_option linter.style.longLine false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A1625LongOmission
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter GroupsWorld ItoFiltration A699Shared A891MomentSupport
open A1029AttentionTiming A695LearningValue CompanionBounds DeterministicBrownianShift.Joint
open A1046GeneralNoiseAttention (act act_measurable act_nonneg act_continuous
  act_predictable actDrift actDrift_integrable convex_grad compactOUDriver_measurable)
open MathFin.ItoIntegralL2 (timeMeasure)
open scoped NNReal ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]
  {𝒩 : NoiseCase Ω (CoordinateIndex (Fin N) n T Λ) J}
  {E : NoiseExperiment Ω N n T Λ J 𝒩} {G : Fin N → ℝ}
  (C : ActivityNoise E G)

/-- The analytic coordinate loading for integration against the derived
activity drivers. The physical run is still computed solely from `E`. -/
def activityLoading (G : Fin N → ℝ) (i k : Fin N) : ℝ :=
  if k = i then G i else 0

theorem activityLoading_norm (i : Fin N) :
    loadNormSq (activityLoading G i) = (G i)^2 := by
  classical
  simp [loadNormSq, activityLoading, apply_ite (fun x : ℝ ↦ x^2)]

/-- The actual run's activity increment is the constant-coordinate Itô
integral against its derived Brownian activity bank, on the same filtration. -/
theorem activity_increment_ae (i : Fin N) (H : ℝ≥0) :
    ∀ᵐ ω ∂E.ground.μ, ∀ t ≤ H,
      (E.data.toPhysicalNoiseData.globalData ω).driver t (.inr (.inl i)) -
        (E.data.toPhysicalNoiseData.globalData ω).driver 0 (.inr (.inl i)) =
      rowCont C.brownian H (constantOriginalRow H (activityLoading G i)) t ω := by
  filter_upwards [physical_driver_ae C,
    constantOriginalRow_integral C.brownian H (activityLoading G i)] with ω hrow hload t ht
  rw [hrow i t, hrow i 0, hload t, min_eq_left ht]
  classical
  rw [← mul_sub]
  simp [activityLoading, ite_mul]

/-- Content `i`'s loaded original-source window after `s`, through `r`. -/
def winNoise (i : Fin N) (s r : ℝ≥0) (ω : Ω) :
    C(HorizonTime (r : ℝ), ℝ) :=
  compactOUDriver (activityLoading G i) r (sourceWindow C.brownian s r ω)

private theorem winNoise_eq (i : Fin N) (s r : ℝ≥0) :
    ∀ᵐ ω ∂E.ground.μ, ∀ w : HorizonTime (r : ℝ),
      winNoise C i s r ω w = innov (E.data.toPhysicalNoiseData.globalData ω) i s w := by
  filter_upwards [sourceWindow_original C.brownian s r, physical_driver_ae C] with ω hs hg w
  have htime : ((s : ℝ) + w).toNNReal = s + ⟨w, w.2.1⟩ := by
    rw [Real.toNNReal_add s.coe_nonneg w.2.1, Real.toNNReal_coe, Real.toNNReal_of_nonneg w.2.1]
    rfl
  have hrt : ((realTime r w : Icc (0 : ℝ≥0) r) : ℝ≥0) = ⟨w, w.2.1⟩ := rfl
  unfold innov
  rw [Real.toNNReal_coe, htime, hg i _, hg i _]
  simp [winNoise, compactOUDriver, activityLoading, hs, hrt]
  ring

theorem winNoise_measurable (i : Fin N) (s r : ℝ≥0) : Measurable (winNoise C i s r) :=
  (compactOUDriver_measurable _ _).comp (sourceWindow_measurable C.brownian s r)

/-- The window's squared sup norm has finite mean by Doob's inequality. -/
theorem winNoise_square_finite (i : Fin N) (s r : ℝ≥0) :
    (∫⁻ ω, ‖winNoise C i s r ω‖ₑ ^ 2 ∂E.ground.μ) < ⊤ := by
  set hB := C.brownian
  set L := activityLoading G i
  have hid := ((sourceWindow_identDistrib hB s r).comp (compactOUDriver_measurable L r)).comp
    (show Measurable (fun w : C(HorizonTime (r : ℝ), ℝ) ↦ ‖w‖ₑ ^ 2) by fun_prop)
  change (∫⁻ ω, ((fun w : C(HorizonTime (r : ℝ), ℝ) ↦ ‖w‖ₑ ^ 2) ∘
    compactOUDriver L r ∘ sourceWindow hB s r) ω ∂E.ground.μ) < ⊤
  rw [hid.lintegral_eq]
  set S : Ω → ℝ≥0∞ := fun ω ↦
    ⨆ t ≤ r, ‖rowCont hB r (constantOriginalRow r L) t ω - rowCont hB r 0 t ω‖ₑ
  have hmax := rowCont_maximal_sub hB r (constantOriginalRow r L) 0
  have hle : ∀ᵐ ω ∂E.ground.μ, ‖compactOUDriver L r (sourcePaths hB r ω)‖ₑ ≤ S ω := by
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
  change (∫⁻ ω, ‖compactOUDriver L r (sourcePaths hB r ω)‖ₑ ^ 2 ∂E.ground.μ) < ⊤
  refine (lintegral_mono_ae (hle.mono fun ω hw ↦ pow_le_pow_left' hw 2)).trans_lt ?_
  exact hmax.trans_lt (ENNReal.mul_lt_top (by norm_num) ENNReal.ofReal_lt_top)

theorem winNoise_integrable (i : Fin N) (s r : ℝ≥0) :
    Integrable (fun ω ↦ ‖winNoise C i s r ω‖) E.ground.μ := by
  refine ⟨((winNoise_measurable C i s r).norm).aestronglyMeasurable, ?_⟩
  unfold HasFiniteIntegral
  simp only [enorm_norm]
  calc ∫⁻ ω, ‖winNoise C i s r ω‖ₑ ∂E.ground.μ
      ≤ ∫⁻ ω, (1 + ‖winNoise C i s r ω‖ₑ ^ 2) ∂E.ground.μ := by
        apply lintegral_mono fun ω ↦ ?_
        set x := ‖winNoise C i s r ω‖ₑ
        rcases le_total x 1 with h | h
        · exact h.trans le_self_add
        · calc
            x = x * 1 := (mul_one _).symm
            _ ≤ x * x := by gcongr
            _ = x ^ 2 := (sq _).symm
            _ ≤ _ := le_add_self
    _ = 1 + ∫⁻ ω, ‖winNoise C i s r ω‖ₑ ^ 2 ∂E.ground.μ := by
        rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
    _ < ⊤ := ENNReal.add_lt_top.mpr ⟨ENNReal.one_lt_top, winNoise_square_finite C i s r⟩

/-- Over the window the activity is at most its entering value plus `1 − g` plus twice the
window's sup norm. -/
theorem act_window_bound (i : Fin N) (s r : ℝ≥0) :
    ∀ᵐ ω ∂E.ground.μ, ∀ u : ℝ≥0, s ≤ u → u ≤ s + r →
      act E i u ω ≤ act E i s ω + (1 - E.mind.drift.activity.g) + 2 * ‖winNoise C i s r ω‖ := by
  filter_upwards [winNoise_eq C i s r] with ω hw u hsu hur
  set G := E.data.toPhysicalNoiseData.globalData ω
  have hg : 0 < 1 - E.mind.drift.activity.g :=
    (G.target_bounds i 0).1.trans_lt (G.target_bounds i 0).2
  have hb := G.activity_from_bounds i (a := s) (t := u) (lo := 0) (hi := 1 - G.data.activity.g)
    (b := ‖winNoise C i s r ω‖) s.coe_nonneg hsu le_rfl hg.le hg.le (norm_nonneg _)
    (fun t _ ↦ ⟨(G.target_bounds i t).1, (G.target_bounds i t).2.le⟩) (by
      intro t ht
      have h0 : 0 ≤ t - s := sub_nonneg.mpr ht.1
      have h1 : t - s ≤ r := by
        have := ht.2
        have : (u : ℝ) ≤ s + r := by exact_mod_cast hur
        linarith
      have he := hw ⟨t - s, h0, h1⟩
      have hi : innov G i s (t - s) = G.driver t.toNNReal (.inr (.inl i)) -
          G.driver (s : ℝ).toNNReal (.inr (.inl i)) := by
        unfold innov; rw [add_sub_cancel]
      rw [← hi, ← he]
      exact (winNoise C i s r ω).norm_coe_le_norm _)
  have he := Real.exp_pos (-G.data.activity.ν * ((u : ℝ) - s))
  have he1 : Real.exp (-G.data.activity.ν * ((u : ℝ) - s)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by
      have := G.data.activity.ν_pos
      have : (s : ℝ) ≤ u := by exact_mod_cast hsu
      nlinarith)
  have hx : 0 ≤ mindActivity (G.state s) i := act_nonneg E i s ω
  have hg' : 0 < 1 - G.data.activity.g := hg
  unfold referenceActivity at hb
  unfold act
  change mindActivity (G.state u) i ≤ mindActivity (G.state s) i + (1 - G.data.activity.g) + _
  have h2 := hb.2
  rcases le_total (mindActivity (G.state s) i) (1 - G.data.activity.g) with hc | hc
  · nlinarith [mul_nonneg (sub_nonneg.mpr hc) he.le]
  · nlinarith [mul_le_mul_of_nonneg_left he1 (sub_nonneg.mpr hc)]

end
end MindFormal.A1625LongOmission
