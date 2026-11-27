/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/
import MindFormal.Run.A1046GeneralNoiseAttention.MomentIto
import MindFormal.Tools.CompanionBounds.RestartOU
import MindFormal.Tools.GroupsWorld.RowMaximal
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

/-! Paper 2, attention timing, §5: a content's loaded original-source window after a release.
It is the run's own activity innovation there, it has the same law as the window from time zero,
it is independent of everything known at the release, and its sup norm is integrable; with
`0 ≤ T_i < 1 − g` it bounds the activity over the window. -/

namespace MindFormal.A1046GeneralNoiseAttention
noncomputable section
open MindFormal.A1029AttentionTiming
open Set MeasureTheory ProbabilityTheory Filter GroupsWorld A699Shared A695LearningValue
  CompanionBounds DeterministicBrownianShift.Joint
open scoped NNReal ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*} [Fintype T] [Fintype Λ]
  [Fintype J]
  {𝒩 : NoiseCase Ω (CoordinateIndex (Fin N) n T Λ) J}

theorem compactOUDriver_measurable (L : J → ℝ) (H : ℝ≥0) :
    Measurable (compactOUDriver L H) := by
  apply ContinuousMap.measurable_iff_eval.mpr
  intro t
  simp only [compactOUDriver, ContinuousMap.sum_apply, ContinuousMap.smul_apply,
    ContinuousMap.sub_apply, ContinuousMap.comp_apply, ContinuousMap.const_apply, smul_eq_mul]
  fun_prop

/-- Content `i`'s loaded original-source window after `s`, through `r`. -/
def winNoise (E : NoiseExperiment Ω N n T Λ J 𝒩) (i : Fin N) [ActivityRow E i] (s r : ℝ≥0) (ω : Ω) :
    C(HorizonTime (r : ℝ), ℝ) :=
  compactOUDriver (actRow E i) r (sourceWindow (groundBasis E) s r ω)

theorem winNoise_measurable (E : NoiseExperiment Ω N n T Λ J 𝒩) (i : Fin N)
    [ActivityRow E i] (s r : ℝ≥0) :
    Measurable (winNoise E i s r) :=
  (compactOUDriver_measurable _ r).comp (sourceWindow_measurable _ s r)

/-- The window is the run's own activity innovation after `s`. -/
theorem winNoise_eq (E : NoiseExperiment Ω N n T Λ J 𝒩) (i : Fin N) [ActivityRow E i] (s r : ℝ≥0) :
    ∀ᵐ ω ∂E.ground.μ, ∀ w : HorizonTime (r : ℝ),
      winNoise E i s r ω w = innov (E.data.toPhysicalNoiseData.globalData ω) i s w := by
  filter_upwards [sourceWindow_original (groundBasis E) s r,
    physicalBrownian_good_ae E.data.toPhysicalNoiseData,
    ActivityRow.original (E := E) (i := i)] with ω hs hg ho w
  unfold innov
  rw [primitive_driver E hg, primitive_driver E hg, ho _, ho _]
  simp only [winNoise, compactOUDriver, ContinuousMap.sum_apply, ContinuousMap.smul_apply,
    ContinuousMap.sub_apply, ContinuousMap.comp_apply, ContinuousMap.const_apply, smul_eq_mul,
    hs]
  unfold loadedSum
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have h1 : ((s : ℝ) + w).toNNReal = s + ⟨w, w.2.1⟩ := by
    rw [Real.toNNReal_add s.coe_nonneg w.2.1, Real.toNNReal_coe, Real.toNNReal_of_nonneg w.2.1]
    rfl
  have hrt : ((realTime r w : Icc (0 : ℝ≥0) r) : ℝ≥0) = ⟨w, w.2.1⟩ := rfl
  simp only [Real.toNNReal_coe, h1, add_zero, hrt]
  ring

/-- The window's sup norm has finite mean: Doob's maximal inequality on the original row. -/
theorem winNoise_integrable (E : NoiseExperiment Ω N n T Λ J 𝒩) (i : Fin N)
    [ActivityRow E i] (s r : ℝ≥0) :
    Integrable (fun ω ↦ ‖winNoise E i s r ω‖) E.ground.μ := by
  set hB := groundBasis E
  set L := actRow E i
  have hid := ((sourceWindow_identDistrib hB s r).comp (compactOUDriver_measurable L r)).comp
    continuous_norm.measurable
  refine hid.integrable_iff.mpr ?_
  set S : Ω → ℝ≥0∞ := fun ω ↦
    ⨆ t ≤ r, ‖rowCont hB r (constantOriginalRow r L) t ω - rowCont hB r 0 t ω‖ₑ
  have hmax := rowCont_maximal_sub hB r (constantOriginalRow r L) 0
  have hle : ∀ᵐ ω ∂E.ground.μ,
      ‖(norm ∘ compactOUDriver L r ∘ sourcePaths hB r) ω‖ₑ ≤ 1 + S ω ^ 2 := by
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
    have hnorm : ‖(norm ∘ compactOUDriver L r ∘ sourcePaths hB r) ω‖ₑ ≤ S ω := by
      rcases eq_or_ne (S ω) ⊤ with htop | htop
      · rw [htop]; exact le_top
      · simp only [Function.comp_apply, enorm_norm]
        rw [← ofReal_norm, ← ENNReal.ofReal_toReal htop]
        apply ENNReal.ofReal_le_ofReal
        apply ContinuousMap.norm_le _ ENNReal.toReal_nonneg |>.mpr
        intro w
        have h := hpt w
        rw [← ofReal_norm, ← ENNReal.ofReal_toReal htop] at h
        exact (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp h
    refine hnorm.trans ?_
    rcases le_total (S ω) 1 with h1 | h1
    · exact h1.trans le_self_add
    · calc S ω = S ω * 1 := (mul_one _).symm
        _ ≤ S ω * S ω := by gcongr
        _ = S ω ^ 2 := (sq _).symm
        _ ≤ 1 + S ω ^ 2 := le_add_self
  refine ⟨((continuous_norm.measurable.comp (compactOUDriver_measurable L r)).comp
    (sourcePaths_measurable hB r)).aestronglyMeasurable, ?_⟩
  unfold HasFiniteIntegral
  calc ∫⁻ ω, ‖(norm ∘ compactOUDriver L r ∘ sourcePaths hB r) ω‖ₑ ∂E.ground.μ
      ≤ ∫⁻ ω, (1 + S ω ^ 2) ∂E.ground.μ := lintegral_mono_ae hle
    _ = ∫⁻ _, 1 ∂E.ground.μ + ∫⁻ ω, S ω ^ 2 ∂E.ground.μ := lintegral_add_left measurable_const _
    _ < ⊤ := by
        rw [lintegral_const, measure_univ, mul_one]
        exact ENNReal.add_lt_top.mpr ⟨ENNReal.one_lt_top,
          hmax.trans_lt (ENNReal.mul_lt_top (by norm_num) ENNReal.ofReal_lt_top)⟩

/-- Over the window the activity is at most its entering value plus `1 − g` plus twice the
window's sup norm. -/
theorem act_window_bound (E : NoiseExperiment Ω N n T Λ J 𝒩) (i : Fin N)
    [ActivityRow E i] (s r : ℝ≥0) :
    ∀ᵐ ω ∂E.ground.μ, ∀ u : ℝ≥0, s ≤ u → u ≤ s + r →
      act E i u ω ≤ act E i s ω + (1 - E.mind.drift.activity.g) + 2 * ‖winNoise E i s r ω‖ := by
  filter_upwards [winNoise_eq E i s r] with ω hw u hsu hur
  set G := E.data.toPhysicalNoiseData.globalData ω
  have hg : 0 < 1 - E.mind.drift.activity.g :=
    (G.target_bounds i 0).1.trans_lt (G.target_bounds i 0).2
  have hb := G.activity_from_bounds i (a := s) (t := u) (lo := 0) (hi := 1 - G.data.activity.g)
    (b := ‖winNoise E i s r ω‖) s.coe_nonneg hsu le_rfl hg.le hg.le (norm_nonneg _)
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
      exact (winNoise E i s r ω).norm_coe_le_norm _)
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
end MindFormal.A1046GeneralNoiseAttention
