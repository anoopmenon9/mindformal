/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/
import MindFormal.Run.A1059GeneralNoiseLongRun.Support

set_option linter.style.header false
set_option linter.style.longLine false

namespace MindFormal.A1059GeneralNoiseLongRun
noncomputable section
open Set MeasureTheory ProbabilityTheory A1029AttentionTiming A1043LongRunAttention
open scoped NNReal ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]
  {𝒩 : NoiseCase Ω (CoordinateIndex (Fin N) n T Λ) J}

/-- The source plan whose loaded activity rows are the activity plan `w`. -/
def srcCtrl (E : NoiseExperiment Ω N n T Λ J 𝒩) [∀ i, ActivityRow E i] (w : Fin N → ℝ → ℝ) (k : J) (u : ℝ) : ℝ :=
  ∑ i, actRow E i k / loadNormSq (actRow E i) * w i u

/-- Its Lipschitz constants. -/
def srcLip (E : NoiseExperiment Ω N n T Λ J 𝒩) [∀ i, ActivityRow E i] (K : Fin N → ℝ≥0) (k : J) : ℝ≥0 :=
  ∑ i, ‖actRow E i k / loadNormSq (actRow E i)‖₊ * K i

/-- The source radius that keeps every loaded activity row within `h`. -/
def tubeRadius (E : NoiseExperiment Ω N n T Λ J 𝒩) [∀ i, ActivityRow E i] (h : ℝ) : ℝ :=
  h / (1 + ∑ i, ∑ k, |actRow E i k|)

theorem tubeRadius_pos (E : NoiseExperiment Ω N n T Λ J 𝒩) [∀ i, ActivityRow E i] {h : ℝ} (hh : 0 < h) :
    0 < tubeRadius E h := by
  unfold tubeRadius
  have : 0 ≤ ∑ i, ∑ k, |actRow E i k| :=
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun k _ ↦ abs_nonneg _
  positivity

theorem row_radius_le (E : NoiseExperiment Ω N n T Λ J 𝒩) [∀ i, ActivityRow E i] {h : ℝ} (hh : 0 < h) (l : Fin N) :
    (∑ k, |actRow E l k|) * tubeRadius E h ≤ h := by
  unfold tubeRadius
  have hs : 0 ≤ ∑ i, ∑ k, |actRow E i k| :=
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun k _ ↦ abs_nonneg _
  have hl : ∑ k, |actRow E l k| ≤ ∑ i, ∑ k, |actRow E i k| :=
    Finset.single_le_sum (f := fun i ↦ ∑ k, |actRow E i k|)
      (fun i _ ↦ Finset.sum_nonneg fun k _ ↦ abs_nonneg _) (Finset.mem_univ l)
  rw [mul_div_assoc', div_le_iff₀ (by positivity)]
  nlinarith

/-- The loaded activity rows of the source plan are the activity plan. -/
theorem srcCtrl_loaded (E : NoiseExperiment Ω N n T Λ J 𝒩) [∀ i, ActivityRow E i]
    (hind : iIndepFun (fun i ω t ↦ loadedSum (actRow E i) E.ground.brownian t ω) E.ground.μ)
    (hpos : ∀ i, 0 < loadNormSq (actRow E i)) (w : Fin N → ℝ → ℝ) (l : Fin N) (u : ℝ) :
    ∑ k, actRow E l k * srcCtrl E w k u = w l u := by
  have horth : ∀ i, i ≠ l → ∑ k, actRow E l k * actRow E i k = 0 := fun i hi ↦
    rows_orthogonal (groundBasis E).brownian (groundBasis E).joint_independent
      (hind.indepFun (Ne.symm hi))
  unfold srcCtrl
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm, Finset.sum_eq_single l]
  · have hn : ∑ k, actRow E l k * (actRow E l k / loadNormSq (actRow E l) * w l u) =
        (∑ k, actRow E l k * actRow E l k) / loadNormSq (actRow E l) * w l u := by
      rw [Finset.sum_div, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      ring
    rw [hn]
    have he : ∑ k, actRow E l k * actRow E l k = loadNormSq (actRow E l) := by
      unfold loadNormSq; refine Finset.sum_congr rfl fun k _ ↦ ?_; ring
    rw [he, div_self (hpos l).ne', one_mul]
  · intro i _ hi
    have hn : ∑ k, actRow E l k * (actRow E i k / loadNormSq (actRow E i) * w i u) =
        (∑ k, actRow E l k * actRow E i k) / loadNormSq (actRow E i) * w i u := by
      rw [Finset.sum_div, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      ring
    rw [hn, horth i hi, zero_div, zero_mul]
  · intro h; exact absurd (Finset.mem_univ l) h

/-- **The activity tube after `s`.** It is known at `s + L`; on every event known at `s` it has
at least the explicit price; and on it every activity innovation of the run stays within `h` of
its plan through `s + L`. -/
theorem act_tube (E : NoiseExperiment Ω N n T Λ J 𝒩) [∀ i, ActivityRow E i]
    (hind : iIndepFun (fun i ω t ↦ loadedSum (actRow E i) E.ground.brownian t ω) E.ground.μ)
    (hpos : ∀ i, 0 < loadNormSq (actRow E i)) (w : Fin N → ℝ → ℝ) (K : Fin N → ℝ≥0)
    (hw : ∀ i, LipschitzWith (K i) (w i)) (hw0 : ∀ i, w i 0 = 0) {L : ℝ≥0} (hL : 0 < L)
    {h : ℝ} (hh : 0 < h) (s : ℝ≥0) :
    MeasurableSet[E.ground.filtration (s + L)]
        (srcTube E.ground.brownian (srcCtrl E w) L (tubeRadius E h) s) ∧
      (∀ A, MeasurableSet[E.ground.filtration s] A →
        tubePrice J L (tubeRadius E h) (srcLip E K) * E.ground.μ.real A ≤
          E.ground.μ.real (A ∩ srcTube E.ground.brownian (srcCtrl E w) L (tubeRadius E h) s)) ∧
      ∀ ω ∈ srcTube E.ground.brownian (srcCtrl E w) L (tubeRadius E h) s,
        ActivityGood E ω → ∀ i, ∀ r ∈ Icc (s : ℝ) (s + L),
          |(E.data.toPhysicalNoiseData.globalData ω).driver r.toNNReal (.inr (.inl i)) -
            (E.data.toPhysicalNoiseData.globalData ω).driver (s : ℝ).toNNReal (.inr (.inl i)) -
              w i (r - s)| ≤ h := by
  have hB := groundBasis E
  have hlip : ∀ k, LipschitzWith (srcLip E K k) (srcCtrl E w k) := fun k ↦
    sum_lipschitz Finset.univ w K hw (fun i ↦ actRow E i k / loadNormSq (actRow E i))
  have h0 : ∀ k, srcCtrl E w k 0 = 0 := fun k ↦ by simp [srcCtrl, hw0]
  have hr := tubeRadius_pos E hh
  refine ⟨srcTube_measurable hB _ L _ s, fun A hA ↦ srcTube_price hB hL _ _ hlip h0 hr s hA,
    fun ω hω hg i r hr' ↦ ?_⟩
  set G := E.data.toPhysicalNoiseData.globalData ω
  set f : Fin N → ℝ≥0 → ℝ := fun l t ↦
    G.driver (s + t) (.inr (.inl l)) - G.driver s (.inr (.inl l)) - w l t
  have hfc : ∀ l, Continuous (f l) := fun l ↦
    ((((continuous_apply _).comp (G.driver.continuous.comp
      (continuous_const.add continuous_id))).sub continuous_const).sub
        ((hw l).continuous.comp NNReal.continuous_coe))
  have hgrid : f ∈ DeterministicBrownianShift.Joint.rationalTube L 1 h := by
    intro l q hq0 hqL
    have hq := (mem_srcTube.mp hω)
    rw [one_mul]
    have hrow : f l (q : ℝ).toNNReal =
        ∑ k, actRow E l k * (E.ground.brownian k (s + (q : ℝ).toNNReal) ω -
          E.ground.brownian k s ω - srcCtrl E w k q) := by
      simp only [f]
      rw [activity_driver E hg, activity_driver E hg, Real.coe_toNNReal _ hq0,
        ← srcCtrl_loaded E hind hpos w l q]
      unfold loadedSum
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hrow]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine le_trans ?_ (row_radius_le E hh l)
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hq k q hq0 hqL) (abs_nonneg _)
  have hall := DeterministicBrownianShift.Joint.rationalTube_allTime hfc hgrid
  set t : ℝ≥0 := (r - s).toNNReal
  have ht : (t : ℝ) = r - s := Real.coe_toNNReal _ (by linarith [hr'.1])
  have htL : t ≤ L := by
    rw [← NNReal.coe_le_coe, ht]; linarith [hr'.2]
  have hst : s + t = r.toNNReal := by
    apply NNReal.eq
    rw [NNReal.coe_add, ht, Real.coe_toNNReal _ ((s.coe_nonneg).trans hr'.1)]
    ring
  have hs : ((s : ℝ)).toNNReal = s := Real.toNNReal_coe
  have hfi := hall i t htL
  rw [one_mul] at hfi
  simp only [f, hst, ht] at hfi
  rw [hs]
  exact hfi


end
end MindFormal.A1059GeneralNoiseLongRun
