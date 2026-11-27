/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/
import MindFormal.Run.A1029AttentionTiming.MomentIto
import MindFormal.Tools.DeterministicBrownianShift.ConditionalTube
import MindFormal.Tools.A1043LongRunAttention.SourceTube
import MindFormal.Tools.A1043LongRunAttention.Plan
set_option linter.style.header false

/-! Paper 2, long-run attention, (10) on the run: when the activity innovations of a constant-noise
admitted experiment are independent, their loading rows are orthogonal, so any Lipschitz
zero-start plan for the activity innovations is the loaded image of a source plan. The source
tube after a fixed time `s` then keeps every activity innovation within `h` of its plan through
`s + L`, with the explicit price, independently of everything known at `s`. Other innovations
may be correlated with the activity ones; they are not constrained. -/

namespace MindFormal.A1043LongRunAttention
noncomputable section
open Set MeasureTheory ProbabilityTheory A1029AttentionTiming
open scoped NNReal ENNReal

section Rows

variable {Ω J : Type*} [MeasurableSpace Ω] [Fintype J] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {B : J → ℝ≥0 → Ω → ℝ}

/-- The covariance of two loaded rows at one time is their inner product times the time. -/
theorem loaded_cross_covariance (hB : ∀ j, IsBrownianReal (B j) μ)
    (hind : iIndepFun (fun j z ↦ fun t ↦ B j t z) μ) (a b : J → ℝ) (t : ℝ≥0) :
    cov[loadedSum a B t, loadedSum b B t; μ] = (∑ j, a j * b j) * t := by
  classical
  have hmem (c : J → ℝ) (j : J) : MemLp (fun z ↦ c j * B j t z) 2 μ :=
    (brownian_memLp_two (hB j) t).const_mul (c j)
  have hcov : cov[loadedSum a B t, loadedSum b B t; μ] =
      ∑ j, ∑ k, cov[fun z ↦ a j * B j t z, fun z ↦ b k * B k t z; μ] :=
    covariance_fun_sum_fun_sum (hmem a) (hmem b)
  rw [hcov]
  have hterm (j k : J) : cov[fun z ↦ a j * B j t z, fun z ↦ b k * B k t z; μ] =
      if j = k then a j * b j * t else 0 := by
    rw [covariance_const_mul_left, covariance_const_mul_right]
    split_ifs with hjk
    · subst hjk
      rw [(hB j).covariance_fun_eval t t, min_self]
      ring
    · have hi : IndepFun (fun z ↦ fun u ↦ B j u z) (fun z ↦ fun u ↦ B k u z) μ :=
        hind.indepFun hjk
      have hi' : IndepFun (B j t) (B k t) μ :=
        hi.comp (measurable_pi_apply t) (measurable_pi_apply t)
      rw [hi'.covariance_eq_zero (brownian_memLp_two (hB j) t) (brownian_memLp_two (hB k) t)]
      ring
  simp_rw [hterm, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [Finset.sum_mul]

/-- Independent loaded rows are orthogonal. -/
theorem rows_orthogonal (hB : ∀ j, IsBrownianReal (B j) μ)
    (hind : iIndepFun (fun j z ↦ fun t ↦ B j t z) μ) {a b : J → ℝ}
    (hab : IndepFun (fun ω t ↦ loadedSum a B t ω) (fun ω t ↦ loadedSum b B t ω) μ) :
    ∑ j, a j * b j = 0 := by
  have h1 : IndepFun (loadedSum a B 1) (loadedSum b B 1) μ :=
    hab.comp (measurable_pi_apply 1) (measurable_pi_apply 1)
  have hmem (c : J → ℝ) : MemLp (loadedSum c B 1) 2 μ := by
    have : loadedSum c B 1 = fun z ↦ ∑ j, c j * B j 1 z := rfl
    rw [this]
    exact memLp_finsetSum _ fun j _ ↦ (brownian_memLp_two (hB j) 1).const_mul (c j)
  have h0 := h1.covariance_eq_zero (hmem a) (hmem b)
  rw [loaded_cross_covariance hB hind a b 1, NNReal.coe_one, mul_one] at h0
  exact h0

end Rows

variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*} [Fintype T] [Fintype Λ]
  [Fintype J]

/-- The source plan whose loaded activity rows are the activity plan `w`. -/
def srcCtrl (E : AdmittedExperiment Ω N n T Λ J) (w : Fin N → ℝ → ℝ) (k : J) (u : ℝ) : ℝ :=
  ∑ i, actRow E i k / loadNormSq (actRow E i) * w i u

/-- Its Lipschitz constants. -/
def srcLip (E : AdmittedExperiment Ω N n T Λ J) (K : Fin N → ℝ≥0) (k : J) : ℝ≥0 :=
  ∑ i, ‖actRow E i k / loadNormSq (actRow E i)‖₊ * K i

/-- The source radius that keeps every loaded activity row within `h`. -/
def tubeRadius (E : AdmittedExperiment Ω N n T Λ J) (h : ℝ) : ℝ :=
  h / (1 + ∑ i, ∑ k, |actRow E i k|)

theorem tubeRadius_pos (E : AdmittedExperiment Ω N n T Λ J) {h : ℝ} (hh : 0 < h) :
    0 < tubeRadius E h := by
  unfold tubeRadius
  have : 0 ≤ ∑ i, ∑ k, |actRow E i k| :=
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun k _ ↦ abs_nonneg _
  positivity

theorem row_radius_le (E : AdmittedExperiment Ω N n T Λ J) {h : ℝ} (hh : 0 < h) (l : Fin N) :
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
theorem srcCtrl_loaded (E : AdmittedExperiment Ω N n T Λ J)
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
theorem act_tube (E : AdmittedExperiment Ω N n T Λ J)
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
        E.data.toPhysicalNoiseData.Good ω → ∀ i, ∀ r ∈ Icc (s : ℝ) (s + L),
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
      rw [admitted_driver E hg, admitted_driver E hg, Real.coe_toNNReal _ hq0,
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
end MindFormal.A1043LongRunAttention
