/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
Modified for MindFormal (L07, 2026-10-11): selected WeightedQuadraticVariation proofs
rebased from the natural filtration to an arbitrary filtration with independent increments.
The deterministic Riemann lemmas are reused from the original port. See NOTICE.
-/
module

public import MathFin.Foundations.WeightedQuadraticVariation

/-! Weighted quadratic variation on a common filtration. No single-source natural-filtration
adaptedness is required. The independence premise is for every real variable measurable at the
increment's starting time and is supplied by the ground's joint-source independence. -/

@[expose] public section
namespace MathFin.CommonFiltration
open MeasureTheory ProbabilityTheory Filter MathFin ItoIsometryAdapted QuadraticVariationL2
open scoped NNReal ENNReal Topology
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
  {ℱ : Filtration ℝ≥0 mΩ} (hB : IsPreBrownianReal B μ)
include hB

private theorem integral_adapted_mul_centered_sq
    (hBmeas : ∀ t, Measurable (B t))
    (hfuture : ∀ {s t : ℝ≥0}, s ≤ t → ∀ {χ : Ω → ℝ}, Measurable[ℱ s] χ →
      IndepFun χ (fun ω ↦ B t ω - B s ω) μ) {t₀ t₁ : ℝ≥0} (ht : t₀ ≤ t₁)
    {χ : Ω → ℝ} (hχ : Measurable[ℱ t₀] χ) :
    ∫ ω, χ ω * ((B t₁ ω - B t₀ ω) ^ 2 - ((t₁ : ℝ) - t₀)) ∂μ = 0 := by
  have : IsProbabilityMeasure μ := hB.isGaussianProcess.isProbabilityMeasure
  have hχm : Measurable χ := hχ.mono (ℱ.le _) le_rfl
  have hYm : Measurable (fun ω ↦ (B t₁ ω - B t₀ ω) ^ 2 - ((t₁ : ℝ) - t₀)) := by fun_prop
  have hindep : IndepFun χ (fun ω ↦ (B t₁ ω - B t₀ ω) ^ 2 - ((t₁ : ℝ) - t₀)) μ := by
    have h := (hfuture ht hχ).comp
      measurable_id (by fun_prop : Measurable (fun x : ℝ ↦ x ^ 2 - ((t₁ : ℝ) - t₀)))
    simpa [Function.comp_def] using h
  rw [hindep.integral_fun_mul_eq_mul_integral hχm.aestronglyMeasurable hYm.aestronglyMeasurable,
      integral_increment_centered_mean hB ht, mul_zero]

/-- **Term I, per-`n` bound.** The `L²` norm² of the weighted fluctuation
`∑ₖ w_{tₖ}·((ΔBₖ)² − Δtₖ)` is at most `∑ₖ C²·2(Δtₖ)²` for any adapted weight process `w`
bounded by `C`: the cross terms vanish (`integral_adapted_mul_centered_sq`), and each
diagonal term is `≤ C²·2(Δtₖ)²` (pointwise `w² ≤ C²` plus
`integral_increment_sq_centered`). The weighted analogue of
`sum_increment_sq_sub_sq_integral`. -/
private theorem weighted_fluctuation_integral_le
    (hBmeas : ∀ t, Measurable (B t))
    (hBadapt : ∀ t, Measurable[ℱ t] (B t))
    (hfuture : ∀ {s t : ℝ≥0}, s ≤ t → ∀ {χ : Ω → ℝ}, Measurable[ℱ s] χ →
      IndepFun χ (fun ω ↦ B t ω - B s ω) μ)
    {w : ℝ≥0 → Ω → ℝ} (hw_adapt : ∀ s, Measurable[ℱ s] (w s))
    {C : ℝ} (hC : 0 ≤ C) (hw_bdd : ∀ s ω, |w s ω| ≤ C) (T : ℝ≥0) (n : ℕ) :
    ∫ ω, (∑ k ∈ Finset.range n,
        w (unifPart T n k) ω
          * ((B (unifPart T n (k + 1)) ω - B (unifPart T n k) ω) ^ 2
             - ((unifPart T n (k + 1) : ℝ) - unifPart T n k))) ^ 2 ∂μ
      ≤ ∑ k ∈ Finset.range n,
          C ^ 2 * (2 * ((unifPart T n (k + 1) : ℝ) - unifPart T n k) ^ 2) := by
  have : IsProbabilityMeasure μ := hB.isGaussianProcess.isProbabilityMeasure
  have hmono : Monotone (unifPart T n) := fun i j hij ↦ by simp only [unifPart]; gcongr
  set t : ℕ → ℝ≥0 := unifPart T n
  set Y : ℕ → Ω → ℝ := fun k ω ↦ (B (t (k + 1)) ω - B (t k) ω) ^ 2 - ((t (k + 1) : ℝ) - t k)
    with hY_def
  set a : ℕ → Ω → ℝ := fun k ω ↦ w (t k) ω * Y k ω with ha_def
  have hw_meas : ∀ s, Measurable (w s) := fun s ↦ (hw_adapt s).mono (ℱ.le _) le_rfl
  have hYL2 : ∀ k, MemLp (Y k) 2 μ := fun k ↦ memLp_increment_sq_centered_two hB (t k) (t (k + 1)) _
  have ha_aesm : ∀ k, AEStronglyMeasurable (a k) μ := fun k ↦
    (hw_meas (t k)).aestronglyMeasurable.mul (hYL2 k).aestronglyMeasurable
  have haL2 : ∀ k, MemLp (a k) 2 μ := fun k ↦
    MemLp.mono ((hYL2 k).const_mul C) (ha_aesm k) (ae_of_all _ fun ω ↦ by
      simp only [ha_def, Real.norm_eq_abs, abs_mul]
      rw [abs_of_nonneg hC]
      exact mul_le_mul_of_nonneg_right (hw_bdd _ _) (abs_nonneg _))
  have hint : ∀ k l, Integrable (fun ω ↦ a k ω * a l ω) μ :=
    fun k l ↦ (haL2 k).integrable_mul (haL2 l)
  have hY_adapt : ∀ k, Measurable[ℱ (t (k + 1))] (Y k) := fun k ↦
    (((hBadapt _).sub ((hBadapt _).mono (ℱ.mono (hmono (Nat.le_succ k))) le_rfl)).pow_const 2).sub measurable_const
  have ha_adapt : ∀ k, Measurable[ℱ (t (k + 1))] (a k) := fun k ↦
    ((hw_adapt (t k)).mono (ℱ.mono (hmono (Nat.le_succ k))) le_rfl).mul (hY_adapt k)
  have hcross : ∀ k ∈ Finset.range n, ∀ l ∈ Finset.range n, l ≠ k →
      ∫ ω, a k ω * a l ω ∂μ = 0 := by
    intro k _ l _ hlk
    rcases lt_or_gt_of_ne hlk with hlt | hgt
    · have hχ : Measurable[ℱ (t k)] (fun ω ↦ a l ω * w (t k) ω) :=
        ((ha_adapt l).mono (ℱ.mono (hmono (Nat.succ_le_of_lt hlt))) le_rfl).mul (hw_adapt (t k))
      have h := integral_adapted_mul_centered_sq hB hBmeas hfuture (hmono (Nat.le_succ k)) hχ
      rw [show (fun ω ↦ a k ω * a l ω)
            = (fun ω ↦ (a l ω * w (t k) ω)
                * ((B (t (k + 1)) ω - B (t k) ω) ^ 2 - ((t (k + 1) : ℝ) - t k)))
          from funext fun ω ↦ by simp only [ha_def, hY_def]; ring]
      exact h
    · have hχ : Measurable[ℱ (t l)] (fun ω ↦ a k ω * w (t l) ω) :=
        ((ha_adapt k).mono (ℱ.mono (hmono (Nat.succ_le_of_lt hgt))) le_rfl).mul (hw_adapt (t l))
      have h := integral_adapted_mul_centered_sq hB hBmeas hfuture (hmono (Nat.le_succ l)) hχ
      rw [show (fun ω ↦ a k ω * a l ω)
            = (fun ω ↦ (a k ω * w (t l) ω)
                * ((B (t (l + 1)) ω - B (t l) ω) ^ 2 - ((t (l + 1) : ℝ) - t l)))
          from funext fun ω ↦ by simp only [ha_def, hY_def]; ring]
      exact h
  have hdiag : ∀ k ∈ Finset.range n,
      ∫ ω, a k ω * a k ω ∂μ ≤ C ^ 2 * (2 * ((t (k + 1) : ℝ) - t k) ^ 2) := by
    intro k _
    have hgsq : ∀ ω, (w (t k) ω) ^ 2 ≤ C ^ 2 := fun ω ↦ by
      nlinarith [hw_bdd (t k) ω, abs_nonneg (w (t k) ω), sq_abs (w (t k) ω)]
    have hle : ∀ ω, a k ω * a k ω ≤ C ^ 2 * (Y k ω * Y k ω) := fun ω ↦ by
      simp only [ha_def]
      nlinarith [hgsq ω, mul_self_nonneg (Y k ω)]
    calc ∫ ω, a k ω * a k ω ∂μ
        ≤ ∫ ω, C ^ 2 * (Y k ω * Y k ω) ∂μ :=
          integral_mono (hint k k) (((hYL2 k).integrable_mul (hYL2 k)).const_mul _) hle
      _ = C ^ 2 * ∫ ω, Y k ω * Y k ω ∂μ := integral_const_mul _ _
      _ = C ^ 2 * (2 * ((t (k + 1) : ℝ) - t k) ^ 2) := by
          rw [show (fun ω ↦ Y k ω * Y k ω)
                = (fun ω ↦ ((B (t (k + 1)) ω - B (t k) ω) ^ 2 - ((t (k + 1) : ℝ) - t k)) ^ 2)
              from funext fun ω ↦ by simp only [hY_def]; ring,
              integral_increment_sq_centered hB (hmono (Nat.le_succ k))]
  calc ∫ ω, (∑ k ∈ Finset.range n, a k ω) ^ 2 ∂μ
      = ∫ ω, ∑ k ∈ Finset.range n, ∑ l ∈ Finset.range n, a k ω * a l ω ∂μ := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
        show (∑ k ∈ Finset.range n, a k ω) ^ 2
          = ∑ k ∈ Finset.range n, ∑ l ∈ Finset.range n, a k ω * a l ω
        rw [sq, Finset.sum_mul_sum]
    _ = ∑ k ∈ Finset.range n, ∑ l ∈ Finset.range n, ∫ ω, a k ω * a l ω ∂μ := by
        rw [integral_finsetSum _ fun k _ ↦ integrable_finsetSum _ fun l _ ↦ hint k l]
        exact Finset.sum_congr rfl fun k _ ↦ integral_finsetSum _ fun l _ ↦ hint k l
    _ ≤ ∑ k ∈ Finset.range n, C ^ 2 * (2 * ((t (k + 1) : ℝ) - t k) ^ 2) := by
        refine Finset.sum_le_sum fun k hk ↦ ?_
        rw [Finset.sum_eq_single k (fun l hl hlk ↦ hcross k hk l hl hlk) fun h ↦ absurd hk h]
        exact hdiag k hk

/-- **Term I → 0 in `L²`.** The weighted fluctuation `∑ₖ w_{tₖ}·((ΔBₖ)² − Δtₖ)` of a
bounded adapted weight process vanishes in `L²(μ)` as the mesh shrinks, with explicit
rate `2C²T²/n`. Squeeze of the per-`n` bound `weighted_fluctuation_integral_le` (the
weighted analogue of the `tendsto_qv` rate `2T²/n`). -/
private theorem tendsto_weighted_fluctuation
    (hBmeas : ∀ t, Measurable (B t))
    (hBadapt : ∀ t, Measurable[ℱ t] (B t))
    (hfuture : ∀ {s t : ℝ≥0}, s ≤ t → ∀ {χ : Ω → ℝ}, Measurable[ℱ s] χ →
      IndepFun χ (fun ω ↦ B t ω - B s ω) μ)
    {w : ℝ≥0 → Ω → ℝ} (hw_adapt : ∀ s, Measurable[ℱ s] (w s))
    {C : ℝ} (hC : 0 ≤ C) (hw_bdd : ∀ s ω, |w s ω| ≤ C) (T : ℝ≥0) :
    Tendsto (fun n : ℕ ↦
        ∫ ω, (∑ k ∈ Finset.range n,
            w (unifPart T n k) ω
              * ((B (unifPart T n (k + 1)) ω - B (unifPart T n k) ω) ^ 2
                 - ((unifPart T n (k + 1) : ℝ) - unifPart T n k))) ^ 2 ∂μ)
      atTop (𝓝 0) := by
  refine squeeze_zero' (g := fun n : ℕ ↦ 2 * C ^ 2 * (T : ℝ) ^ 2 / n)
    (Eventually.of_forall fun n ↦ integral_nonneg fun ω ↦ sq_nonneg _) ?_
    (by simpa using tendsto_const_div_atTop_nhds_zero_nat (2 * C ^ 2 * (T : ℝ) ^ 2))
  filter_upwards [eventually_gt_atTop 0] with n hn
  refine (weighted_fluctuation_integral_le hB hBmeas hBadapt hfuture hw_adapt hC hw_bdd T n).trans (le_of_eq ?_)
  have hΔ : ∀ k ∈ Finset.range n, ((unifPart T n (k + 1) : ℝ) - unifPart T n k) = (T : ℝ) / n :=
    fun k _ ↦ by simp only [unifPart]; push_cast; field_simp; ring
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [show (∑ k ∈ Finset.range n, C ^ 2 * (2 * ((unifPart T n (k + 1) : ℝ) - unifPart T n k) ^ 2))
        = ∑ _k ∈ Finset.range n, C ^ 2 * (2 * ((T : ℝ) / n) ^ 2)
      from Finset.sum_congr rfl fun k hk ↦ by rw [hΔ k hk],
      Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  field_simp

omit hB in
private theorem unifPart_le {T : ℝ≥0} {n k : ℕ} (hk : k ≤ n) : unifPart T n k ≤ T := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [unifPart]
  · exact mul_le_of_le_one_left zero_le
      ((div_le_one (Nat.cast_pos.2 hn)).2 (Nat.cast_le.2 hk))

/-- **Weighted quadratic variation, process-weight form, for almost surely continuous paths.**
For a bounded adapted weight process `w` whose paths are almost surely continuous on `[0,T]`, the
`w`-weighted sum of squared increments along the uniform partition of `[0,T]` converges in `L²(μ)`
to `∫₀ᵀ w_s ds`. The fluctuation engine (Term I) needs only adaptedness and boundedness of the
weight. The Riemann term (Term II) needs only measurability, boundedness and path continuity, so
there the weight is replaced by a version continuous on every path
(`exists_continuous_version_of_ae_continuousOn`): that keeps every hypothesis of
`tendsto_riemann_L2_process` and changes nothing on `[0,T]` almost surely. Adaptedness would not
survive that replacement, which is why it is done for Term II only. -/
theorem tendsto_weighted_qv_process_of_ae_continuous
    (hBmeas : ∀ t, Measurable (B t))
    (hBadapt : ∀ t, Measurable[ℱ t] (B t))
    (hfuture : ∀ {s t : ℝ≥0}, s ≤ t → ∀ {χ : Ω → ℝ}, Measurable[ℱ s] χ →
      IndepFun χ (fun ω ↦ B t ω - B s ω) μ)
    {w : ℝ≥0 → Ω → ℝ} (hw_adapt : ∀ s, Measurable[ℱ s] (w s))
    {C : ℝ} (hC0 : 0 ≤ C) (hw_bdd : ∀ s ω, |w s ω| ≤ C) (T : ℝ≥0)
    (hw_cont : ∀ᵐ ω ∂μ, ContinuousOn (fun s ↦ w s ω) (Set.Icc 0 T)) :
    Tendsto (fun n : ℕ ↦
        ∫ ω, (∑ k ∈ Finset.range n,
                w (unifPart T n k) ω
                  * (B (unifPart T n (k + 1)) ω - B (unifPart T n k) ω) ^ 2
              - ∫ s in Set.Ioc 0 T, w s ω ∂ItoIntegralL2.timeMeasure) ^ 2 ∂μ)
      atTop (𝓝 0) := by
  have : IsProbabilityMeasure μ := hB.isGaussianProcess.isProbabilityMeasure
  have hw_meas : ∀ s, Measurable (w s) := fun s ↦ (hw_adapt s).mono (ℱ.le _) le_rfl
  set Ssum : ℕ → Ω → ℝ := fun n ω ↦ ∑ k ∈ Finset.range n,
      w (unifPart T n k) ω * (B (unifPart T n (k + 1)) ω - B (unifPart T n k) ω) ^ 2 with hSsum
  set Rsum : ℕ → Ω → ℝ := fun n ω ↦ ∑ k ∈ Finset.range n,
      w (unifPart T n k) ω * ((unifPart T n (k + 1) : ℝ) - unifPart T n k) with hRsum
  set Ipath : Ω → ℝ := fun ω ↦ ∫ s in Set.Ioc 0 T, w s ω ∂ItoIntegralL2.timeMeasure with hIpath
  show Tendsto (fun n ↦ ∫ ω, (Ssum n ω - Ipath ω) ^ 2 ∂μ) atTop (𝓝 0)
  -- **Term I**: the fluctuation `Ssum − Rsum → 0` in `L²` (= `tendsto_weighted_fluctuation`)
  have hTermI : Tendsto (fun n ↦ ∫ ω, (Ssum n ω - Rsum n ω) ^ 2 ∂μ) atTop (𝓝 0) := by
    refine (tendsto_congr fun n ↦ ?_).mp
      (tendsto_weighted_fluctuation hB hBmeas hBadapt hfuture hw_adapt hC0 hw_bdd T)
    refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
    show (∑ k ∈ Finset.range n, w (unifPart T n k) ω
          * ((B (unifPart T n (k + 1)) ω - B (unifPart T n k) ω) ^ 2
            - ((unifPart T n (k + 1) : ℝ) - unifPart T n k))) ^ 2 = (Ssum n ω - Rsum n ω) ^ 2
    have hbase : (∑ k ∈ Finset.range n, w (unifPart T n k) ω
          * ((B (unifPart T n (k + 1)) ω - B (unifPart T n k) ω) ^ 2
            - ((unifPart T n (k + 1) : ℝ) - unifPart T n k))) = Ssum n ω - Rsum n ω := by
      simp only [hSsum, hRsum]
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hbase]
  -- **Term II**: the Riemann remainder `Rsum − Ipath → 0` in `L²` (the standalone lemma)
  -- for the Riemann term, pass to a version `v` of the weight that is continuous on every path
  obtain ⟨v, hv_meas, hv_cont, hv_bdd, hv⟩ :=
    exists_continuous_version_of_ae_continuousOn hw_meas T hw_cont hC0 hw_bdd
  have hvw : ∀ᵐ ω ∂μ, ∀ n, (∑ k ∈ Finset.range n,
        v (unifPart T n k) ω * ((unifPart T n (k + 1) : ℝ) - unifPart T n k)
      - ∫ s in Set.Ioc 0 T, v s ω ∂ItoIntegralL2.timeMeasure) ^ 2 = (Rsum n ω - Ipath ω) ^ 2 := by
    filter_upwards [hv] with ω hω n
    rw [Finset.sum_congr rfl fun k hk ↦ by
        rw [hω _ (unifPart_le (Finset.mem_range.mp hk).le)],
      setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ hω s hs.2]
  have hTermII : Tendsto (fun n ↦ ∫ ω, (Rsum n ω - Ipath ω) ^ 2 ∂μ) atTop (𝓝 0) :=
    (tendsto_riemann_L2_process hv_meas hv_cont hC0 hv_bdd T).congr fun n ↦
      integral_congr_ae (hvw.mono fun ω h ↦ h n)
  -- integrability of the two squared pieces (upper bounds for the squeeze)
  have hInt_I : ∀ n, Integrable (fun ω ↦ (Ssum n ω - Rsum n ω) ^ 2) μ := by
    intro n
    have heq : (fun ω ↦ Ssum n ω - Rsum n ω) = fun ω ↦ ∑ k ∈ Finset.range n,
        w (unifPart T n k) ω * ((B (unifPart T n (k + 1)) ω - B (unifPart T n k) ω) ^ 2
          - ((unifPart T n (k + 1) : ℝ) - unifPart T n k)) := by
      funext ω
      rw [hSsum, hRsum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    have hmemS : MemLp (fun ω ↦ Ssum n ω - Rsum n ω) 2 μ := by
      rw [heq]
      refine memLp_finsetSum _ fun k _ ↦ ?_
      have hZ : MemLp (fun ω ↦ (B (unifPart T n (k + 1)) ω - B (unifPart T n k) ω) ^ 2
          - ((unifPart T n (k + 1) : ℝ) - unifPart T n k)) 2 μ :=
        memLp_increment_sq_centered_two hB (unifPart T n k) (unifPart T n (k + 1)) _
      have haesm : AEStronglyMeasurable (fun ω ↦ w (unifPart T n k) ω
          * ((B (unifPart T n (k + 1)) ω - B (unifPart T n k) ω) ^ 2
            - ((unifPart T n (k + 1) : ℝ) - unifPart T n k))) μ :=
        (hw_meas _).aestronglyMeasurable.mul hZ.aestronglyMeasurable
      refine MemLp.mono (hZ.const_mul C) haesm (Eventually.of_forall fun ω ↦ ?_)
      simp only [Real.norm_eq_abs, abs_mul]
      rw [abs_of_nonneg hC0]
      exact mul_le_mul_of_nonneg_right (hw_bdd _ _) (abs_nonneg _)
    have hsq : (fun ω ↦ (Ssum n ω - Rsum n ω) ^ 2)
        = fun ω ↦ (Ssum n ω - Rsum n ω) * (Ssum n ω - Rsum n ω) := by funext ω; ring
    rw [hsq]; exact hmemS.integrable_mul hmemS
  have hInt_II : ∀ n, Integrable (fun ω ↦ (Rsum n ω - Ipath ω) ^ 2) μ := fun n ↦
    (integrable_riemann_defect_sq hv_meas hv_cont hC0 hv_bdd T n).congr (hvw.mono fun ω h ↦ h n)
  -- **Assembly**: `(Ssum−Ipath)² ≤ 2(Ssum−Rsum)² + 2(Rsum−Ipath)²`, squeeze both terms to `0`
  have hupper : Tendsto (fun n ↦ 2 * ∫ ω, (Ssum n ω - Rsum n ω) ^ 2 ∂μ
      + 2 * ∫ ω, (Rsum n ω - Ipath ω) ^ 2 ∂μ) atTop (𝓝 0) := by
    simpa using (hTermI.const_mul 2).add (hTermII.const_mul 2)
  refine squeeze_zero (fun n ↦ integral_nonneg fun ω ↦ sq_nonneg _) (fun n ↦ ?_) hupper
  have hptwise : ∀ ω, (Ssum n ω - Ipath ω) ^ 2
      ≤ 2 * (Ssum n ω - Rsum n ω) ^ 2 + 2 * (Rsum n ω - Ipath ω) ^ 2 := fun ω ↦ by
    nlinarith [sq_nonneg (Ssum n ω - 2 * Rsum n ω + Ipath ω)]
  calc ∫ ω, (Ssum n ω - Ipath ω) ^ 2 ∂μ
      ≤ ∫ ω, (2 * (Ssum n ω - Rsum n ω) ^ 2 + 2 * (Rsum n ω - Ipath ω) ^ 2) ∂μ :=
        integral_mono_of_nonneg (Eventually.of_forall fun ω ↦ sq_nonneg _)
          (((hInt_I n).const_mul 2).add ((hInt_II n).const_mul 2))
          (Eventually.of_forall hptwise)
    _ = 2 * ∫ ω, (Ssum n ω - Rsum n ω) ^ 2 ∂μ + 2 * ∫ ω, (Rsum n ω - Ipath ω) ^ 2 ∂μ := by
        rw [integral_add ((hInt_I n).const_mul 2) ((hInt_II n).const_mul 2),
          integral_const_mul, integral_const_mul]


end MathFin.CommonFiltration
