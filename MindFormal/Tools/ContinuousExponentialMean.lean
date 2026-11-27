import MindFormal.Tools.ItoExponential
set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false

/-! Terminal exponential estimates for the existing common-filtration integral.
The elementary exponential identity is imported from `ItoExponential`; the
passage to the continuous integral uses its existing simple approximants.
-/

namespace MindFormal
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

namespace ItoFiltration

variable {Ω J : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
  {ℱ : Filtration ℝ≥0 mΩ} {B : J → ℝ≥0 → Ω → ℝ}
  [Fintype J] [IsProbabilityMeasure μ]

/-- The terminal exponential of elementary predictable integrands has mean one. -/
theorem lintegral_simple_terminal_exp (hB : BrownianFiltration μ ℱ B)
    (V : J → SimpleProcess ℝ ℱ) (H : ℝ≥0) (l : ℝ) :
    (∫⁻ ω, ENNReal.ofReal (Real.exp (l * (∑ j, simpleIto B j (V j) H ω) -
      l ^ 2 * (sqIntegral H (fun z j ↦ V j z.1 z.2) ω).toReal / 2)) ∂μ) = 1 := by
  let n := (bandGrid V H ∅).card - 1
  have hsum := simpleIto_eq_gridSum (B := B) V H ∅ (k := n) le_rfl
  have hsq := lintegral_simple_sq V H ∅ (k := n) le_rfl
  rw [bandTime_last] at hsum hsq
  have hnonneg : ∀ ω, 0 ≤ BrownianFiltration.gridBracket
      (bandTime V H ∅) (bandValue V H ∅) n ω := by
    intro ω
    exact Finset.sum_nonneg fun i _ ↦ mul_nonneg
      (sub_nonneg.mpr (by
        exact_mod_cast gridOf.mono (bandGrid_nonempty V H ∅) (Nat.le_succ i)))
      (Finset.sum_nonneg fun j _ ↦ sq_nonneg _)
  simp_rw [hsum, show ∀ ω, sqIntegral H (fun z j ↦ V j z.1 z.2) ω =
    ENNReal.ofReal (BrownianFiltration.gridBracket
      (bandTime V H ∅) (bandValue V H ∅) n ω) from hsq,
    ENNReal.toReal_ofReal (hnonneg _)]
  exact BrownianFiltration.lintegral_gridExp hB
    (gridOf.mono (bandGrid_nonempty V H ∅)) (measurable_bandValue V H ∅) l n

/-- The squared path error of the standard simple approximants tends to zero
almost surely. This uses the already proved summable mean error estimate. -/
theorem ae_sqIntegral_approx_sub_control {T H : ℝ≥0} (hH : H ≤ T)
    (f : J → Lp ℝ 2 (predMeasure ℱ μ T)) :
    ∀ᵐ ω ∂μ, (∀ n, sqIntegral H
      (fun z j ↦ (approx T (f j) n).val z.1 z.2 - f j z) ω < ⊤) ∧ Tendsto
      (fun n ↦ sqIntegral H (fun z j ↦ (approx T (f j) n).val z.1 z.2 - f j z) ω)
      atTop (𝓝 0) := by
  let D := fun n ω ↦ sqIntegral H
    (fun z j ↦ (approx T (f j) n).val z.1 z.2 - f j z) ω
  have hm : ∀ n, Measurable (D n) := by
    intro n
    apply measurable_sqIntegral
    exact measurable_pi_iff.mpr fun j ↦
      (((approx T (f j) n).val.isStronglyPredictable.measurable).sub
        (Lp.stronglyMeasurable (f j)).measurable).mono ℱ.predictable_le_prod le_rfl
  have hs : Summable (fun n : ℕ ↦ (Fintype.card J : ℝ) * (4⁻¹ : ℝ) ^ n) :=
    (summable_geometric_of_abs_lt_one (by norm_num : |(4⁻¹ : ℝ)| < 1)).mul_left _
  have hi : (∫⁻ ω, ∑' n, D n ω ∂μ) < ⊤ := by
    rw [lintegral_tsum (fun n ↦ (hm n).aemeasurable)]
    exact (ENNReal.tsum_le_tsum fun n ↦ lintegral_sqIntegral_approx_sub hH f n).trans_lt
      hs.tsum_ofReal_lt_top
  filter_upwards [ae_lt_top (Measurable.tsum hm) hi.ne] with ω hω
  exact ⟨fun n ↦ (ENNReal.le_tsum n).trans_lt hω,
    ENNReal.tendsto_atTop_zero_of_tsum_ne_top hω.ne⟩

/-- Predictable square-integrable loadings have finite path energy almost surely. -/
theorem ae_sqIntegral_lt_top {T H : ℝ≥0} (hH : H ≤ T)
    (f : J → Lp ℝ 2 (predMeasure ℱ μ T)) :
    ∀ᵐ ω ∂μ, sqIntegral H (fun z j ↦ f j z) ω < ⊤ := by
  have hfm : Measurable[ℱ.predictable] (fun z j ↦ f j z) := by
    let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
    exact measurable_pi_iff.mpr fun j ↦ (Lp.stronglyMeasurable (f j)).measurable
  apply ae_lt_top (measurable_sqIntegral (hfm.mono ℱ.predictable_le_prod le_rfl))
  apply ne_top_of_le_ne_top _
    ((lintegral_sqIntegral hH hfm).le.trans (setLIntegral_le_lintegral _ _))
  rw [lintegral_finsetSum _ (fun j _ ↦ by
    let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
    exact (Lp.stronglyMeasurable (f j)).measurable.enorm.pow_const 2)]
  apply ENNReal.sum_ne_top.mpr
  intro j _
  rw [← eLpNorm_two_sq (Lp.aestronglyMeasurable (f j))]
  exact ENNReal.pow_ne_top (Lp.eLpNorm_ne_top (f j))

omit [IsProbabilityMeasure μ] in
/-- Fatou's lemma preserves a uniform upper bound under almost-sure convergence. -/
theorem lintegral_le_of_ae_tendsto {X : ℕ → Ω → ℝ≥0∞} {Y : Ω → ℝ≥0∞}
    (hX : ∀ n, Measurable (X n)) (hlim : ∀ᵐ ω ∂μ, Tendsto (fun n ↦ X n ω) atTop (𝓝 (Y ω)))
    {c : ℝ≥0∞} (hbound : ∀ n, (∫⁻ ω, X n ω ∂μ) ≤ c) :
    (∫⁻ ω, Y ω ∂μ) ≤ c := by
  calc
    _ = ∫⁻ ω, liminf (fun n ↦ X n ω) atTop ∂μ := by
      exact lintegral_congr_ae (hlim.mono fun ω hω ↦ hω.liminf_eq.symm)
    _ ≤ liminf (fun n ↦ ∫⁻ ω, X n ω ∂μ) atTop := lintegral_liminf_le hX
    _ ≤ c := liminf_le_of_frequently_le' (Eventually.of_forall hbound).frequently

/-- The continuous common-filtration integral has exponential mean at most one,
for every real tilt. The loading may depend on the state or the past. -/
theorem lintegral_itoVecCont_terminal_exp_le (hB : BrownianFiltration μ ℱ B)
    {T H : ℝ≥0} (hH : H ≤ T) (f : J → Lp ℝ 2 (predMeasure ℱ μ T)) (l : ℝ) :
    (∫⁻ ω, ENNReal.ofReal (Real.exp (l * itoVecCont B T f H ω -
      l ^ 2 * (sqIntegral H (fun z j ↦ f j z) ω).toReal / 2)) ∂μ) ≤ 1 := by
  classical
  let V := fun n j ↦ (approx T (f j) n).val
  let M := fun n ω ↦ ∑ j, simpleIto B j (V n j) H ω
  let Q := sqIntegral H (fun z j ↦ f j z)
  let D := fun n ↦ sqIntegral H (fun z j ↦ V n j z.1 z.2 - f j z)
  have hfm : Measurable (fun z j ↦ f j z) := measurable_pi_iff.mpr fun j ↦
    ((Lp.stronglyMeasurable (f j)).measurable).mono ℱ.predictable_le_prod le_rfl
  have hVm : ∀ n, Measurable (fun z : ℝ≥0 × Ω ↦ fun j ↦ V n j z.1 z.2) := fun n ↦
    measurable_pi_iff.mpr fun j ↦ ((V n j).isStronglyPredictable.measurable).mono
      ℱ.predictable_le_prod le_rfl
  have hMm : ∀ n, Measurable (M n) := fun n ↦ Finset.measurable_sum _ fun j _ ↦
    (simpleIto_measurable hB j (V n j) H).mono (ℱ.le H) le_rfl
  have hQm : Measurable Q := measurable_sqIntegral hfm
  have hDm : ∀ n, Measurable (D n) := fun n ↦ measurable_sqIntegral ((hVm n).sub hfm)
  have hMlim : ∀ᵐ ω ∂μ, Tendsto (fun n ↦ M n ω) atTop
      (𝓝 (itoVecCont B T f H ω)) := by
    filter_upwards [ae_all_iff.mpr fun j ↦ ae_tendstoUniformlyOn hB j T (f j)] with ω hω
    refine tendsto_finsetSum _ fun j _ ↦ ?_
    rw [itoCont, min_eq_left hH]
    exact (hω j).1.tendsto_at (Set.mem_Iic.mpr hH)
  have hQn : ∀ n ω, sqIntegral H (fun z j ↦ V n j z.1 z.2) ω ≠ ⊤ := by
    intro n ω
    have hs := lintegral_simple_sq (V n) H ∅ (k := (bandGrid (V n) H ∅).card - 1)
      le_rfl ω
    rw [bandTime_last] at hs
    change sqIntegral H (fun z j ↦ V n j z.1 z.2) ω = _ at hs
    rw [hs]
    exact ENNReal.ofReal_ne_top
  have heta : ∀ η : ℝ≥0, 0 < η →
      (∫⁻ ω, ENNReal.ofReal (Real.exp (l * itoVecCont B T f H ω -
        l ^ 2 * (1 + η) * (Q ω).toReal / 2)) ∂μ) ≤ 1 := by
    intro η hη
    let W := fun n ω ↦ ENNReal.ofReal (Real.exp (l * M n ω - l ^ 2 *
      ((1 + η) * (Q ω).toReal + (1 + (η : ℝ)⁻¹) * (D n ω).toReal) / 2))
    have hWm : ∀ n, Measurable (W n) := fun n ↦
      ENNReal.measurable_ofReal.comp ((measurable_const.mul (hMm n)).sub
        ((measurable_const.mul ((measurable_const.mul hQm.ennreal_toReal).add
          (measurable_const.mul (hDm n).ennreal_toReal))).div_const 2)).exp
    have hWlim : ∀ᵐ ω ∂μ, Tendsto (fun n ↦ W n ω) atTop
        (𝓝 (ENNReal.ofReal (Real.exp (l * itoVecCont B T f H ω -
          l ^ 2 * (1 + η) * (Q ω).toReal / 2)))) := by
      filter_upwards [hMlim, ae_sqIntegral_approx_sub_control hH f] with ω hM hD
      have hd : Tendsto (fun n ↦ (D n ω).toReal) atTop (𝓝 0) := by
        have ht := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hD.2
        simpa only [ENNReal.toReal_zero, Function.comp_def] using ht
      have hc : Tendsto (fun _n : ℕ ↦ (1 + (η : ℝ)) * (Q ω).toReal) atTop
          (𝓝 ((1 + (η : ℝ)) * (Q ω).toReal)) := tendsto_const_nhds
      have ht := (hM.const_mul l).sub
        (((hc.add (hd.const_mul (1 + (η : ℝ)⁻¹))).const_mul (l ^ 2)).div_const 2)
      simpa only [W, mul_zero, add_zero, mul_assoc] using ENNReal.tendsto_ofReal ht.rexp
    apply lintegral_le_of_ae_tendsto hWm hWlim
    intro n
    refine (lintegral_mono_ae ?_).trans (lintegral_simple_terminal_exp hB (V n) H l).le
    filter_upwards [ae_sqIntegral_lt_top hH f, ae_sqIntegral_approx_sub_control hH f]
      with ω hQ hD
    have hs : ((fun z j ↦ f j z) + ((fun z : ℝ≥0 × Ω ↦ fun j ↦ V n j z.1 z.2) -
        fun z j ↦ f j z)) = fun z : ℝ≥0 × Ω ↦ fun j ↦ V n j z.1 z.2 := by
      funext z j
      simp
    have hsq := sqIntegral_add_le (H := H) hfm ((hVm n).sub hfm) hη ω
    rw [hs] at hsq
    change sqIntegral H (fun z j ↦ V n j z.1 z.2) ω ≤
      ((1 + η : ℝ≥0) : ℝ≥0∞) * Q ω + ((1 + η⁻¹ : ℝ≥0) : ℝ≥0∞) * D n ω at hsq
    have hqfin : ((1 + η : ℝ≥0) : ℝ≥0∞) * Q ω ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.coe_ne_top hQ.ne
    have hdfin : ((1 + η⁻¹ : ℝ≥0) : ℝ≥0∞) * D n ω ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.coe_ne_top (hD.1 n).ne
    have hr := ENNReal.toReal_mono
      (ENNReal.add_ne_top.mpr ⟨hqfin, hdfin⟩) hsq
    rw [ENNReal.toReal_add hqfin hdfin] at hr
    simp only [ENNReal.toReal_mul, ENNReal.coe_toReal,
      NNReal.coe_add, NNReal.coe_one, NNReal.coe_inv] at hr
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by
      dsimp [W, M]
      nlinarith [sq_nonneg l]))
  let r := fun n : ℕ ↦ (1 / ((n : ℝ≥0) + 1))
  have hr : Tendsto (fun n ↦ (r n : ℝ)) atTop (𝓝 0) := by
    simp only [r, NNReal.coe_div, NNReal.coe_one, NNReal.coe_add, NNReal.coe_natCast]
    exact tendsto_one_div_add_atTop_nhds_zero_nat
  apply lintegral_le_of_ae_tendsto (X := fun n ω ↦ ENNReal.ofReal
    (Real.exp (l * itoVecCont B T f H ω - l ^ 2 * (1 + r n) * (Q ω).toReal / 2)))
  · intro n
    exact ENNReal.measurable_ofReal.comp (((measurable_const.mul
      ((itoVecCont_spec hB T f).2.2.1 H).measurable).mono (ℱ.le H) le_rfl).sub
      ((measurable_const.mul hQm.ennreal_toReal).div_const 2)).exp
  · exact Eventually.of_forall fun ω ↦ by
      have hc : Tendsto (fun _n : ℕ ↦ l * itoVecCont B T f H ω) atTop
          (𝓝 (l * itoVecCont B T f H ω)) := tendsto_const_nhds
      have h1 : Tendsto (fun _n : ℕ ↦ (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
      have ht := hc.sub ((((h1.add hr).const_mul (l ^ 2)).mul_const
        (Q ω).toReal).div_const 2)
      simpa only [add_zero, mul_one] using ENNReal.tendsto_ofReal ht.rexp
  · exact fun n ↦ heta (r n) (by dsimp [r]; positivity)

end ItoFiltration
end
end MindFormal
