import MindFormal.Tools.GroupsWorld.AffinePath
import MindFormal.Tools.GroupsWorld.HilbertEnergy
import MindFormal.Tools.ReflectedLocal
set_option linter.style.header false
set_option maxSynthPendingDepth 5

/-! A reflected moment estimate for a subsystem whose coefficients may
read the whole adapted state. Growth is required only in that subsystem.
This is the first-stage estimate needed before stopping learned variables. -/

namespace MindFormal.GroupsWorld
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology
open ItoFiltration
open MathFin.ItoIntegralL2 (timeMeasure)

variable {Ω I J : Type*} [mΩ : MeasurableSpace Ω] [Fintype I] [Countable J]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {T : ℝ≥0}

theorem reflectedPath_moment_growth (hB : BrownianFiltration μ ℱ B)
    (reflect : PathReflection I) {x₀ : Ω → I → ℝ}
    (hx₀ : StronglyMeasurable[ℱ 0] x₀) (hx₀2 : MemLp x₀ 2 μ)
    {β : ℝ≥0 × Ω → I → ℝ} (hβp : StronglyMeasurable[ℱ.predictable] β)
    (hβ : MemLp β 2 (predMeasure ℱ μ T))
    (a : ℝ≥0 × Ω → HilbertLoading I J) (hap : StronglyMeasurable[ℱ.predictable] a)
    (ha : MemLp a 2 (predMeasure ℱ μ T))
    {Z : ℝ≥0 → Ω → I → ℝ} (hc : ∀ ω, Continuous fun s ↦ Z s ω)
    (had : StronglyAdapted ℱ Z)
    (hm : MemLp (fun z : ℝ≥0 × Ω ↦ Z z.1 z.2) 2 (predMeasure ℱ μ T))
    (heq : ∀ᵐ ω ∂μ, ∀ t, Z t ω = reflectPath reflect T
      (fun s ↦ affineRowPath hB x₀ β (hilbertLoading_rows a hap ha) s ω) t)
    {K : ℝ≥0}
    (hb : ∀ᵐ z ∂(predMeasure ℱ μ T), ‖β z‖ ≤ K * (1 + ‖Z z.1 z.2‖))
    (hamp : ∀ᵐ z ∂(predMeasure ℱ μ T), ‖a z‖ ≤ K * (1 + ‖Z z.1 z.2‖)) :
    ∫⁻ ω, (⨆ t ≤ T, ‖Z t ω‖ₑ) ^ 2 ∂μ
      ≤ (((3 * reflect.lip ^ 2 : ℝ≥0) : ℝ≥0∞) * ∫⁻ ω, ‖x₀ ω‖ₑ ^ 2 ∂μ
          + ((6 * reflect.lip ^ 2 * K ^ 2 * (T + 4) * T : ℝ≥0) : ℝ≥0∞))
        * ENNReal.ofReal (Real.exp
          ((6 * reflect.lip ^ 2 * K ^ 2 * (T + 4) : ℝ≥0) * T)) := by
  set X := hm.toLp _
  set f := hilbertLoading_rows a hap ha
  set U := affineRowPath hB x₀ β f
  have hbg : ∀ᵐ z ∂(predMeasure ℱ μ T), ‖β z‖ ≤ K * (1 + ‖X z‖) := by
    filter_upwards [hb, hm.coeFn_toLp] with z h1 h2
    simpa only [X, h2] using h1
  have hag : ∀ᵐ z ∂(predMeasure ℱ μ T), ‖a z‖ ≤ K * (1 + ‖X z‖) := by
    filter_upwards [hamp, hm.coeFn_toLp] with z h1 h2
    simpa only [X, h2] using h1
  set C : ℝ≥0 := 6 * reflect.lip ^ 2 * K ^ 2 * (T + 4)
  set E := ∫⁻ ω, ‖x₀ ω‖ₑ ^ 2 ∂μ
  set ψ : ℝ≥0 → ℝ≥0∞ := fun s ↦ ∫⁻ ω, (⨆ r ≤ s, ‖Z r ω‖ₑ) ^ 2 ∂μ
  have hZp : StronglyMeasurable[ℱ.predictable] fun z : ℝ≥0 × Ω ↦ Z z.1 z.2 :=
    StronglyAdapted.isStronglyPredictable_of_leftContinuous had
      fun ω _ ↦ (hc ω).continuousWithinAt
  -- frozen after `T`
  have hfrz : ∀ᵐ ω ∂μ, ∀ r, Z r ω = Z (min r T) ω := by
    filter_upwards [heq] with ω hω r
    rw [hω r, hω (min r T)]
    exact (reflectPath_min reflect T _ r).symm
  -- (a) the reflection at most doubles the free path
  have ha' : ∀ s, ψ s ≤ (reflect.lip : ℝ≥0∞) ^ 2 * ∫⁻ ω, (⨆ r ≤ s, ‖U r ω‖ₑ) ^ 2 ∂μ := by
    intro s
    rw [← lintegral_const_mul' _ _ (by simp)]
    refine lintegral_mono_ae ?_
    filter_upwards [heq, affineRowPath_continuous hB x₀ hβ f] with ω h1 h2
    have hle : (⨆ r ≤ s, ‖Z r ω‖ₑ) ≤ reflect.lip * ⨆ r ≤ s, ‖U r ω‖ₑ := by
      refine iSup₂_le fun r hr ↦ ?_
      rw [h1 r]
      refine (enorm_reflectPath_le reflect T h2 r).trans ?_
      exact mul_le_mul_right (biSup_mono (f := fun r ↦ ‖U r ω‖ₑ)
        fun r' (hr' : r' ≤ r) ↦ hr'.trans hr) (reflect.lip : ℝ≥0∞)
    calc (⨆ r ≤ s, ‖Z r ω‖ₑ) ^ 2 ≤ (reflect.lip * ⨆ r ≤ s, ‖U r ω‖ₑ) ^ 2 :=
          pow_le_pow_left₀ zero_le hle 2
      _ = (reflect.lip : ℝ≥0∞) ^ 2 * (⨆ r ≤ s, ‖U r ω‖ₑ) ^ 2 := by ring
  -- (d) the state's cut squared size is at most the integral of `ψ`
  have hX : ∀ s, ∫⁻ z in cutSet s, ‖X z‖ₑ ^ 2 ∂(predMeasure ℱ μ T)
      ≤ ∫⁻ u in Set.Ioc 0 (min s T), ψ u ∂timeMeasure := by
    intro s
    have hg : Measurable[ℱ.predictable] fun z : ℝ≥0 × Ω ↦ ‖Z z.1 z.2‖ₑ ^ 2 := by
      let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
      exact hZp.measurable.enorm.pow_const 2
    have hcongr : ∫⁻ z in cutSet s, ‖X z‖ₑ ^ 2 ∂(predMeasure ℱ μ T)
        = ∫⁻ z in cutSet s, ‖Z z.1 z.2‖ₑ ^ 2 ∂(predMeasure ℱ μ T) := by
      refine lintegral_congr_ae (ae_restrict_of_ae ?_)
      filter_upwards [hm.coeFn_toLp] with z hz
      rw [hz]
    rw [hcongr, lintegral_cutSet' hg]
    refine lintegral_mono fun u ↦ lintegral_mono fun ω ↦ pow_le_pow_left₀ zero_le ?_ 2
    exact le_iSup₂ (f := fun r (_ : r ≤ u) ↦ ‖Z r ω‖ₑ) u le_rfl
  -- (b)+(c)+(d): the recursive bound
  have hrec : ∀ s, ψ s ≤ (((3 * reflect.lip ^ 2 : ℝ≥0) : ℝ≥0∞) * E + ((C * T : ℝ≥0) : ℝ≥0∞))
      + C * ∫⁻ u in Set.Ioc 0 (min s T), ψ u ∂timeMeasure := by
    intro s
    set tm := timeMeasure (Set.Ioc 0 (min s T))
    set Iψ := ∫⁻ u in Set.Ioc 0 (min s T), ψ u ∂timeMeasure
    have htm : tm ≤ T := by
      simp only [tm]
      rw [timeMeasure_Ioc_zero]; exact_mod_cast min_le_right s T
    have hbd : ∫⁻ z in cutSet s, ‖β z‖ₑ ^ 2 ∂(predMeasure ℱ μ T)
        ≤ 2 * (K : ℝ≥0∞) ^ 2 * (tm + Iψ) := by
      refine (LipschitzCoeff.cut_growth_le (K := K) X (hbg.mono fun z hz ↦ ?_) s).trans ?_
      · rw [← ofReal_norm, ← ofReal_norm]
        calc ENNReal.ofReal ‖β z‖ ≤ ENNReal.ofReal (K * (1 + ‖X z‖)) :=
              ENNReal.ofReal_le_ofReal hz
          _ = K * (1 + ENNReal.ofReal ‖X z‖) := by
              rw [ENNReal.ofReal_mul K.coe_nonneg, ENNReal.ofReal_add zero_le_one (norm_nonneg _),
                ENNReal.ofReal_one, ENNReal.ofReal_coe_nnreal]
      · gcongr; exact hX s
    have hamp : (∑ i, ∑' j, ∫⁻ z in cutSet s, ‖f i j z‖ₑ ^ 2
        ∂(predMeasure ℱ μ T)) ≤ 2 * (K : ℝ≥0∞) ^ 2 * (tm + Iψ) := by
      refine (hilbertLoading_rows_cut_energy a hap ha s).le.trans ?_
      refine (LipschitzCoeff.cut_growth_le (K := K) X
        (hag.mono fun z hz ↦ ?_) s).trans ?_
      · rw [← ofReal_norm, ← ofReal_norm]
        calc ENNReal.ofReal ‖a z‖ ≤ ENNReal.ofReal (K * (1 + ‖X z‖)) :=
              ENNReal.ofReal_le_ofReal hz
          _ = K * (1 + ENNReal.ofReal ‖X z‖) := by
              rw [ENNReal.ofReal_mul K.coe_nonneg, ENNReal.ofReal_add zero_le_one (norm_nonneg _),
                ENNReal.ofReal_one, ENNReal.ofReal_coe_nnreal]
      · gcongr; exact hX s
    calc ψ s ≤ (reflect.lip : ℝ≥0∞) ^ 2 * ∫⁻ ω, (⨆ r ≤ s, ‖U r ω‖ₑ) ^ 2 ∂μ := ha' s
      _ ≤ (reflect.lip : ℝ≥0∞) ^ 2 * (3 * (E + tm * ∫⁻ z in cutSet s, ‖β z‖ₑ ^ 2
            ∂(predMeasure ℱ μ T)
          + 4 * ∑ i, ∑' j, ∫⁻ z in cutSet s, ‖f i j z‖ₑ ^ 2 ∂(predMeasure ℱ μ T))) := by
          gcongr
          exact lintegral_iSup_affineRowPath_sq hB hx₀ hβp hβ f s
      _ ≤ (reflect.lip : ℝ≥0∞) ^ 2 * (3 * (E + tm * (2 * (K : ℝ≥0∞) ^ 2 * (tm + Iψ))
          + 4 * (2 * (K : ℝ≥0∞) ^ 2 * (tm + Iψ)))) := by
          gcongr
      _ ≤ (reflect.lip : ℝ≥0∞) ^ 2 * (3 * (E + T * (2 * (K : ℝ≥0∞) ^ 2 * (T + Iψ))
          + 4 * (2 * (K : ℝ≥0∞) ^ 2 * (T + Iψ)))) := by
          gcongr
      _ = (((3 * reflect.lip ^ 2 : ℝ≥0) : ℝ≥0∞) * E + ((C * T : ℝ≥0) : ℝ≥0∞)) + C * Iψ := by
          simp only [C]
          push_cast
          ring
  -- (f) finiteness and monotonicity
  have hfin : ψ T < ∞ := (ha' T).trans_lt (ENNReal.mul_lt_top
    (ENNReal.pow_lt_top ENNReal.coe_lt_top)
    (lintegral_iSup_affineRowPath_sq_lt_top hB hx₀ hx₀2 hβp hβ f T))
  have hle : ∀ t, ψ t ≤ ψ T := by
    intro t
    refine lintegral_mono_ae ?_
    filter_upwards [hfrz] with ω hω
    refine pow_le_pow_left₀ zero_le (iSup₂_le fun r _ ↦ ?_) 2
    rw [hω r]
    exact le_iSup₂ (f := fun r (_ : r ≤ T) ↦ ‖Z r ω‖ₑ) (min r T) (min_le_right r T)
  exact le_exp_of_le_add_integral hfin hle hrec

end
end MindFormal.GroupsWorld
