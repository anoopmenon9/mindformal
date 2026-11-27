import MindFormal.Tools.GroupsWorld.HilbertGlobal
import MindFormal.Tools.GroupsWorld.HilbertEnergy
import MindFormal.Tools.ReflectedLocal
set_option linter.style.header false
set_option maxSynthPendingDepth 5

/-! Linear-growth moments for the full original-source reflected equation.
The bound uses the Hilbert–Schmidt loading itself and is independent of
its Lipschitz constant and the number of source coordinates. -/

namespace MindFormal.GroupsWorld
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology
open ItoFiltration
open MathFin.ItoIntegralL2 (timeMeasure)

variable {Ω I J : Type*} [mΩ : MeasurableSpace Ω] [Fintype I] [Countable J]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ}

namespace HSLipschitzCoeff
variable (c : HSLipschitzCoeff ℱ I J) (hB : BrownianFiltration μ ℱ B)
  (reflect : PathReflection I) {T : ℝ≥0} {x₀ : Ω → I → ℝ}

theorem moment_bound_growth (hx₀ : StronglyMeasurable[ℱ 0] x₀) (hx₀2 : MemLp x₀ 2 μ) {K : ℝ≥0}
    (hb : ∀ z x, ‖c.drift z x‖ ≤ K * (1 + ‖x‖)) (ha : ∀ z x, ‖c.amp z x‖ ≤ K * (1 + ‖x‖))
    {Z : ℝ≥0 → Ω → I → ℝ} (hZ : c.IsSolution (T := T) hB reflect x₀ Z) :
    ∫⁻ ω, (⨆ t ≤ T, ‖Z t ω‖ₑ) ^ 2 ∂μ
      ≤ (((3 * reflect.lip ^ 2 : ℝ≥0) : ℝ≥0∞) * ∫⁻ ω, ‖x₀ ω‖ₑ ^ 2 ∂μ
          + ((6 * reflect.lip ^ 2 * K ^ 2 * (T + 4) * T
            : ℝ≥0) : ℝ≥0∞))
        * ENNReal.ofReal (Real.exp
          ((6 * reflect.lip ^ 2 * K ^ 2 * (T + 4) : ℝ≥0)
            * T)) := by
  obtain ⟨hc, had, hm, heq⟩ := hZ
  set X := hm.toLp _
  set U := c.freePath hB x₀ X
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
    filter_upwards [heq, c.continuous_freePath hB x₀ X] with ω h1 h2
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
    have hbd : ∫⁻ z in cutSet s, ‖c.drift z (X z)‖ₑ ^ 2 ∂(predMeasure ℱ μ T)
        ≤ 2 * (K : ℝ≥0∞) ^ 2 * (tm + Iψ) := by
      refine (LipschitzCoeff.cut_growth_le (K := K) X (Eventually.of_forall fun z ↦ ?_) s).trans ?_
      · rw [← ofReal_norm, ← ofReal_norm]
        calc ENNReal.ofReal ‖c.drift z (X z)‖ ≤ ENNReal.ofReal (K * (1 + ‖X z‖)) :=
              ENNReal.ofReal_le_ofReal (hb z (X z))
          _ = K * (1 + ENNReal.ofReal ‖X z‖) := by
              rw [ENNReal.ofReal_mul K.coe_nonneg, ENNReal.ofReal_add zero_le_one (norm_nonneg _),
                ENNReal.ofReal_one, ENNReal.ofReal_coe_nnreal]
      · gcongr; exact hX s
    have hamp : (∑ i, ∑' j, ∫⁻ z in cutSet s, ‖c.ampRows X i j z‖ₑ ^ 2
        ∂(predMeasure ℱ μ T)) ≤ 2 * (K : ℝ≥0∞) ^ 2 * (tm + Iψ) := by
      refine (c.cut_amp_energy X s).le.trans ?_
      refine (LipschitzCoeff.cut_growth_le (K := K) X
        (Eventually.of_forall fun z ↦ ?_) s).trans ?_
      · rw [← ofReal_norm, ← ofReal_norm]
        calc ENNReal.ofReal ‖c.amp z (X z)‖ ≤ ENNReal.ofReal (K * (1 + ‖X z‖)) :=
              ENNReal.ofReal_le_ofReal (ha z (X z))
          _ = K * (1 + ENNReal.ofReal ‖X z‖) := by
              rw [ENNReal.ofReal_mul K.coe_nonneg, ENNReal.ofReal_add zero_le_one (norm_nonneg _),
                ENNReal.ofReal_one, ENNReal.ofReal_coe_nnreal]
      · gcongr; exact hX s
    calc ψ s ≤ (reflect.lip : ℝ≥0∞) ^ 2 * ∫⁻ ω, (⨆ r ≤ s, ‖U r ω‖ₑ) ^ 2 ∂μ := ha' s
      _ ≤ (reflect.lip : ℝ≥0∞) ^ 2 * (3 * (E + tm * ∫⁻ z in cutSet s, ‖c.drift z (X z)‖ₑ ^ 2
            ∂(predMeasure ℱ μ T)
          + 4 * ∑ i, ∑' j, ∫⁻ z in cutSet s, ‖c.ampRows X i j z‖ₑ ^ 2 ∂(predMeasure ℱ μ T))) := by
          gcongr
          exact c.lintegral_iSup_freePath_sq hB hx₀ X s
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
    (ENNReal.pow_lt_top ENNReal.coe_lt_top) (c.lintegral_iSup_freePath_sq_lt_top hB hx₀ hx₀2 X T))
  have hle : ∀ t, ψ t ≤ ψ T := by
    intro t
    refine lintegral_mono_ae ?_
    filter_upwards [hfrz] with ω hω
    refine pow_le_pow_left₀ zero_le (iSup₂_le fun r _ ↦ ?_) 2
    rw [hω r]
    exact le_iSup₂ (f := fun r (_ : r ≤ T) ↦ ‖Z r ω‖ₑ) (min r T) (min_le_right r T)
  exact le_exp_of_le_add_integral hfin hle hrec

end HSLipschitzCoeff
end
end MindFormal.GroupsWorld
