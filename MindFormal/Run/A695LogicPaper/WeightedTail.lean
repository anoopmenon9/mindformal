import MindFormal.Run.A630NativeMargins.WeightedMaximal
import MindFormal.Tools.ItoExponential

set_option linter.style.header false

namespace MindFormal.A695LogicPaper
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter GroupsWorld ItoFiltration
open CountableScopeRepair OriginalWindows A630NativeMargins
open scoped NNReal ENNReal BigOperators Topology
open MathFin.ItoIntegralL2 (timeMeasure)

variable {Ω J : Type*} [mΩ : MeasurableSpace Ω] [Fintype J]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  {H : ℝ≥0} {X : ℝ≥0 → Ω → ℝ} {loading : ℝ≥0 × Ω → J → ℝ}

theorem kernel_energy {ν : ℝ} (hν : 0 < ν) (H : ℝ≥0) :
    (∫⁻ s in Ioc (0 : ℝ≥0) H, ENNReal.ofReal (expWeight ν H s ^ 2) ∂timeMeasure) =
      ENNReal.ofReal ((1 - Real.exp (-2*ν*H))/(2*ν)) := by
  have hi : IntegrableOn (fun s : ℝ≥0 ↦ expWeight ν H s ^ 2) (Ioc 0 H) timeMeasure :=
    ((by unfold expWeight; fun_prop : Continuous _).integrableOn_Icc).mono_set
      Ioc_subset_Icc_self
  rw [← ofReal_integral_eq_lintegral_ofReal hi (.of_forall fun _ ↦ sq_nonneg _),
    setIntegral_Ioc_timeMeasure]
  congr 1
  calc
    _ = ∫ s in (0 : ℝ)..H, expWeight ν H s ^ 2 := by
      apply intervalIntegral.integral_congr
      intro s hs
      rw [uIcc_of_le H.coe_nonneg] at hs
      dsimp
      rw [max_eq_left hs.1]
    _ = _ := by
      rw [intervalIntegral.integral_of_le H.coe_nonneg]
      exact expWeight_energy hν H

/-- The exact bracket bound is pathwise in the original state-dependent
loading. The row may share every original source with every other row. -/
theorem weighted_row_energy (w : Window hB H X loading) {ν G : ℝ} (hν : 0 < ν)
    (bound : ∀ᵐ ω ∂μ, ∀ t ∈ Ioc 0 H, ∑ j, loading (t, ω) j ^ 2 ≤ G ^ 2) :
    ∀ᵐ ω ∂μ, sourceEnergy H (weightedRow hν w) ω ≤
      ENNReal.ofReal (G^2*((1-Real.exp (-2*ν*H))/(2*ν))) := by
  have hc := ae_time_of_pred (ae_all_iff.mpr fun j ↦
    coeFn_mulWeightOn H (fun s (_ : Ω) ↦ expWeight ν H s)
      (expWeight_predictable ν H) (expWeight_bound hν.le H) (w.row j))
  filter_upwards [w.row_native, hc, bound] with ω hn hc hb
  unfold sourceEnergy
  calc
    _ ≤ ∫⁻ s in Ioc 0 H,
        ENNReal.ofReal (G^2) * ENNReal.ofReal (expWeight ν H s ^ 2) ∂timeMeasure := by
      apply lintegral_mono_ae
      filter_upwards [hn, hc, ae_restrict_mem measurableSet_Ioc] with s hn hc hs
      rw [tsum_fintype]
      have he (j : J) : weightedRow hν w j (s, ω) =
          expWeight ν H s * (if s ≤ w.time ω then loading (s, ω) j else 0) :=
        (hc j).trans (congrArg (expWeight ν H s * ·) (hn j))
      simp_rw [he]
      by_cases ht : s ≤ w.time ω
      · simp only [ite_eq_left ht, Real.enorm_eq_ofReal_abs,
          ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs, mul_pow]
        rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦
          mul_nonneg (sq_nonneg _) (sq_nonneg _)), ← Finset.mul_sum,
          ← ENNReal.ofReal_mul (sq_nonneg G)]
        exact ENNReal.ofReal_le_ofReal (by
          nlinarith [mul_le_mul_of_nonneg_left (hb s hs)
            (sq_nonneg (expWeight ν H s))])
      · simp only [ite_eq_right ht, mul_zero, enorm_zero, zero_pow two_ne_zero,
          Finset.sum_const_zero, zero_le]
    _ = _ := by
      rw [lintegral_const_mul _ _, kernel_energy hν H,
        ← ENNReal.ofReal_mul (sq_nonneg G)]
      unfold expWeight
      fun_prop

/-- Maximal exponential price for the unstopped weighted innovation.
Only native original-row windows and their exhaustion are supplied. -/
theorem weighted_native_tail (w : ℕ → Window hB H X loading)
    (cover : ∀ᵐ ω ∂μ, ∃ k, (w k).time ω = H) {ν G b : ℝ} (hν : 0 < ν)
    (hb : 0 < b)
    (bound : ∀ᵐ ω ∂μ, ∀ t ∈ Ioc 0 H, ∑ j, loading (t, ω) j ^ 2 ≤ G ^ 2) :
    μ.real {ω | ∃ t ≤ H, b ≤ |discountedPrimitive ν H X t ω|} ≤
      rowPrice b (G^2*((1-Real.exp (-2*ν*H))/(2*ν))) := by
  let v := Window.cumulative w
  have hV : 0 ≤ G^2*((1-Real.exp (-2*ν*H))/(2*ν)) := by
    apply mul_nonneg (sq_nonneg G)
    apply div_nonneg _ (by positivity)
    exact sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith [H.coe_nonneg]))
  apply price_of_eventual _ (fun k ↦ {ω |
    (∃ t ≤ H, b ≤ |rowCont hB H (weightedRow hν (v k)) t ω|) ∧
    sourceEnergy H (weightedRow hν (v k)) ω ≤
      ENNReal.ofReal (G^2*((1-Real.exp (-2*ν*H))/(2*ν)))})
    (fun k ↦ row_bracket_tail_le hB H (weightedRow hν (v k)) hV hb)
  filter_upwards [weighted_rows_eventually_native w cover hν,
    ae_all_iff.mpr (fun k ↦ weighted_row_energy (v k) hν bound)]
    with ω ⟨K, hK⟩ he ⟨t, ht, hb⟩
  exact ⟨K, fun k hk ↦ ⟨⟨t, ht, by rwa [hK k hk t ht]⟩, he k⟩⟩

end
end MindFormal.A695LogicPaper
