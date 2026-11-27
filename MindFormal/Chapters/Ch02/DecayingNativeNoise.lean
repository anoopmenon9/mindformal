import MindFormal.Run.RangedGaussian
import MindFormal.Tools.ItoExponential

set_option linter.style.header false

namespace MindFormal.DecayingNativeNoise
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal BigOperators
open ItoFiltration
variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]

theorem bracket_bound (M : StateMindData Ω N n T Λ J) {G Ka : ℝ≥0}
    (hG : ∀ a i j, |M.amp a (.inr (.inl i)) j| ≤ G)
    (hKa : ∀ a, ‖M.amp a‖ ≤ Ka * (1 + ‖a‖))
    (c : CoordinateIndex (Fin N) n T Λ) {C ν : ℝ}
    (hC : ∀ a, ∑ j, (M.amp a c j) ^ 2 ≤ C ^ 2) (hν : 0 < ν) :
    ∀ᵐ ω ∂M.μ, sqIntegral M.horizon (fun z j ↦
      mulWeightOn M.horizon (fun s (_ : Ω) ↦ expWeight ν M.horizon s)
        (expWeight_predictable ν M.horizon) (expWeight_bound hν.le M.horizon)
        (M.globalRow hG hKa c hC j) z) ω ≤
      ENNReal.ofReal (C ^ 2 * ((1 - Real.exp (-2 * ν * M.horizon)) / (2 * ν))) := by
  let := M.probability
  let f := fun j ↦ mulWeightOn M.horizon (fun s (_ : Ω) ↦ expWeight ν M.horizon s)
    (expWeight_predictable ν M.horizon) (expWeight_bound hν.le M.horizon)
    (M.globalRow hG hKa c hC j)
  have hprod : ∀ᵐ z ∂predMeasure M.filtration M.μ M.horizon,
      ∑ j, (f j z) ^ 2 ≤ C ^ 2 * expWeight ν M.horizon z.1 ^ 2 := by
    filter_upwards [M.globalRow_sq_sum_le hG hKa c hC,
      ae_all_iff.mpr fun j ↦ coeFn_mulWeightOn M.horizon
        (fun s (_ : Ω) ↦ expWeight ν M.horizon s)
        (expWeight_predictable ν M.horizon) (expWeight_bound hν.le M.horizon)
        (M.globalRow hG hKa c hC j)] with z hz he
    simp_rw [show ∀ j, f j z = expWeight ν M.horizon z.1 *
      M.globalRow hG hKa c hC j z from he, mul_pow, ← Finset.mul_sum]
    nlinarith [mul_le_mul_of_nonneg_left hz (sq_nonneg (expWeight ν M.horizon z.1))]
  have hp : MeasurableSet[M.filtration.predictable] {z : ℝ≥0 × Ω |
      ∑ j, (f j z) ^ 2 ≤ C ^ 2 * expWeight ν M.horizon z.1 ^ 2} := by
    let : MeasurableSpace (ℝ≥0 × Ω) := M.filtration.predictable
    apply measurableSet_le
    · exact Finset.measurable_sum _ fun j _ ↦ (Lp.stronglyMeasurable (f j)).measurable.pow_const 2
    · exact measurable_const.mul ((expWeight_predictable ν M.horizon).measurable.pow_const 2)
  have htime := ae_ae_of_ae_predMeasure hp hprod
  have ht : Integrable (fun s : ℝ ↦ C ^ 2 * expWeight ν M.horizon s ^ 2)
      (volume.restrict (Ioc (0 : ℝ) M.horizon)) :=
    (((by unfold expWeight; fun_prop :
      Continuous (fun s : ℝ ↦ expWeight ν M.horizon s ^ 2)).intervalIntegrable
        (μ := volume) 0 M.horizon).1).const_mul _
  filter_upwards [htime] with ω hω
  change sqIntegral M.horizon (fun z j ↦ f j z) ω ≤ _
  unfold sqIntegral
  calc
    _ ≤ ∫⁻ s, ENNReal.ofReal (C ^ 2 * expWeight ν M.horizon s ^ 2)
        ∂MathFin.ItoIntegralCLM.timeMeasure_T M.horizon := by
      apply lintegral_mono_ae
      filter_upwards [hω] with s hs
      have he (r : ℝ) : ‖r‖ₑ ^ 2 = ENNReal.ofReal (r ^ 2) := by
        rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg r), sq_abs]
      simp_rw [he]
      rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ sq_nonneg (f j (s,ω)))]
      exact ENNReal.ofReal_le_ofReal hs
    _ = ∫⁻ s in Ioc (0 : ℝ) M.horizon,
        ENNReal.ofReal (C ^ 2 * expWeight ν M.horizon s ^ 2) :=
      (time_coe_preserving M.horizon).lintegral_comp
        (f := fun s : ℝ ↦ ENNReal.ofReal (C ^ 2 * expWeight ν M.horizon s ^ 2))
        (by unfold expWeight; fun_prop)
    _ = ENNReal.ofReal (∫ s in Ioc (0 : ℝ) M.horizon,
        C ^ 2 * expWeight ν M.horizon s ^ 2) :=
      (ofReal_integral_eq_lintegral_ofReal ht (Eventually.of_forall fun _ ↦ by positivity)).symm
    _ = _ := by rw [integral_const_mul, expWeight_energy hν M.horizon]

theorem endpoint_tail (M : StateMindData Ω N n T Λ J) {G Ka : ℝ≥0}
    (hG : ∀ a i j, |M.amp a (.inr (.inl i)) j| ≤ G)
    (hKa : ∀ a, ‖M.amp a‖ ≤ Ka * (1 + ‖a‖))
    (c : CoordinateIndex (Fin N) n T Λ) {C ν z : ℝ}
    (hC : ∀ a, ∑ j, (M.amp a c j) ^ 2 ≤ C ^ 2)
    (positive_C : 0 < C) (positive_horizon : 0 < M.horizon) (hν : 0 < ν) (hz : 0 < z) :
    M.μ {ω | z ≤ |M.globalConvolution c ν ω|} ≤
      ENNReal.ofReal (2 * Real.exp (-z ^ 2 /
        (2 * (C ^ 2 * ((1 - Real.exp (-2 * ν * M.horizon)) / (2 * ν)))))) := by
  let := M.probability
  let f := fun j ↦ mulWeightOn M.horizon (fun s (_ : Ω) ↦ expWeight ν M.horizon s)
    (expWeight_predictable ν M.horizon) (expWeight_bound hν.le M.horizon)
    (M.globalRow hG hKa c hC j)
  have hv : 0 < C ^ 2 * ((1 - Real.exp (-2 * ν * M.horizon)) / (2 * ν)) := by
    have ht : (0 : ℝ) < M.horizon := positive_horizon
    have he : Real.exp (-2 * ν * M.horizon) < 1 :=
      Real.exp_lt_one_iff.mpr (by nlinarith [mul_pos hν ht])
    positivity
  have hb := itoVecCont_exp_bound_abs M.brownian f (H := M.horizon) le_rfl hz hv
  apply (measure_mono_ae ?_).trans hb
  filter_upwards [M.globalConvolution_eq_integral hG hKa c hC hν.le,
    bracket_bound M hG hKa c hC hν] with ω hi hq
  intro h
  exact ⟨⟨M.horizon, le_rfl, by simpa only [hi] using h⟩, hq⟩

end
end MindFormal.DecayingNativeNoise
