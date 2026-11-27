import MindFormal.Tools.A630TwoRaces.Moving
import MindFormal.Tools.MeasurableReflectedODE
set_option linter.style.header false

namespace MindFormal.A630TwoRaces
noncomputable section
open Set MeasureTheory
open scoped NNReal

/-- Construct the auxiliary held leaky comparison for a measurable bounded
target field. No physical noise coefficient is changed by this construction. -/
theorem leaky_reference_exists {I : Type*} [Fintype I] {H ν M : ℝ}
    (hH : 0 ≤ H) (hν : 0 < ν) (T : ℝ → (I → ℝ) → I → ℝ)
    (hm : Measurable (Function.uncurry T)) {L : ℝ≥0}
    (hL : ∀ t ∈ Icc 0 H, LipschitzWith L (T t))
    (hT : ∀ t x i, 0 ≤ T t x i ∧ T t x i ≤ M)
    (start : I → ℝ) (hs : ∀ i, 0 ≤ start i ∧ start i ≤ M) :
    ∃ x : C(ℝ, I → ℝ), x 0 = start ∧
      (∀ t ∈ Icc 0 H, ∀ i, 0 ≤ x t i ∧ x t i ≤ M) ∧
      (∀ i, IntervalIntegrable (fun t ↦ T t (x t) i) volume 0 H) ∧
      ∀ t ∈ Icc 0 H, ∀ i,
        x t i = expConv ν (start i) (fun s ↦ T s (x s) i) t := by
  let d : ℝ → (I → ℝ) → I → ℝ := fun t x ↦ ν • (T t x - x)
  have hd : Measurable (Function.uncurry d) :=
    (hm.sub measurable_snd).const_smul ν
  have hdl (t) (ht : t ∈ Icc 0 H) :
      LipschitzWith (‖ν‖₊ * (L + 1)) (d t) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    have hh := ((hL t ht).sub LipschitzWith.id).dist_le_mul x y
    rw [dist_eq_norm] at hh ⊢
    simp only [id_eq] at hh
    have he : d t x - d t y = ν • ((T t x - x) - (T t y - y)) := by
      simp only [d, smul_sub]
    rw [he, norm_smul]
    simpa only [NNReal.coe_mul, NNReal.coe_add, NNReal.coe_one, coe_nnnorm,
      mul_assoc] using mul_le_mul_of_nonneg_left hh (norm_nonneg ν)
  have hdz (t) (_ : t ∈ Icc 0 H) : ‖d t 0‖ ≤ ν * max M 0 := by
    rw [show d t 0 = ν • T t 0 by simp [d], norm_smul,
      Real.norm_eq_abs, abs_of_pos hν]
    apply mul_le_mul_of_nonneg_left _ hν.le
    refine (pi_norm_le_iff_of_nonneg (le_max_right _ _)).mpr fun i ↦ ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (hT t 0 i).1]
    exact (hT t 0 i).2.trans (le_max_left _ _)
  let hi := timeDrift_intervalIntegrable hH d hd hdl (ν * max M 0) hdz
  obtain ⟨y, hy, -⟩ := timeReflectedODE_global_lipschitz hH (fun _ ↦ false)
    d hd hdl (ν * max M 0) hdz start 0
  let x : C(ℝ, I → ℝ) := y.IccExtend hH
  have he (t : HorizonTime H) (i : I) :
      y t i = start i + ∫ s in (0 : ℝ)..(t : ℝ), d s (x s) i := by
    have hh := congrArg (fun z : C(HorizonTime H, I → ℝ) ↦ z t i) hy
    have hint := (ContinuousLinearMap.proj i : (I → ℝ) →L[ℝ] ℝ).intervalIntegral_comp_comm
      ((hi y).mono_set (by
        rw [uIcc_of_le t.property.1, uIcc_of_le hH]
        exact Icc_subset_Icc le_rfl t.property.2))
    change (∫ s in (0 : ℝ)..(t : ℝ), d s (x s) i) =
      (∫ s in (0 : ℝ)..(t : ℝ), d s (x s)) i at hint
    have hh' : y t i = start i + (∫ s in (0 : ℝ)..(t : ℝ), d s (x s)) i := by
      simpa [timeReflectedPicard, productReflection, timeReflectedInput,
        horizonPrimitive, pathCoordinate, x] using hh.symm
    rw [← hint] at hh'
    exact hh'
  have hTi (i : I) : IntervalIntegrable (fun t ↦ T t (x t) i) volume 0 H := by
    apply (intervalIntegrable_const (c := max M 0)).mono_fun'
      (((measurable_pi_apply i).comp (hm.comp
        (measurable_id.prodMk x.continuous.measurable))).aestronglyMeasurable)
    exact .of_forall fun t ↦ by
      change ‖T t (x t) i‖ ≤ max M 0
      rw [Real.norm_eq_abs, abs_of_nonneg (hT t (x t) i).1]
      exact (hT t (x t) i).2.trans (le_max_left _ _)
  have hformula (t : HorizonTime H) (i : I) :
      y t i = expConv ν (start i) (fun s ↦ T s (x s) i) t := by
    let yi : C(HorizonTime H, ℝ) := ⟨fun s ↦ y s i, by fun_prop⟩
    have hh := linear_formula hH hν.le (start i) (fun s ↦ T s (x s) i)
      (hTi i) yi 0 (fun s ↦ by
        have hx : (fun r ↦ yi.IccExtend hH r) = fun r ↦ x r i := by rfl
        simpa only [yi, ContinuousMap.coe_mk, ContinuousMap.zero_apply, add_zero, hx,
          d, Pi.smul_apply,
          smul_eq_mul, Pi.sub_apply] using he s i) t
    simpa [yi, ReflectedOU.lift, ContinuousMap.IccExtend, Set.IccExtend] using hh
  have hxval (t : ℝ) (ht : t ∈ Icc 0 H) : x t = y ⟨t, ht⟩ :=
    Set.IccExtend_val hH y ⟨t, ht⟩
  refine ⟨x, ?_, ?_, hTi, ?_⟩
  · ext i
    rw [hxval 0 ⟨le_rfl, hH⟩, hformula, expConv_zero]
  · intro t ht i
    rw [hxval t ht, hformula]
    have hh := expConv_bounds hν ht.1 (hs i).1
      ((hTi i).mono_set (by
        rw [uIcc_of_le ht.1, uIcc_of_le hH]
        exact Icc_subset_Icc le_rfl ht.2))
      (fun s _ ↦ (hT s (x s) i).1) (fun s _ ↦ (hT s (x s) i).2)
    exact ⟨hh.1, hh.2.trans (max_le (hs i).2 le_rfl)⟩
  · intro t ht i
    rw [hxval t ht]
    exact hformula ⟨t, ht⟩ i

end
end MindFormal.A630TwoRaces
