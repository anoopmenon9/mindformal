import MindFormal.Tools.A699Shared.OrderedSeries
set_option linter.style.header false

namespace MindFormal.A699Shared
noncomputable section
open Set MeasureTheory Filter
open scoped NNReal Topology Nat

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def orderedVolterraLinear (L : C(ℝ, E →L[ℝ] E)) (H : ℝ≥0) :
    C(HorizonTime H, E →L[ℝ] E) →ₗ[ℝ] C(HorizonTime H, E →L[ℝ] E) where
  toFun f := ⟨fun t ↦ ∫ s in (0 : ℝ)..(t : ℝ), L s * f.IccExtend H.coe_nonneg s,
    (intervalIntegral.continuous_primitive
      ((L.continuous.mul (f.IccExtend H.coe_nonneg).continuous).intervalIntegrable) 0).comp
        continuous_subtype_val⟩
  map_add' f g := by
    ext t v
    change (∫ s in (0 : ℝ)..(t : ℝ),
      L s * (f.IccExtend H.coe_nonneg s + g.IccExtend H.coe_nonneg s)) v = _
    simp only [mul_add]
    have he := intervalIntegral.integral_add (μ := volume)
      ((L.continuous.mul (f.IccExtend H.coe_nonneg).continuous).intervalIntegrable _ _)
      ((L.continuous.mul (g.IccExtend H.coe_nonneg).continuous).intervalIntegrable 0 (t : ℝ))
    exact congrArg (fun M : E →L[ℝ] E ↦ M v) he
  map_smul' r f := by
    ext t v
    change (∫ s in (0 : ℝ)..(t : ℝ), L s * (r • f.IccExtend H.coe_nonneg s)) v = _
    simp only [mul_smul_comm, intervalIntegral.integral_smul]
    rfl

theorem orderedVolterraLinear_bound (L : C(ℝ, E →L[ℝ] E)) (H : ℝ≥0)
    (f : C(HorizonTime H, E →L[ℝ] E)) :
    ‖orderedVolterraLinear L H f‖ ≤ coefficientMass L H * ‖f‖ := by
  have hA := coefficientMass_nonneg L H.coe_nonneg
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro t
  change ‖∫ s in (0 : ℝ)..(t : ℝ), L s * f.IccExtend H.coe_nonneg s‖ ≤ _
  apply (intervalIntegral.norm_integral_le_integral_norm t.property.1).trans
  calc
    _ ≤ ∫ s in (0 : ℝ)..(t : ℝ), ‖L s‖ * ‖f‖ := by
      apply intervalIntegral.integral_mono_on t.property.1
        ((L.continuous.mul (f.IccExtend H.coe_nonneg).continuous).norm.intervalIntegrable _ _)
        ((L.continuous.norm.mul continuous_const).intervalIntegrable _ _)
      intro s _
      exact (norm_mul_le _ _).trans
        (mul_le_mul_of_nonneg_left (f.norm_coe_le_norm _) (norm_nonneg _))
    _ = coefficientMass L t * ‖f‖ := intervalIntegral.integral_mul_const _ _
    _ ≤ coefficientMass L H * ‖f‖ :=
      mul_le_mul_of_nonneg_right (coefficientMass_mono L t.property.1 t.property.2)
        (norm_nonneg _)

def orderedVolterra (L : C(ℝ, E →L[ℝ] E)) (H : ℝ≥0) :
    C(HorizonTime H, E →L[ℝ] E) →L[ℝ] C(HorizonTime H, E →L[ℝ] E) :=
  (orderedVolterraLinear L H).mkContinuous (coefficientMass L H)
    (orderedVolterraLinear_bound L H)

theorem orderedVolterra_term (L : C(ℝ, E →L[ℝ] E)) (H : ℝ≥0) (j : ℕ) :
    orderedVolterra L H (orderedTermPath L H j) = orderedTermPath L H (j + 1) := by
  apply ContinuousMap.ext
  intro t
  change (∫ s in (0 : ℝ)..(t : ℝ),
    L s * (orderedTermPath L H j).IccExtend H.coe_nonneg s) =
      ∫ s in (0 : ℝ)..(t : ℝ), L s * orderedTerm L j s
  apply intervalIntegral.integral_congr
  intro s hs
  rw [uIcc_of_le t.property.1] at hs
  dsimp only
  rw [show (orderedTermPath L H j).IccExtend H.coe_nonneg s =
      orderedTermPath L H j ⟨s, hs.1, hs.2.trans t.property.2⟩ from
    Set.IccExtend_val H.coe_nonneg (orderedTermPath L H j) ⟨s, hs.1, hs.2.trans t.property.2⟩]
  rfl

variable [CompleteSpace E]

/-- The convergent ordered series solves the full operator integral
equation. This identifies the series as a propagator, rather than an
unrelated family with a factorial bound. -/
theorem orderedSeries_equation (L : C(ℝ, E →L[ℝ] E)) (H : ℝ≥0) :
    orderedSeries L H = ContinuousMap.const _ 1 + orderedVolterra L H (orderedSeries L H) := by
  have hm := (orderedVolterra L H).map_tsum (orderedTermPath_summable L H)
  change orderedVolterra L H (orderedSeries L H) = _ at hm
  simp only [orderedVolterra_term] at hm
  rw [hm]
  have hs := (orderedTermPath_summable L H).sum_add_tsum_nat_add 1
  have h0 : orderedTermPath L H 0 = ContinuousMap.const _ 1 := by
    ext t v
    rfl
  simpa only [Finset.sum_range_one, h0, orderedSeries] using hs.symm

end
end MindFormal.A699Shared
