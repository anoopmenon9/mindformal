import MindFormal.Tools.A699Shared.OrderedEquation
import MindFormal.Tools.ReceiptTiming.IntegralGronwall
set_option linter.style.header false

namespace MindFormal.A699Shared
noncomputable section
open Set MeasureTheory
open scoped NNReal Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem orderedVolterra_fixed_zero (L : C(ℝ, E →L[ℝ] E)) (H : ℝ≥0)
    (z : C(HorizonTime H, E →L[ℝ] E)) (hz : orderedVolterra L H z = z) : z = 0 := by
  let Z := z.IccExtend H.coe_nonneg
  have hb (t : ℝ) (ht : t ∈ Icc 0 (H : ℝ)) :
      ‖Z t‖ ≤ 0 + ∫ s in (0 : ℝ)..t, ‖L s‖ * ‖Z s‖ := by
    have he := congrArg (fun f : C(HorizonTime H, E →L[ℝ] E) ↦ f ⟨t, ht⟩) hz
    change (∫ s in (0 : ℝ)..t, L s * Z s) = z ⟨t, ht⟩ at he
    have he' : Z t = ∫ s in (0 : ℝ)..t, L s * Z s :=
      (Set.IccExtend_val H.coe_nonneg z ⟨t, ht⟩).trans he.symm
    rw [he', zero_add]
    apply (intervalIntegral.norm_integral_le_integral_norm ht.1).trans
    apply intervalIntegral.integral_mono_on ht.1
      ((L.continuous.mul Z.continuous).norm.intervalIntegrable _ _)
      ((L.continuous.norm.mul Z.continuous.norm).intervalIntegrable _ _)
    exact fun _ _ ↦ norm_mul_le _ _
  have hg := ReceiptTiming.integral_gronwall H.coe_nonneg
    (fun t ↦ ‖L t‖) (fun t ↦ ‖Z t‖) L.continuous.norm Z.continuous.norm
    (fun _ _ ↦ norm_nonneg _) hb
  apply ContinuousMap.ext
  intro t
  have ht := hg t t.property
  rw [show Z (t : ℝ) = z t from Set.IccExtend_val H.coe_nonneg z t, zero_mul] at ht
  exact norm_eq_zero.mp (le_antisymm ht (norm_nonneg _))

theorem orderedVolterra_unique (L : C(ℝ, E →L[ℝ] E)) (H : ℝ≥0)
    (c f g : C(HorizonTime H, E →L[ℝ] E))
    (hf : f = c + orderedVolterra L H f) (hg : g = c + orderedVolterra L H g) : f = g := by
  apply sub_eq_zero.mp
  apply orderedVolterra_fixed_zero L H
  rw [map_sub]
  have he := congrArg₂ (fun u v : C(HorizonTime H, E →L[ℝ] E) ↦ u - v) hf hg
  calc
    _ = (c + orderedVolterra L H f) - (c + orderedVolterra L H g) := by abel
    _ = f - g := he.symm

variable [CompleteSpace E]

/-- Any continuous solution of the chronological operator equation is the
constructed ordered series. The coefficient may be noncommuting and the
interval has no smallness restriction. -/
theorem orderedSeries_unique (L : C(ℝ, E →L[ℝ] E)) (H : ℝ≥0)
    (f : C(HorizonTime H, E →L[ℝ] E))
    (hf : f = ContinuousMap.const _ 1 + orderedVolterra L H f) :
    f = orderedSeries L H :=
  orderedVolterra_unique L H _ f _ hf (orderedSeries_equation L H)

end
end MindFormal.A699Shared
