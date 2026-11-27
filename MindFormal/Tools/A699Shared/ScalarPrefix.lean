import MindFormal.Tools.ScalarOU
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A699Shared
noncomputable section
open Set MeasureTheory
open scoped NNReal

/-- Restriction to an initial compact interval retains the original time. -/
def prefixPath {S H : ℝ} (hSH : S ≤ H) (x : C(HorizonTime H, ℝ)) :
    C(HorizonTime S, ℝ) :=
  ⟨fun t ↦ x ⟨t, t.property.1, t.property.2.trans hSH⟩,
    x.continuous.comp (by fun_prop)⟩

theorem prefix_dynamics {S H : ℝ} (hS : 0 ≤ S) (hSH : S ≤ H)
    (x w : C(HorizonTime H, ℝ)) (f : ℝ → ℝ)
    (hx : ScalarDynamics (hS.trans hSH) x w f) :
    ScalarDynamics hS (prefixPath hSH x) (prefixPath hSH w) f := by
  obtain ⟨k, hk0, hkm, hkf, hke⟩ := hx.regulator
  refine ⟨hx.integrable.mono_set (by
    simp only [uIcc_of_le hS, uIcc_of_le (hS.trans hSH)]
    exact Icc_subset_Icc le_rfl hSH),
    ⟨prefixPath hSH k, hk0, fun _ _ h ↦ hkm h, ?_, fun t ↦ hke _⟩,
    fun t ↦ hx.nonnegative _⟩
  intro a b hab hp
  apply hkf _ _ hab
  intro t ht
  let s : HorizonTime S := ⟨t, t.property.1,
    (show (t : ℝ) ≤ (b : ℝ) from ht.2).trans b.property.2⟩
  exact hp s ht

/-- The constructed reflected OU solver commutes with restriction. This
derives horizon consistency from the primitive equation and minimal floor;
it is valid for all real targets, nonnegative starts and rates, and every
continuous driver. Consumers can evaluate an interior-time law using the
solver on that time's own compact horizon. -/
theorem scalarOU_prefix {S H start : ℝ} (hS : 0 ≤ S) (hSH : S ≤ H)
    (ν : ℝ≥0) (target : ℝ) (hs : 0 ≤ start) (w : C(HorizonTime H, ℝ)) :
    prefixPath hSH (scalarOU (hS.trans hSH) ν target start w) =
      scalarOU hS ν target start (prefixPath hSH w) := by
  let x := scalarOU (hS.trans hSH) ν target start w
  let y := scalarOU hS ν target start (prefixPath hSH w)
  have hx := prefix_dynamics hS hSH x w _
    (scalarOU_dynamics (hS.trans hSH) ν target hs w)
  have hy := scalarOU_dynamics hS ν target hs (prefixPath hSH w)
  have hzero : prefixPath hSH x ⟨0, le_rfl, hS⟩ = y ⟨0, le_rfl, hS⟩ := by
    change x ⟨0, le_rfl, hS.trans hSH⟩ = y ⟨0, le_rfl, hS⟩
    rw [scalarOU_initial _ ν target hs, scalarOU_initial _ ν target hs]
  ext t
  apply le_antisymm
  · apply scalar_same_innovation_order hS (prefixPath hSH x) y
      (prefixPath hSH w) _ _ hx hy t hzero.le
    intro s _ hxy
    change (ν : ℝ) * (target - x.IccExtend (hS.trans hSH) s) ≤
      (ν : ℝ) * (target - y.IccExtend hS s)
    simp only [ContinuousMap.coe_IccExtend, Set.IccExtend_val]
    rw [show Set.IccExtend (hS.trans hSH) x s = prefixPath hSH x s from
      Set.IccExtend_val (hS.trans hSH) x ⟨s, s.property.1, s.property.2.trans hSH⟩]
    exact mul_le_mul_of_nonneg_left (sub_le_sub_left hxy target) ν.coe_nonneg
  · apply scalar_same_innovation_order hS y (prefixPath hSH x)
      (prefixPath hSH w) _ _ hy hx t hzero.ge
    intro s _ hxy
    change (ν : ℝ) * (target - y.IccExtend hS s) ≤
      (ν : ℝ) * (target - x.IccExtend (hS.trans hSH) s)
    simp only [ContinuousMap.coe_IccExtend, Set.IccExtend_val]
    rw [show Set.IccExtend (hS.trans hSH) x s = prefixPath hSH x s from
      Set.IccExtend_val (hS.trans hSH) x ⟨s, s.property.1, s.property.2.trans hSH⟩]
    exact mul_le_mul_of_nonneg_left (sub_le_sub_left hxy target) ν.coe_nonneg

end
end MindFormal.A699Shared
