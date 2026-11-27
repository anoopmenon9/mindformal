import MindFormal.Tools.PathwiseContinuation
set_option linter.style.header false

/-! Coordinate increments of an existing reflected integral equation.
Only reflected coordinates receive a nonnegative regulator increment. -/
namespace MindFormal.A617Settling
noncomputable section
open Set MeasureTheory

theorem reflectedForcing_increment {H : ℝ} {I : Type*} [Fintype I]
    (hH : 0 ≤ H) (reflect : I → Bool) (f : ℝ → I → ℝ)
    (hf : IntervalIntegrable f volume 0 H) (s : I → ℝ)
    (w x : C(HorizonTime H, I → ℝ))
    (hx : reflectedForcing hH reflect f hf s w = x)
    (a b : HorizonTime H) (hab : a ≤ b) (j : I) :
    (∫ r in (a : ℝ)..(b : ℝ), f r) j+(w b j-w a j) ≤ x b j-x a j := by
  let z := forcingInput hH f hf s w
  let k := fun t ↦ if reflect j then floorRegulator (pathCoordinate z j) t else 0
  have he (t : HorizonTime H) : x t j = z t j+k t := by
    rw [← hx]
    cases hj : reflect j <;>
      simp [reflectedForcing,productReflection,floorReflection,
        pathCoordinate,floorRegulatorCM,z,k,hj]
  have hkm : k a ≤ k b := by
    dsimp only [k]
    split_ifs
    · exact floorRegulator_monotone _ hab
    · exact le_rfl
  have hsub (t : HorizonTime H) : uIcc (0 : ℝ) (t : ℝ) ⊆ uIcc 0 H := by
    rw [uIcc_of_le t.property.1,uIcc_of_le hH]
    exact Icc_subset_Icc le_rfl t.property.2
  have hsub' : uIcc (a : ℝ) (b : ℝ) ⊆ uIcc 0 H := by
    rw [uIcc_of_le (show (a : ℝ) ≤ b from hab),uIcc_of_le hH]
    exact Icc_subset_Icc a.property.1 b.property.2
  have hi := intervalIntegral.integral_add_adjacent_intervals
    (hf.mono_set (hsub a)) (hf.mono_set hsub')
  have hi' := congrArg (fun v : I → ℝ ↦ v j) hi
  have ha := he a
  have hb := he b
  change x a j = (s+(∫ r in (0 : ℝ)..(a : ℝ), f r)+w a) j+k a at ha
  change x b j = (s+(∫ r in (0 : ℝ)..(b : ℝ), f r)+w b) j+k b at hb
  change (∫ r in (0 : ℝ)..(a : ℝ), f r) j+
    (∫ r in (a : ℝ)..(b : ℝ), f r) j =
      (∫ r in (0 : ℝ)..(b : ℝ), f r) j at hi'
  simp only [Pi.add_apply] at ha hb
  linarith only [ha,hb,hi',hkm]

theorem reflectedForcing_unreflected_increment {H : ℝ} {I : Type*} [Fintype I]
    (hH : 0 ≤ H) (reflect : I → Bool) (f : ℝ → I → ℝ)
    (hf : IntervalIntegrable f volume 0 H) (s : I → ℝ)
    (w x : C(HorizonTime H, I → ℝ))
    (hx : reflectedForcing hH reflect f hf s w = x)
    (a b : HorizonTime H) (hab : a ≤ b) (j : I) (hj : reflect j = false) :
    x b j-x a j-(w b j-w a j) = (∫ r in (a : ℝ)..(b : ℝ), f r) j := by
  have he (t : HorizonTime H) : x t j =
      (s+(∫ r in (0 : ℝ)..(t : ℝ), f r)+w t) j := by
    rw [← hx]
    exact (productReflection_coordinates reflect (forcingInput hH f hf s w) t j).2 hj
  have hsub : uIcc (0 : ℝ) (a : ℝ) ⊆ uIcc 0 H := by
    rw [uIcc_of_le a.property.1,uIcc_of_le hH]
    exact Icc_subset_Icc le_rfl a.property.2
  have hsub' : uIcc (a : ℝ) (b : ℝ) ⊆ uIcc 0 H := by
    rw [uIcc_of_le (show (a : ℝ) ≤ b from hab),uIcc_of_le hH]
    exact Icc_subset_Icc a.property.1 b.property.2
  have hi := congrArg (fun v : I → ℝ ↦ v j)
    (intervalIntegral.integral_add_adjacent_intervals
      (hf.mono_set hsub) (hf.mono_set hsub'))
  have ha := he a
  have hb := he b
  change (∫ r in (0 : ℝ)..(a : ℝ), f r) j+
    (∫ r in (a : ℝ)..(b : ℝ), f r) j =
      (∫ r in (0 : ℝ)..(b : ℝ), f r) j at hi
  simp only [Pi.add_apply] at ha hb
  linarith only [ha,hb,hi]

theorem forcing_coordinate_integral_bound {H : ℝ} {I : Type*} [Fintype I]
    (f : ℝ → I → ℝ) {K : ℝ}
    (hb : ∀ t : HorizonTime H, ‖f t‖ ≤ K)
    (a b : HorizonTime H) (hab : a ≤ b) (j : I) :
    |(∫ r in (a : ℝ)..(b : ℝ), f r) j| ≤ K*((b : ℝ)-a) := by
  have hi := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := (a : ℝ)) (b := (b : ℝ)) (f := f) (C := K) (by
      intro t ht
      rw [uIoc_of_le (show (a : ℝ) ≤ b from hab)] at ht
      exact hb ⟨t,a.property.1.trans ht.1.le,ht.2.trans b.property.2⟩)
  rw [abs_of_nonneg (sub_nonneg.mpr (show (a : ℝ) ≤ b from hab))] at hi
  exact (norm_le_pi_norm _ j).trans hi

end
end MindFormal.A617Settling
