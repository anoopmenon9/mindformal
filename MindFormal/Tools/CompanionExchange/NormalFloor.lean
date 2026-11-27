import MindFormal.Tools.CountableContinuationRepair.Normal

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.CompanionExchange
noncomputable section
open Set CountableContinuationRepair

def productFloorNormal {H : ℝ} {I : Type*} (hH : 0 ≤ H)
    (r : I → Bool) (f : C(HorizonTime H, I → ℝ))
    (hf : ∀ i, r i = true → 0 ≤ f ⟨0, le_rfl, hH⟩ i) :
    NormalPath hH (fun i ↦ if r i then some 0 else none) (fun _ ↦ none)
      (productReflection r f) where
  lower := ContinuousMap.pi fun i ↦ if r i then floorRegulatorCM (pathCoordinate f i) else 0
  upper := 0
  lower_mono := by
    intro i
    cases hr : r i
    · simpa [hr] using (monotone_const : Monotone (fun _ : HorizonTime H ↦ (0 : ℝ)))
    · simpa [hr, floorRegulatorCM] using floorRegulator_monotone (pathCoordinate f i)
  upper_mono := fun _ ↦ monotone_const
  lower_zero := by
    funext i
    cases hr : r i
    · simp [hr]
    · simpa [hr, floorRegulatorCM] using
        (floorReflection_initial hH (pathCoordinate f i) (hf i hr)).1
  upper_zero := rfl
  lower_range := by
    intro i b hb t
    cases hr : r i
    · simp [hr] at hb
    · have hb0 : b = 0 := by simpa [hr] using hb.symm
      subst b
      exact (productReflection_coordinates r f t i).1 hr
  upper_range := by intro i b hb; cases hb
  lower_absent := by
    intro i hi t
    cases hr : r i
    · simp [hr]
    · simp [hr] at hi
  upper_absent := fun _ _ _ ↦ rfl
  lower_support := by
    intro i b hb s t hst hp
    cases hr : r i
    · simp [hr] at hb
    · have hb0 : b = 0 := by simpa [hr] using hb.symm
      subst b
      have hh := floorRegulator_flat (pathCoordinate f i) s t hst (by
        intro u hu
        simpa [productReflection, hr] using hp u hu)
      simpa [hr, floorRegulatorCM] using hh
  upper_support := by intro i b hb; cases hb

theorem productFloorNormal_equation {H : ℝ} {I : Type*} (hH : 0 ≤ H)
    (r : I → Bool) (f : C(HorizonTime H, I → ℝ))
    (hf : ∀ i, r i = true → 0 ≤ f ⟨0, le_rfl, hH⟩ i) (t : HorizonTime H) :
    productReflection r f t = f t + (productFloorNormal hH r f hf).correction t := by
  funext i
  cases hr : r i <;> simp [productReflection,productFloorNormal,
    NormalPath.correction,floorReflection,hr,pathCoordinate,floorRegulatorCM]

/-- An ordinary native floor representation is the explicit product
Skorokhod fixed point. Its normality is used, rather than a supplied
identification with the deterministic solver. -/
theorem normal_eq_productReflection {H : ℝ} {I : Type*} [Finite I]
    {hH : 0 ≤ H} {r : I → Bool} {x : C(HorizonTime H, I → ℝ)}
    (p : NormalPath hH (fun i ↦ if r i then some 0 else none) (fun _ ↦ none) x)
    (f : C(HorizonTime H, I → ℝ))
    (he : ∀ t, x t = f t + p.correction t) :
    x = productReflection r f := by
  let := Fintype.ofFinite I
  have hf (i) (hi : r i = true) : 0 ≤ f ⟨0, le_rfl, hH⟩ i := by
    have hp := p.lower_range i 0 (by simp [hi]) ⟨0, le_rfl, hH⟩
    rw [he] at hp
    simpa [NormalPath.correction,p.lower_zero,p.upper_zero] using hp
  ext t i
  have hh := p.error (productFloorNormal hH r f hf) f f he
    (productFloorNormal_equation hH r f hf) t le_rfl (fun _ _ ↦ by simp)
  have hz : x t = productReflection r f t := sub_eq_zero.mp
    (norm_eq_zero.mp (le_antisymm (by simpa using hh) (norm_nonneg _)))
  exact congrFun hz i

end
end MindFormal.CompanionExchange
