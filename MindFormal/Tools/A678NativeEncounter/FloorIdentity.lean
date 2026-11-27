import MindFormal.Tools.A678NativeEncounter.ProductReflection

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A678NativeEncounter
noncomputable section
open Set CountableContinuationRepair
open scoped Topology

variable {H : ℝ} {I : Type*} (hH : 0 ≤ H)
  (r : I → Bool) (f : C(HorizonTime H, I → ℝ))
  (hf : ∀ i, r i = true → 0 ≤ f ⟨0, le_rfl, hH⟩ i)

def reflectedNormal : NormalPath hH
    (fun i ↦ if r i then some 0 else none) (fun _ ↦ none) (productReflection r f) where
  lower := ⟨fun t i ↦ if r i then floorRegulator (pathCoordinate f i) t else 0,
    continuous_pi fun i ↦ by
      cases he : r i
      · simp only [Bool.false_eq_true, ite_false]
        exact continuous_const
      · simp only [ite_true]
        exact floorRegulator_continuous _⟩
  upper := 0
  lower_mono := by
    intro i s t hst
    change (if r i then floorRegulator (pathCoordinate f i) s else 0) ≤
      (if r i then floorRegulator (pathCoordinate f i) t else 0)
    cases r i
    · exact le_rfl
    · exact floorRegulator_monotone _ hst
  upper_mono := fun _ _ _ _ ↦ le_rfl
  lower_zero := by
    funext i
    change (if r i then floorRegulator (pathCoordinate f i) _ else 0) = 0
    cases he : r i
    · rfl
    · exact (floorReflection_initial hH (pathCoordinate f i) (hf i he)).1
  upper_zero := rfl
  lower_range := by
    intro i b hb t
    cases he : r i
    · simp [he] at hb
    · have hb0 : b = 0 := by simpa [he] using hb.symm
      subst b
      exact (productReflection_coordinates r f t i).1 he
  upper_range := by intro i b hb; cases hb
  lower_absent := by
    intro i hi t
    cases he : r i
    · change (if r i then floorRegulator (pathCoordinate f i) t else 0) = 0
      simp only [he, Bool.false_eq_true, ite_false]
    · simp [he] at hi
  upper_absent := fun _ _ _ ↦ rfl
  lower_support := by
    intro i b hb s t hst hp
    cases he : r i
    · simp [he] at hb
    · have hb0 : b = 0 := by simpa [he] using hb.symm
      subst b
      change (if r i then floorRegulator (pathCoordinate f i) s else 0) =
        (if r i then floorRegulator (pathCoordinate f i) t else 0)
      simp only [he, ite_true]
      exact floorRegulator_flat (pathCoordinate f i) s t hst
        (fun u hu ↦ by simpa only [productReflection, ContinuousMap.pi_eval, he, ite_true,
          ContinuousMap.coe_mk] using hp u hu)
  upper_support := by intro i b hb; cases hb

theorem reflectedNormal_equation : ∀ t,
    productReflection r f t = f t + (reflectedNormal hH r f hf).correction t := by
  intro t
  funext i
  cases he : r i <;>
    simp [productReflection, he, reflectedNormal, NormalPath.correction,
      floorReflection, floorRegulatorCM, pathCoordinate]

include hf in
/-- Literal normal activity-floor data imply the canonical reflected
integral path. No special choice of regulator is added as a premise. -/
theorem normal_floor_identity [Finite I] (x : C(HorizonTime H, I → ℝ))
    (p : NormalPath hH (fun i ↦ if r i then some 0 else none) (fun _ ↦ none) x)
    (hx : ∀ t, x t = f t + p.correction t) : productReflection r f = x := by
  let := Fintype.ofFinite I
  apply ContinuousMap.ext
  intro t
  have he := p.error (reflectedNormal hH r f hf) f f hx
    (reflectedNormal_equation hH r f hf) t (δ := 0) le_rfl
    (fun _ _ ↦ by simp)
  rw [mul_zero] at he
  exact (sub_eq_zero.mp (norm_le_zero_iff.mp he)).symm

end
end MindFormal.A678NativeEncounter
