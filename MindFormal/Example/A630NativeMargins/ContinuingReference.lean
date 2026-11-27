import MindFormal.Example.A630NativeMargins.Taylor
import MindFormal.Run.LearningTubes

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A630NativeMargins.Learning
noncomputable section
open Set MeasureTheory Filter
open scoped NNReal Topology BigOperators

def referencePath {γ : ℝ} (hγ : 0 < γ) (negative : Bool) (H : ℝ≥0) :
    C(HorizonTime (H : ℝ), State) :=
  ⟨fun t ↦ (reference hγ negative).state t,
    (reference hγ negative).state.continuous.comp continuous_subtype_val⟩

theorem reference_forcing {γ ε : ℝ} (hγ : 0 < γ) (negative : Bool) (H : ℝ≥0)
    (s : ℝ) (hs : s ∈ Icc 0 (H : ℝ)) :
    learningForcing (mind γ ε).drift H.coe_nonneg (fun _ _ ↦ input negative) (fun _ ↦ 0)
      (referencePath hγ negative H) s =
      assembledDrift (reference hγ negative).data ((reference hγ negative).input s)
        ((reference hγ negative).pulse s) ((reference hγ negative).state s) := by
  unfold learningForcing
  rw [show (referencePath hγ negative H).IccExtend H.coe_nonneg s =
    (reference hγ negative).state s from
      Set.IccExtend_val H.coe_nonneg (referencePath hγ negative H) ⟨s,hs⟩,
    reference_input, reference_focus]
  rfl

theorem reference_forcing_integrable {γ ε : ℝ} (hγ : 0 < γ) (negative : Bool) (H : ℝ≥0) :
    IntervalIntegrable (learningForcing (mind γ ε).drift H.coe_nonneg
      (fun _ _ ↦ input negative) (fun _ ↦ 0) (referencePath hγ negative H)) volume 0 H := by
  apply (physicalGlobal_drift_integrable (reference hγ negative) H H.coe_nonneg).congr
  intro s hs
  rw [uIoc_of_le H.coe_nonneg] at hs
  exact (reference_forcing hγ negative H s ⟨hs.1.le,hs.2⟩).symm

/-- A verified continuing reference, obtained from the native zero-noise
response, retaining every writer. It is valid for every positive loading
of the actual family because the drift does not depend on that loading. -/
def continuingReference {γ ε : ℝ} (hγ : 0 < γ) (negative : Bool) (H : ℝ≥0)
    (branch : ∀ t ∈ Icc 0 (H : ℝ), 0 < referenceActivity hγ negative t ∧
      1 / 3 < raw negative ((reference hγ negative).state t)) :
    LearningReference (mind γ ε).drift H where
  start := start negative
  input := fun _ _ ↦ input negative
  mode := fun _ ↦ 0
  input_measurable := measurable_const
  mode_measurable := measurable_const
  input_nonnegative := fun _ _ _ ↦ by cases negative <;> norm_num [input]
  mode_binary := fun _ _ _ ↦ by simp
  path := referencePath hγ negative H
  physical := fun t ↦ ((reference hγ negative).realPath t).property
  integrable := reference_forcing_integrable hγ negative H
  equation := by
    have hf : forcingInput H.coe_nonneg _
        (reference_forcing_integrable (ε := ε) hγ negative H) (start negative).val 0 =
          referencePath hγ negative H := by
      ext t c
      have hi : (∫ s in (0 : ℝ)..(t : ℝ), learningForcing (mind γ ε).drift H.coe_nonneg
          (fun _ _ ↦ input negative) (fun _ ↦ 0) (referencePath hγ negative H) s) =
          ∫ s in (0 : ℝ)..(t : ℝ), smoothField γ negative ((reference hγ negative).state s) := by
        apply intervalIntegral.integral_congr
        intro s hs
        rw [uIcc_of_le t.property.1] at hs
        have hsH : s ∈ Icc 0 (H : ℝ) := ⟨hs.1,hs.2.trans t.property.2⟩
        rw [reference_forcing hγ negative H s hsH, reference_input, reference_focus]
        exact field_eq γ 1 negative _
          ((physicalGlobal_coordinate_fields (reference hγ negative)).2 s hs.1 |>.2 0 ())
          (branch s hsH).2
      change ((start negative).val + (∫ s in (0 : ℝ)..(t : ℝ), _) + 0) c = _
      rw [hi, add_zero]
      exact congrFun (reference_smooth_equation hγ negative branch t.property).symm c
    rw [reflectedForcing, hf]
    ext t c
    rcases c with _ | (i | (_ | _))
    · rfl
    · have hi : i = 0 := Subsingleton.elim _ _
      subst i
      have hz : floorRegulator (pathCoordinate (referencePath hγ negative H)
          (.inr (.inl 0))) t = 0 := by
        apply le_antisymm
        · apply floorRegulator_le _ t le_rfl
          intro s _
          exact neg_nonpos.mpr (branch s s.property).1.le
        · exact (floorReflection_nonnegative _ _).1
      change referenceActivity hγ negative t +
        floorRegulator (pathCoordinate (referencePath hγ negative H) (.inr (.inl 0))) t =
          referenceActivity hγ negative t
      rw [hz, add_zero]
    · rfl
    · rfl

end
end MindFormal.A630NativeMargins.Learning
