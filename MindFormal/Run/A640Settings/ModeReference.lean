import MindFormal.Run.ResponsivePerturbation.Reference
import MindFormal.Run.ReferenceEnclosure

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A640Settings
noncomputable section
open Set MeasureTheory
open scoped NNReal

/-- Agreement of integrable complete forcings after the initial instant
is enough for the same reflected path. A strict-past action may change
input immediately after zero without changing the integrated equation. -/
theorem reflected_forcing_congr_Ioc {H : ℝ} {I : Type*} [Fintype I]
    (hH : 0≤H) (floor : I → Bool) (f g : ℝ → I → ℝ)
    (hf : IntervalIntegrable f volume 0 H) (hg : IntervalIntegrable g volume 0 H)
    (start : I → ℝ) (w : C(HorizonTime H,I → ℝ)) (he : EqOn f g (Ioc 0 H)) :
    reflectedForcing hH floor f hf start w=reflectedForcing hH floor g hg start w := by
  apply congrArg (productReflection floor)
  apply ContinuousMap.ext
  intro t
  change start+(∫ s in (0:ℝ)..(t:ℝ),f s)+w t=
    start+(∫ s in (0:ℝ)..(t:ℝ),g s)+w t
  have hi : (∫ s in (0:ℝ)..(t:ℝ),f s)=(∫ s in (0:ℝ)..(t:ℝ),g s) := by
    apply intervalIntegral.integral_congr_ae'
    · filter_upwards [] with s hs
      exact he ⟨hs.1,hs.2.trans t.property.2⟩
    · filter_upwards [] with s hs
      exfalso
      linarith [hs.1,hs.2,t.property.1]
  rw [hi]

variable {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]

/-- Changing the value of received input at the initial instant removes
the strict-past jump from the comparison equation. The complete native
path, start, writers and floor remain those already constructed. -/
def constantModeReference {d : MindDriftData (Fin N) n T Λ} {H : ℝ≥0}
    (R : LearningReference d H) (u q : Fin N → ℝ) (hu : 0≤u)
    (hq : ∀ i,q i∈({0,1}:Set ℝ))
    (hinput : EqOn R.input (fun _ ↦ u) (Ioc 0 (H:ℝ)))
    (hmode : EqOn R.mode (fun _ ↦ q) (Ioc 0 (H:ℝ))) : LearningReference d H := by
  let F := learningForcing d H.coe_nonneg (fun _ ↦ u) (fun _ ↦ q) R.path
  have he : EqOn (learningForcing d H.coe_nonneg R.input R.mode R.path) F (Ioc 0 (H:ℝ)) := by
    intro s hs
    dsimp only [learningForcing,F]
    rw [hinput hs,hmode hs]
  have hi : IntervalIntegrable F volume 0 H := R.integrable.congr_uIoo (by
    intro s hs
    rw [uIoo_of_le H.coe_nonneg] at hs
    exact he ⟨hs.1,hs.2.le⟩)
  exact {R with
    input := fun _ ↦ u
    mode := fun _ ↦ q
    input_measurable := measurable_const
    mode_measurable := measurable_const
    input_nonnegative := fun _ _ ↦ hu
    mode_binary := fun _ _ ↦ hq
    integrable := hi
    equation := (reflected_forcing_congr_Ioc H.coe_nonneg mindFloor _ _
      R.integrable hi R.start.val 0 he).symm.trans R.equation}

end
end MindFormal.A640Settings
