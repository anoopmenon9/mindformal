import MindFormal.Example.AstraCarried.ActivityReference

set_option linter.style.header false

namespace MindFormal.AstraCarried
noncomputable section
open Set MeasureTheory
open scoped NNReal
variable {N : ℕ}

/-- Extend an internally derived forward activity solution constantly to
negative times. This only supplies the total function required by the
integral interface; every physical comparison uses nonnegative time. -/
def forwardActivity (x : ℝ → Fin N → ℝ) (t : ℝ) := x (max t 0)

theorem forwardActivity_continuous {x : ℝ → Fin N → ℝ}
    (hx : ContinuousOn x (Ici 0)) : Continuous (forwardActivity x) :=
  hx.comp_continuous (continuous_id.max continuous_const) (by
    intro t
    exact le_max_right t 0)

theorem forwardActivity_eq {x : ℝ → Fin N → ℝ} {t : ℝ} (ht : 0 ≤ t) :
    forwardActivity x t = x t := by simp [forwardActivity, max_eq_left ht]

/-- A differential comparison derived by a consumer satisfies the exact
activity integral, including its starting endpoint. No desired envelope
or arrival event occurs in this interface. -/
theorem activity_integral_of_ode (P : Parameters) (W : RelationBank N)
    (U : Fin N → ℝ) {x : ℝ → Fin N → ℝ} (hx : ContinuousOn x (Ici 0))
    (hd : ∀ t, 0 < t → ∀ i, HasDerivAt (fun s ↦ x s i)
      ((P.ν : ℝ) * (heldTarget W U (x t) i - x t i)) t) :
    ∀ t, 0 ≤ t → ∀ i, forwardActivity x t i = forwardActivity x 0 i +
      ∫ s in (0 : ℝ)..t, (P.ν : ℝ) *
        (heldTarget W U (forwardActivity x s) i - forwardActivity x s i) := by
  intro t ht i
  let f := fun s ↦ (P.ν : ℝ) *
    (heldTarget W U (forwardActivity x s) i - forwardActivity x s i)
  have hc : Continuous f := continuous_const.mul
    (((heldTarget_continuous W U i).comp (forwardActivity_continuous hx)).sub
      ((continuous_apply i).comp (forwardActivity_continuous hx)))
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht
    (((continuous_apply i).comp_continuousOn hx).mono (Icc_subset_Ici_self))
    (f' := f) (fun s hs ↦ by
      dsimp only [f]
      rw [forwardActivity_eq hs.1.le]
      exact hd s hs.1 i) (hc.intervalIntegrable 0 t)
  rw [forwardActivity_eq ht, forwardActivity_eq le_rfl]
  dsimp only [Function.comp_def] at hi
  linarith

theorem reference_of_activity_ode (P : Parameters) (W : RelationBank N)
    (U : Fin N → ℝ) (hU : ∀ i, 0 ≤ U i) (r : Fin N → ℝ) (hr : ∀ i, 0 ≤ r i)
    {x : ℝ → Fin N → ℝ} (hx : ContinuousOn x (Ici 0))
    (hxn : ∀ t, 0 ≤ t → ∀ i, 0 ≤ x t i)
    (hd : ∀ t, 0 < t → ∀ i, HasDerivAt (fun s ↦ x s i)
      ((P.ν : ℝ) * (heldTarget W U (x t) i - x t i)) t) (H : ℝ≥0) :
    let y := forwardActivity x
    let z : PhysicalState N 1 Unit Unit :=
      ⟨activityLift P W r y 0, activityLift_physical P W r hr
        (forwardActivity_continuous hx)
        (fun t ht i ↦ by rw [forwardActivity_eq ht]; exact hxn t ht i) le_rfl⟩
    ∀ t, referencePath (Calendar.constant U hU) P z H t =
      activityLift P W r y t := by
  exact referencePath_eq_activityLift P W r hr (forwardActivity_continuous hx)
    (fun t ht i ↦ by rw [forwardActivity_eq ht]; exact hxn t ht i) U hU
    (activity_integral_of_ode P W U hx hd) H

end
end MindFormal.AstraCarried
