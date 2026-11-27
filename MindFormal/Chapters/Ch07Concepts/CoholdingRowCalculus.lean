import MindFormal.Chapters.Ch07Concepts.CoholdingRowSpectrum
set_option linter.style.header false

namespace MindFormal.ConceptPreparation
noncomputable section
open Set MeasureTheory
open scoped BigOperators

variable {N : ℕ}

def euclideanLift : (Fin N → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin N) :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin N ↦ ℝ)).symm.toContinuousLinearMap

theorem euclideanLift_apply (a : Fin N → ℝ) : euclideanLift a = activityVector a := rfl

def heldVector (m β U ai : ℝ) (a w : Fin N → ℝ) : EuclideanSpace ℝ (Fin N) :=
  euclideanLift (coholdLoss m β ai a w + coholdSource m β U ai a)

theorem heldVector_continuous (m β U ai : ℝ) (a : Fin N → ℝ) :
    Continuous (heldVector m β U ai a) :=
  euclideanLift.continuous.comp ((coholdLoss m β ai a).continuous.add continuous_const)

theorem heldVector_difference (m β U ai : ℝ) (a w v : Fin N → ℝ) :
    heldVector m β U ai a w - heldVector m β U ai a v =
      euclideanLift (coholdLoss m β ai a (w - v)) := by
  simp only [heldVector, ← map_sub, add_sub_add_right_eq_sub]

theorem coholdRow_continuous (m β U ai : ℝ) (a w₀ : Fin N → ℝ) :
    Continuous (coholdRow m β U ai a w₀) := by
  apply continuous_pi
  intro j
  unfold coholdRow
  fun_prop

theorem coholdVector_hasDerivAt (m β U ai : ℝ) (a w₀ : Fin N → ℝ)
    (hA : 0 < ∑ j, a j ^ 2) (hd : (1 - β) * ∑ j, a j ^ 2 + β * ai ≠ 0) (t : ℝ) :
    HasDerivAt (fun t ↦ euclideanLift (coholdRow m β U ai a w₀ t))
      (heldVector m β U ai a (coholdRow m β U ai a w₀ t)) t :=
  euclideanLift.hasFDerivAt.comp_hasDerivAt t
    (coholdRow_hasDerivAt m β U ai a w₀ t hA hd)

/-- Integrate the actual complete closed held-row comparison from its
declared entry. No reset or independently assigned relation is introduced. -/
theorem coholdVector_integral (m β U ai : ℝ) (a w₀ : Fin N → ℝ)
    (hA : 0 < ∑ j, a j ^ 2) (hd : (1 - β) * ∑ j, a j ^ 2 + β * ai ≠ 0) (t : ℝ) :
    euclideanLift (coholdRow m β U ai a w₀ t) = euclideanLift w₀ +
      ∫ s in (0 : ℝ)..t, heldVector m β U ai a (coholdRow m β U ai a w₀ s) := by
  have hI : IntervalIntegrable
      (fun s ↦ heldVector m β U ai a (coholdRow m β U ai a w₀ s)) volume 0 t :=
    ((heldVector_continuous m β U ai a).comp
      (coholdRow_continuous m β U ai a w₀)).intervalIntegrable 0 t
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ ↦ coholdVector_hasDerivAt m β U ai a w₀ hA hd s) hI
  rw [coholdRow_zero] at he
  rw [he]
  abel

end
end MindFormal.ConceptPreparation
