import MindFormal.Run.LearningReference

set_option linter.style.header false

/-! Endpoint input packaging for the particular six-content omission
references. The common instruction may begin at the examination's closed
endpoint. Its value there changes no integrated equation or state. -/
namespace MindFormal.OmissionTests.L84
noncomputable section
open Set MeasureTheory
open scoped NNReal

def omissionEndpointReference {d : MindDriftData (Fin 6) 1 Unit Unit} {H : ℝ≥0}
    (R : LearningReference d H) (uH : Fin 6 → ℝ) (huH : 0 ≤ uH) :
    LearningReference d H := by
  classical
  let u : ℝ → Fin 6 → ℝ := ({(H : ℝ)} : Set ℝ).piecewise (fun _ ↦ uH) R.input
  have hF : learningForcing d H.coe_nonneg u R.mode R.path =ᵐ[volume]
      learningForcing d H.coe_nonneg R.input R.mode R.path := by
    have hne : ∀ᵐ t : ℝ ∂volume, t ≠ (H : ℝ) := by rw [ae_iff]; simp
    filter_upwards [hne] with t ht
    simp only [learningForcing,u,Set.piecewise,Set.mem_singleton_iff,ht,ite_false]
  have hi : IntervalIntegrable (learningForcing d H.coe_nonneg u R.mode R.path)
      volume 0 H := R.integrable.congr_ae (ae_restrict_of_ae hF.symm)
  have he : reflectedForcing H.coe_nonneg mindFloor _ hi R.start.val 0 =
      reflectedForcing H.coe_nonneg mindFloor _ R.integrable R.start.val 0 := by
    apply congrArg (productReflection mindFloor)
    ext t j
    change (R.start.val + (∫ s in (0 : ℝ)..t,
      learningForcing d H.coe_nonneg u R.mode R.path s) + 0) j =
      (R.start.val + (∫ s in (0 : ℝ)..t,
        learningForcing d H.coe_nonneg R.input R.mode R.path s) + 0) j
    have hI := intervalIntegral.integral_congr_ae (a := (0 : ℝ)) (b := (t : ℝ))
      (hF.mono (fun s hs _ ↦ hs))
    rw [hI]
  exact {
    R with
    input := u
    input_measurable := measurable_const.piecewise (measurableSet_singleton _) R.input_measurable
    input_nonnegative := by
      intro t ht
      by_cases he : t = H
      · simpa [u,he] using huH
      · simpa [u,he] using R.input_nonnegative t ht
    integrable := hi
    equation := he.trans R.equation }

theorem omission_endpoint_path {d : MindDriftData (Fin 6) 1 Unit Unit} {H : ℝ≥0}
    (R : LearningReference d H) (uH : Fin 6 → ℝ) (huH : 0 ≤ uH) :
    (omissionEndpointReference R uH huH).path = R.path := rfl

theorem omission_endpoint_start {d : MindDriftData (Fin 6) 1 Unit Unit} {H : ℝ≥0}
    (R : LearningReference d H) (uH : Fin 6 → ℝ) (huH : 0 ≤ uH) :
    (omissionEndpointReference R uH huH).start = R.start := rfl

theorem omission_endpoint_input_before {d : MindDriftData (Fin 6) 1 Unit Unit} {H : ℝ≥0}
    (R : LearningReference d H) (uH : Fin 6 → ℝ) (huH : 0 ≤ uH)
    {t : ℝ} (ht : t ≠ H) :
    (omissionEndpointReference R uH huH).input t = R.input t := by
  simp [omissionEndpointReference,ht]

theorem omission_endpoint_input_at {d : MindDriftData (Fin 6) 1 Unit Unit} {H : ℝ≥0}
    (R : LearningReference d H) (uH : Fin 6 → ℝ) (huH : 0 ≤ uH) :
    (omissionEndpointReference R uH huH).input H = uH := by
  simp [omissionEndpointReference]

end
end MindFormal.OmissionTests.L84
