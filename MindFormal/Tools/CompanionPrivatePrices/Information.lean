import MindFormal.Tools.A617Market.Information
import MindFormal.Tools.CompanionObservation.Testing

set_option linter.style.header false

namespace MindFormal.CompanionPrivatePrices
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

/-- Distribution identification, as distinct from decoding a single draw. -/
def Identifies {Θ Z V : Type*} (channel : Θ → Z) (target : Θ → V) : Prop :=
  ∃ recover : Z → V, ∀ θ, recover (channel θ) = target θ

theorem identifies_iff {Θ Z V : Type*} [Nonempty V]
    (channel : Θ → Z) (target : Θ → V) :
    Identifies channel target ↔ ∀ θ θ', channel θ = channel θ' → target θ = target θ' := by
  classical
  constructor
  · rintro ⟨recover, hr⟩ θ θ' h
    exact (hr θ).symm.trans ((congrArg recover h).trans (hr θ'))
  · intro h
    refine ⟨fun z ↦ if hz : ∃ θ, channel θ = z then target hz.choose else Classical.choice
      inferInstance, ?_⟩
    intro θ
    simp only [dite_eq_left (show ∃ θ', channel θ' = channel θ from ⟨θ, rfl⟩)]
    exact h _ θ (Exists.choose_spec (show ∃ θ', channel θ' = channel θ from ⟨θ, rfl⟩))

theorem equal_channel_obstruction {Θ Z V : Type*} (channel : Θ → Z) (target : Θ → V)
    {θ θ' : Θ} (equal : channel θ = channel θ') (different : target θ ≠ target θ') :
    ¬ Identifies channel target := by
  rintro ⟨recover, hr⟩
  exact different ((hr θ).symm.trans ((congrArg recover equal).trans (hr θ')))

theorem equal_law_no_exact {Z V : Type*} [MeasurableSpace Z]
    (P Q : Measure Z) [IsProbabilityMeasure P] (equal : P = Q) (a b : V)
    (different : a ≠ b) :
    ¬ ∃ estimate : Z → V, (∀ᵐ z ∂P, estimate z = a) ∧ (∀ᵐ z ∂Q, estimate z = b) := by
  subst Q
  rintro ⟨estimate, ha, hb⟩
  obtain ⟨z, hza, hzb⟩ := (ha.and hb).exists
  exact different (hza.symm.trans hzb)

/-- Equal complete price channels: the sharp equal-prior mean squared loss.
The integrability conditions only make the displayed real expectations defined. -/
theorem equal_law_risk {Z : Type*} [MeasurableSpace Z]
    (P Q : Measure Z) [IsProbabilityMeasure P] (equal : P = Q)
    (estimate : Z → ℝ) (a b : ℝ)
    (ha : Integrable (fun z ↦ (estimate z - a) ^ 2) P)
    (hb : Integrable (fun z ↦ (estimate z - b) ^ 2) Q) :
    (a - b)^2 / 4 ≤
      ((∫ z, (estimate z - a)^2 ∂P) + (∫ z, (estimate z - b)^2 ∂Q)) / 2 := by
  subst Q
  have h := integral_mono (integrable_const (μ := P) ((a-b)^2/2)) (ha.add hb)
    (fun z ↦ by dsimp only [Pi.add_apply]; nlinarith [sq_nonneg (estimate z - (a+b)/2)])
  dsimp only [Pi.add_apply] at h
  rw [integral_const, probReal_univ, one_smul, integral_add ha hb] at h
  linarith

/-- IM4.2 for a nearly equal complete record channel. The estimator is
thresholded at the midpoint. No independence of record coordinates or
stationarity of the sequence is used. -/
theorem near_law_risk {Z : Type*} [MeasurableSpace Z]
    (P Q : Measure Z) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (eps : ℝ) (close : CompanionObservation.recordTV P Q ≤ eps)
    (estimate : Z → ℝ) (measurable : Measurable estimate) (a b : ℝ) (ordered : a ≤ b)
    (ha : Integrable (fun z ↦ (estimate z - a) ^ 2) P)
    (hb : Integrable (fun z ↦ (estimate z - b) ^ 2) Q) :
    (a - b)^2 / 8 * (1 - eps) ≤
      ((∫ z, (estimate z - a)^2 ∂P) + (∫ z, (estimate z - b)^2 ∂Q)) / 2 := by
  let test : Z → ℝ := fun z ↦ if (a + b) / 2 ≤ estimate z then 1 else 0
  have hm : Measurable test := Measurable.ite
    (measurableSet_le measurable_const measurable) measurable_const measurable_const
  have hr (z : Z) : test z ∈ Icc (0 : ℝ) 1 := by
    dsimp [test]
    split <;> simp
  have hit := CompanionObservation.test_integrable P hm hr
  have hqt := CompanionObservation.test_integrable Q hm hr
  have hP := integral_mono (hit.const_mul ((a-b)^2/4)) ha (fun z ↦ by
    dsimp only [test]
    split_ifs with h
    · have h0 : 0 ≤ estimate z - (a+b)/2 := by linarith
      nlinarith [sq_nonneg (estimate z - (a+b)/2)]
    · simpa using sq_nonneg (estimate z - a))
  have hQ := integral_mono (((integrable_const 1).sub hqt).const_mul ((a-b)^2/4)) hb
    (fun z ↦ by
      dsimp only [Pi.sub_apply, test]
      split_ifs with h
      · simpa using sq_nonneg (estimate z - b)
      · have h0 : 0 ≤ (a+b)/2 - estimate z := by linarith
        nlinarith [sq_nonneg (estimate z - (a+b)/2)])
  rw [integral_const_mul] at hP hQ
  change (a-b)^2/4 * (∫ z, 1 - test z ∂Q) ≤ _ at hQ
  have htest := CompanionObservation.testing_error_bound P Q close test hm hr
  dsimp only [CompanionObservation.equalPriorError] at htest
  have hmul := mul_le_mul_of_nonneg_left htest (by positivity : 0 ≤ (a-b)^2/4)
  nlinarith

end
end MindFormal.CompanionPrivatePrices
