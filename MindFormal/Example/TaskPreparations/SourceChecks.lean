import MindFormal.Example.TaskPreparations.CheckingLaw
import MindFormal.Example.TaskPreparations.FullNoise
import MindFormal.Example.TaskPreparations.Streams
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

/-! Compatibility checks on the declared laws, output priority, response
codes and the finite-battery bill. These checks do not assume any native outcome. -/
namespace MindFormal.TaskPreparations
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal

theorem uncertain_moments :
    (∫ x, x ∂uncertainLaw) = 1 / 10 ∧
    (∫ x, (x - 1 / 10) ^ 2 ∂uncertainLaw) = 3 / 4900 := by
  have hi (f : ℝ → ℝ) (x : ℝ) : Integrable f (Measure.dirac x) :=
    integrable_dirac (by simp)
  constructor <;> unfold uncertainLaw <;>
    rw [integral_add_measure
      ((hi _ _).smul_measure
        (ne_of_lt (ENNReal.div_lt_top (by norm_num) (by norm_num))))
      ((hi _ _).smul_measure
        (ne_of_lt (ENNReal.div_lt_top (by norm_num) (by norm_num)))),
      integral_smul_measure, integral_smul_measure] <;>
    norm_num

theorem uncertain_received_mean {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {χ : Ω → ℝ} (hlaw : HasLaw χ uncertainLaw P) : (∫ ω, χ ω ∂P) = 1 / 10 :=
  hlaw.integral_eq.trans uncertain_moments.1

theorem hundred_full_bills {N : ℕ} (hN : N ≤ 10) :
    100 * fullFailure N < 1 / 1000000 :=
  (mul_le_mul_of_nonneg_left (fullFailure_le N) (by norm_num)).trans_lt
    (hundred_histories_small hN)

theorem source_output_priority_and_codes :
    ((3 : Fin 8) < 4 ∧ checkingCode 3 = 3 / 2 ∧ checkingCode 4 = 2) ∧
    ((0 : Fin 5) < 1 ∧ learnerCode 0 = 3 / 2 ∧ learnerCode 1 = 2) ∧
    ((4 : Fin 10) < 5 ∧ (5 : Fin 10) < 6 ∧
      designCode 4 = 4 / 3 ∧ designCode 5 = 5 / 3 ∧ designCode 6 = 2) ∧
    ((1 : Fin 6) < 2 ∧ detectionCode 1 = 3 / 2 ∧ detectionCode 2 = 2) := by
  norm_num [checkingCode, learnerCode, designCode, detectionCode]

end
end MindFormal.TaskPreparations
