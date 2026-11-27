import MindFormal.Tools.A617Judgment.EpisodeCoefficientOccupation
import Mathlib.MeasureTheory.SpecificCodomains.Pi
set_option linter.style.header false

/-! Integrability of the concrete row coefficients follows from the
measurable presentation stream and the continuous activity/trace paths. -/
namespace MindFormal.A617Judgment
noncomputable section
open Set MeasureTheory Matrix
open scoped BigOperators
variable {I : Type*} [Fintype I]

theorem intervalIntegrable_of_eval {a b : ℝ} {f : ℝ → I → ℝ}
    (hf : ∀ i, IntervalIntegrable (fun s ↦ f s i) volume a b) :
    IntervalIntegrable f volume a b :=
  ⟨Integrable.of_eval fun i ↦ (hf i).1,Integrable.of_eval fun i ↦ (hf i).2⟩

theorem intervalIntegral_eval {a b : ℝ} {f : ℝ → I → ℝ}
    (hf : IntervalIntegrable f volume a b) (i : I) :
    (∫ s in a..b, f s) i = ∫ s in a..b, f s i :=
  ((ContinuousLinearMap.proj (R := ℝ) i).intervalIntegral_comp_comm hf).symm

theorem matrix_product_integrable {a b : ℝ}
    (M : ℝ → Matrix I I ℝ) (v : ℝ → I → ℝ)
    (hM : ∀ j k, ContinuousOn (fun t ↦ M t j k) (uIcc a b))
    (hv : ∀ k, ContinuousOn (fun t ↦ v t k) (uIcc a b)) :
    IntervalIntegrable (fun t ↦ M t *ᵥ v t) volume a b := by
  apply intervalIntegrable_of_eval
  intro j
  exact (continuousOn_finsetSum _ fun k _ ↦ (hM j k).mul (hv k)).intervalIntegrable

namespace Episodes
variable [DecidableEq I]

omit [Fintype I] in
theorem instantMatrix_continuousOn {a b β : ℝ} (x r : ℝ → I → ℝ)
    (hx : ∀ k, ContinuousOn (fun t ↦ x t k) (uIcc a b))
    (hr : ∀ k, ContinuousOn (fun t ↦ r t k) (uIcc a b)) (i j k : I) :
    ContinuousOn (fun t ↦ instantMatrix β (x t) (r t) i j k) (uIcc a b) := by
  unfold instantMatrix
  apply ContinuousOn.add ((hr j).const_mul (1-β) |>.mul (hx k))
  by_cases hjk : j=k
  · simp only [ite_eq_left hjk]
    exact (hx i).const_mul β
  · simp only [ite_eq_right hjk]
    exact continuousOn_const

omit [DecidableEq I] in
theorem instantForce_integrable {a b β : ℝ} (u x r : ℝ → I → ℝ)
    (hu : ∀ k, IntervalIntegrable (fun t ↦ u t k) volume a b)
    (hx : ∀ k, ContinuousOn (fun t ↦ x t k) (uIcc a b))
    (hr : ∀ k, ContinuousOn (fun t ↦ r t k) (uIcc a b)) (i : I) :
    IntervalIntegrable (fun t ↦ instantForce β (u t) (x t) (r t) i) volume a b := by
  apply intervalIntegrable_of_eval
  intro j
  exact (((hu i).const_mul (1-β)).add ((hx i).intervalIntegrable.const_mul β)).continuousOn_mul
    (hr j)


omit [DecidableEq I] in
theorem baselineForce_integrable {ν rate A U β T : ℝ} (hT : 0 ≤ T)
    (world : ℝ → I) (hm : ∀ i, MeasurableSet {t | world t=i}) (i : I) :
    IntervalIntegrable (baselineForce ν rate A U β world i) volume 0 T :=
  instantForce_integrable (fun t k ↦ portSignal U world k t)
    (fun t k ↦ baselineX ν A world k t) (fun t k ↦ baselineR ν rate A world k t)
    (fun k ↦ portSignal_integrable U world hm k 0 T)
    (fun k ↦ (baselineX_integral hT world hm k).1.continuousOn)
    (fun k ↦ (baselineR_integral hT world hm k).1.continuousOn) i

omit [Fintype I] in
theorem baselineMatrix_continuousOn {ν rate A β T : ℝ} (hT : 0 ≤ T)
    (world : ℝ → I) (hm : ∀ i, MeasurableSet {t | world t=i}) (i j k : I) :
    ContinuousOn (fun t ↦ baselineMatrix ν rate A β world i t j k) (uIcc 0 T) :=
  instantMatrix_continuousOn
    (fun t k ↦ baselineX ν A world k t) (fun t k ↦ baselineR ν rate A world k t)
    (fun k ↦ (baselineX_integral hT world hm k).1.continuousOn)
    (fun k ↦ (baselineR_integral hT world hm k).1.continuousOn) i j k

end Episodes
end
end MindFormal.A617Judgment
