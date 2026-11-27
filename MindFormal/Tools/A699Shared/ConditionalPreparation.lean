import Mathlib.Probability.Process.Filtration
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
set_option linter.style.header false

namespace MindFormal.A699Shared
noncomputable section
open Set MeasureTheory

/-- AB1.11's repeated-opportunity branch. The printed uniform conditional
success lower bound is stated in its equivalent event-test form on the
failure history. No independence, reset, identical entering bank or pointwise
seed-to-uniform-probability upgrade is assumed. Iterating gives the full
geometric failure bound on the same evolving probability space. -/
theorem conditional_preparation_failure {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (ℱ : Filtration ℕ mΩ)
    (fail : ℕ → Set Ω) (hfail : ∀ k, MeasurableSet[ℱ k] (fail k))
    (hdecreasing : ∀ k, fail (k + 1) ⊆ fail k)
    {p : ℝ} (hp1 : p ≤ 1)
    (huniform : ∀ k, ∀ A : Set Ω, MeasurableSet[ℱ k] A → A ⊆ fail k →
      p * μ.real A ≤ μ.real (A \ fail (k + 1))) :
    ∀ k, μ.real (fail k) ≤ (1 - p) ^ k := by
  intro k
  induction k with
  | zero =>
    simp only [pow_zero]
    exact measureReal_le_one (μ := μ) (s := fail 0)
  | succ k ih =>
    have hs := huniform k (fail k) (hfail k) (Subset.rfl)
    have hm := (ℱ.le (k + 1)) _ (hfail (k + 1))
    rw [measureReal_sdiff (μ := μ) (hdecreasing k) hm] at hs
    calc
      μ.real (fail (k + 1)) ≤ (1 - p) * μ.real (fail k) := by linarith
      _ ≤ (1 - p) * (1 - p) ^ k := mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr hp1)
      _ = (1 - p) ^ (k + 1) := (pow_succ' _ _).symm

end
end MindFormal.A699Shared
