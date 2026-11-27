import MindFormal.Equations.AssembledDrift
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

set_option linter.style.header false

/-! W2.1 consumes the actual III integral equations. The continuous aggregate
innovation is used directly, so the original Brownian source set is unrestricted.
In particular this calculation neither truncates a countable square-summable
row nor constructs a new universal stochastic continuation. -/
namespace MindFormal.ReceiptTiming
noncomputable section
open MeasureTheory
open scoped BigOperators

variable {I : Type*} [Fintype I]

def fixedRead (a : I → ℝ) (v : ℝ → I → ℝ) (t : ℝ) : ℝ :=
  ∑ i, a i * v t i

def readDrift (a : I → ℝ) (b : ℝ → I → ℝ) (t : ℝ) : ℝ :=
  ∑ i, a i * b t i

/-- Fixed-read accounting for given actual coordinate integral equations.
`m` is the entire original aggregate innovation, with its initial increment
retained. Each coordinate equation is the original III equation, not an
assumed read-level comparison or a matched-noise hypothesis. -/
theorem fixedRead_accounting (a : I → ℝ) (v b m : ℝ → I → ℝ) (s t : ℝ)
    (hb : ∀ i, IntervalIntegrable (fun u ↦ b u i) volume s t)
    (hIII : ∀ i, v t i - v s i =
      (∫ u in s..t, b u i) + (m t i - m s i)) :
    fixedRead a v t - fixedRead a v s =
      (∫ u in s..t, readDrift a b u) +
        (fixedRead a m t - fixedRead a m s) := by
  unfold fixedRead readDrift
  rw [intervalIntegral.integral_finsetSum (fun i _ ↦ (hb i).const_mul (a i))]
  simp only [intervalIntegral.integral_const_mul, ← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  linear_combination a i * hIII i

/-- W2.1, with separate entering banks, complete drifts and original innovations.
No state, delivery, exposure, gain, writer, rate, act or innovation is matched.
The same proof applies to any finite population/read and every original
source-admitted aggregate driver, including countable square-summable rows. -/
theorem two_history_identity (a : I → ℝ)
    (v₁ b₁ m₁ v₂ b₂ m₂ : ℝ → I → ℝ) (s t : ℝ)
    (hb₁ : ∀ i, IntervalIntegrable (fun u ↦ b₁ u i) volume s t)
    (hb₂ : ∀ i, IntervalIntegrable (fun u ↦ b₂ u i) volume s t)
    (hIII₁ : ∀ i, v₁ t i - v₁ s i =
      (∫ u in s..t, b₁ u i) + (m₁ t i - m₁ s i))
    (hIII₂ : ∀ i, v₂ t i - v₂ s i =
      (∫ u in s..t, b₂ u i) + (m₂ t i - m₂ s i)) :
    fixedRead a v₂ t - fixedRead a v₁ t =
      fixedRead a v₂ s - fixedRead a v₁ s +
      (∫ u in s..t, readDrift a b₂ u - readDrift a b₁ u) +
      (fixedRead a m₂ t - fixedRead a m₂ s) -
      (fixedRead a m₁ t - fixedRead a m₁ s) := by
  have h₁ := fixedRead_accounting a v₁ b₁ m₁ s t hb₁ hIII₁
  have h₂ := fixedRead_accounting a v₂ b₂ m₂ s t hb₂ hIII₂
  have hi (b : ℝ → I → ℝ)
      (hb : ∀ i, IntervalIntegrable (fun u ↦ b u i) volume s t) :
      IntervalIntegrable (readDrift a b) volume s t := by
    exact (IntervalIntegrable.sum Finset.univ (fun i _ ↦ (hb i).const_mul (a i))).congr
      (fun _ _ ↦ by simp [readDrift, Finset.sum_apply])
  rw [intervalIntegral.integral_sub (hi b₂ hb₂) (hi b₁ hb₁)]
  linarith

end
end MindFormal.ReceiptTiming
