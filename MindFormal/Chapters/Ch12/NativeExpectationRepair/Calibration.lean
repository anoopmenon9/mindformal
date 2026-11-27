import MindFormal.Run.NativeExpectationRepair.History
import MindFormal.Chapters.Ch12.CalibrationScale.Activity
set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false

namespace MindFormal.NativeExpectationRepair
noncomputable section
open MeasureTheory ProbabilityTheory Set CalibrationScale
open scoped NNReal BigOperators
open ItoFiltration GroupsWorld

variable {Ω A J D : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Fintype D]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)

def read (a : A) (χ : ℝ) (ω : Ω) (t : ℝ≥0) (i : Fin (N a)) : ℝ :=
  mindActivity (state E a ω t) i / χ

structure ActivityConclusions (a : A) (χ : ℝ)
    (label : D → Fin (N a)) (F : InterpretedEvents μ D) : Prop where
  pathwise : ∀ ω t d, read E a χ ω t (label d) = F.target d ↔
    mindActivity (state E a ω t) (label d) = χ * F.target d
  instantaneous_error : ∀ ω t d,
    read E a χ ω t (label d) - F.target d =
      (mindActivity (state E a ω t) (label d) - target E a ω t (label d)) / χ +
      max (support E a ω t (label d) /
        pool (member E a).activity.σ (support E a ω t) - (member E a).activity.g) 0 / χ -
      F.target d
  simultaneous : ∀ ω t,
    (∀ d, read E a χ ω t (label d) = F.target d) ↔
      ∀ d, mindActivity (state E a ω t) (label d) = χ * F.target d
  unit_mass : ∀ᵐ ω ∂μ, ∀ t,
    FiniteDecision.Probability (fun d ↦ read E a χ ω t (label d)) ↔
      (∑ d, mindActivity (state E a ω t) (label d)) = χ

theorem activity_conclusions (a : A) {χ : ℝ} (hχ : 0 < χ)
    (label : D → Fin (N a)) (F : InterpretedEvents μ D) :
    ActivityConclusions E a χ label F := by
  have hp (ω t d) : read E a χ ω t (label d) = F.target d ↔
      mindActivity (state E a ω t) (label d) = χ * F.target d := by
    rw [read, div_eq_iff hχ.ne', mul_comm]
  refine ⟨hp, ?_, fun ω t ↦ forall_congr' (fun d ↦ hp ω t d), ?_⟩
  · intro ω t d
    change mindActivity (state E a ω t) (label d) / χ - F.target d =
      (mindActivity (state E a ω t) (label d) - target E a ω t (label d)) / χ +
        target E a ω t (label d) / χ - F.target d
    ring
  · filter_upwards [E.observed.physical] with ω hω t
    have hx d : 0 ≤ read E a χ ω t (label d) :=
      div_nonneg ((hω a t).1 (label d)) hχ.le
    change ((∀ d, 0 ≤ read E a χ ω t (label d)) ∧
      (∑ d, read E a χ ω t (label d)) = 1) ↔ _
    rw [and_iff_right hx]
    simp only [read, ← Finset.sum_div, div_eq_one_iff_eq hχ.ne']

end
end MindFormal.NativeExpectationRepair
