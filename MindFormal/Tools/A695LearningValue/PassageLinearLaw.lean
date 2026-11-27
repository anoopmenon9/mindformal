import MindFormal.Tools.A695LearningValue.PassageShiftLaw
import Mathlib.Analysis.Calculus.ContDiff.Deriv

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695LearningValue
noncomputable section
open Set MeasureTheory ProbabilityTheory
open DeterministicBrownianShift DeterministicBrownianShift.Joint
open scoped NNReal ENNReal

def linearPath (H : ℝ≥0) (θ : ℝ) : C(Icc (0 : ℝ≥0) H, ℝ) :=
  ⟨fun t ↦ θ*(t : ℝ≥0),by fun_prop⟩

def linearControl (J : Type*) (θ : ℝ) : J → ℝ → ℝ := fun _ t ↦ -θ*t

theorem linearControl_ac (J : Type*) (H : ℝ≥0) (θ : ℝ) :
    ∀ j, AbsolutelyContinuousOnInterval (linearControl J θ j) 0 (H : ℝ) := by
  intro j
  exact (show ContDiff ℝ 1 (linearControl J θ j) from
    contDiff_const.mul contDiff_id).contDiffOn.absolutelyContinuousOnInterval

theorem linearControl_energy (J : Type*) (H : ℝ≥0) (θ : ℝ) :
    ∀ j, MemLp (deriv (linearControl J θ j)) 2
      (volume.restrict (Ioc (0 : ℝ) (H : ℝ))) := by
  intro j
  have he : deriv (linearControl J θ j)=(fun _ : ℝ ↦ -θ) := by
    funext t
    exact (hasDerivAt_const_mul (-θ) :
      HasDerivAt (fun t : ℝ ↦ -θ*t) (-θ) t).deriv
  rw [he]
  exact memLp_const (-θ)


variable {Ω J : Type*} [MeasurableSpace Ω] [Finite J]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›} {B : J → ℝ≥0 → Ω → ℝ}

/-- Every joint compact Brownian-path event has the same null status
after an arbitrary common linear shift, using its explicitly finite energy. -/
theorem linear_shift_null_iff (hB : BrownianFiltration μ ℱ B) (H : ℝ≥0) (θ : ℝ)
    (S : Set (J → C(Icc (0 : ℝ≥0) H, ℝ))) (hS : MeasurableSet S) :
    μ {ω | (fun j ↦ sourcePaths hB H ω j+linearPath H θ) ∈ S}=0 ↔
      μ {ω | sourcePaths hB H ω ∈ S}=0 := by
  let := Fintype.ofFinite J
  let c := linearControl J θ
  let hc := linearControl_energy J H θ
  let f := derivativeLp H c hc
  have he : correctedPaths hB H f=
      fun ω j ↦ sourcePaths hB H ω j+linearPath H θ := by
    funext ω j
    ext t
    change continuousSource hB j t ω-primitive H f j t=
      continuousSource hB j t ω+θ*(t : ℝ≥0)
    rw [primitive_derivative_eq H c (linearControl_ac J H θ)
      (fun _ ↦ by simp [c,linearControl]) hc j t t.2.2]
    dsimp only [c,linearControl]
    ring
  simpa only [he,Set.preimage] using corrected_paths_null_iff hB H f S hS

end
end MindFormal.A695LearningValue
