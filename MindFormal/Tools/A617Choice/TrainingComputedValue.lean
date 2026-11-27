import MindFormal.Tools.A617Choice.TrainingAveragedValue

set_option linter.style.header false

namespace MindFormal.A617Choice.Training
noncomputable section
open Set MeasureTheory Matrix A617Judgment A617Judgment.SupportLearning
open scoped BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable
variable {d : ℕ}

def valueLoss (μ G : ℝ) : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ) :=
  ContinuousLinearMap.pi fun i ↦ μ •
    ((1 / (d : ℝ)) • ∑ j : Fin d, ContinuousLinearMap.proj j +
      G • (ContinuousLinearMap.proj i -
        (1 / (d : ℝ)) • ∑ j : Fin d, ContinuousLinearMap.proj j))

theorem valueLoss_apply (μ G : ℝ) (v : Fin d → ℝ) (i : Fin d) :
    valueLoss μ G v i = μ * (mean v + G * (v i - mean v)) := by
  simp [valueLoss, mean, div_eq_mul_inv, mul_comm]
  ring

namespace Block
variable [NeZero d] (P : Training.Block)

/-- The value coordinates of the computed full affine matrix reference
are exactly RT1.9. This identifies the reference from its ODE and zero
initial condition; no value enclosure or terminal bank is a premise. -/
theorem reference_value {q ν A : ℝ} (hq : 0 ≤ q) (hν : 0 < ν) (hrate : 0 < P.rate)
    (hτ : 0 < P.τ) (hA : 0 < A) (reward : Fin 2 → Fin d → ℝ)
    (t : ℝ) (i : Fin d) (b : Fin 2) :
    P.reference reward (resetGenerator q hq) (fun _ ↦ 1 / (d : ℝ)) ν A t
      (.inr (i.castAdd 3, b)) =
      valueReference P.τ A (filterF q ν P.rate / filterG q ν P.rate)
        (filterG q ν P.rate) (P.η b / P.τ * A ^ 2 / (d : ℝ)) (reward b) t i := by
  let μ := P.η b / P.τ * A ^ 2 / (d : ℝ)
  let F := filterF q ν P.rate
  let G := filterG q ν P.rate
  have hG : 0 < G := by dsimp [G, filterG, filterF]; positivity
  let f := fun t (i : Fin d) ↦
    P.reference reward (resetGenerator q hq) (fun _ ↦ 1 / (d : ℝ)) ν A t
      (.inr (i.castAdd 3, b))
  let g := valueReference P.τ A (F / G) G μ (reward b)
  let force := fun i : Fin d ↦ P.η b * A / (d : ℝ) * (mean (reward b) + F * (reward b i - mean
    (reward b)))
  let loss : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ) := valueLoss μ G
  let rhs := fun (_ : ℝ) (v : Fin d → ℝ) ↦ force - loss v
  have hl (v : Fin d → ℝ) (j : Fin d) : loss v j = μ * (mean v + G * (v j - mean v)) :=
    valueLoss_apply μ G v j
  have hf (s : ℝ) : HasDerivAt f (rhs s (f s)) s := by
    apply hasDerivAt_pi.mpr
    intro j
    have he := hasDerivAt_pi.mp
      (matrixLearningCoordinates_ode
        (P.averagedCoefficient (resetGenerator q hq) (fun _ ↦ 1 / (d : ℝ)) ν A) 1
        (P.averagedForce reward (resetGenerator q hq) (fun _ ↦ 1 / (d : ℝ)) ν A) s)
      (.inr (j.castAdd 3, b))
    simp only [one_smul, Pi.sub_apply, P.averaged_value_force hq hν hrate,
      P.averaged_value_mul hq hν hrate] at he
    simpa only [f, Block.reference, rhs, Pi.sub_apply, force, hl, μ, F, G] using he
  have hg (s : ℝ) : HasDerivAt g (rhs s (g s)) s := by
    apply hasDerivAt_pi.mpr
    intro j
    have he := valueReference_ode (τ := P.τ) (A := A) (C := F / G) (G := G) (μ := μ) (reward b) s j
    convert he using 1
    simp only [rhs, Pi.sub_apply, force, hl, g]
    dsimp [μ]
    field_simp [hτ.ne', hA.ne', hG.ne']
  have he : f = g := ODE_solution_unique_univ
    (s := fun _ ↦ Set.univ) (v := rhs)
    (fun _ ↦ ((LipschitzWith.const force).sub loss.lipschitzWith).lipschitzOnWith)
    (fun s ↦ ⟨hf s, Set.mem_univ _⟩) (fun s ↦ ⟨hg s, Set.mem_univ _⟩)
    (t₀ := 0) (by
      dsimp [f, g]
      rw [P.reference_zero, valueReference_zero]
      rfl)
  exact congrFun (congrFun he t) i

end Block
end
end MindFormal.A617Choice.Training
