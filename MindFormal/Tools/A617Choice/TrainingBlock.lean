import MindFormal.Tools.A617Judgment.SupportBlockPaths
import MindFormal.Tools.A617Judgment.SupportAffineIdentity

set_option linter.style.header false

namespace MindFormal.A617Choice.Training
noncomputable section
open Set MeasureTheory Matrix A617Judgment A617Judgment.Episodes A617Judgment.SupportLearning
open scoped BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

/-- Primitive RT1.8 parameters for the full affine training reference.
Each kind has its own rate; all N squared relation coordinates remain. -/
structure Block where
  β : ℝ
  m : ℝ
  η : Fin 2 → ℝ
  τ : ℝ
  rate : ℝ
  ε : ℝ
  U : ℝ

namespace Block
variable {d : ℕ} (P : Block)

def unitParameters : SlowParameters := ⟨P.β, 1, 1, P.τ, P.rate, P.ε, P.U⟩

def rowRate : Slow d → ℝ
  | .inl _ => P.m
  | .inr (_, b) => P.η b

def force (reward : Fin 2 → Fin d → ℝ) (c : Slow d) : Quadratic (Fin d) :=
  P.rowRate c • P.unitParameters.force reward c

def coefficient (c k : Slow d) : Quadratic (Fin d) :=
  P.rowRate c • P.unitParameters.coefficient c k

def averagedForce (reward : Fin 2 → Fin d → ℝ) (Q : Generator (Fin d))
    (π : Fin d → ℝ) (ν A : ℝ) : Slow d → ℝ :=
  fun c ↦ Quadratic.average Q π ν P.rate A (P.force reward c)

def averagedCoefficient (Q : Generator (Fin d)) (π : Fin d → ℝ) (ν A : ℝ) :
    Matrix (Slow d) (Slow d) ℝ :=
  fun c k ↦ Quadratic.average Q π ν P.rate A (P.coefficient c k)

def reference (reward : Fin 2 → Fin d → ℝ) (Q : Generator (Fin d))
    (π : Fin d → ℝ) (ν A : ℝ) (t : ℝ) : Slow d → ℝ :=
  matrixLearningCoordinates (P.averagedCoefficient Q π ν A) 1
    (P.averagedForce reward Q π ν A) t

theorem reference_zero (reward : Fin 2 → Fin d → ℝ) (Q : Generator (Fin d))
    (π : Fin d → ℝ) (ν A : ℝ) : P.reference reward Q π ν A 0 = 0 := by
  simp [reference, matrixLearningCoordinates, matrixLearningRow]

theorem reference_integral (reward : Fin 2 → Fin d → ℝ) (Q : Generator (Fin d))
    (π : Fin d → ℝ) (ν A t : ℝ) :
    P.reference reward Q π ν A t = ∫ s in 0..t,
      P.averagedForce reward Q π ν A -
        P.averagedCoefficient Q π ν A *ᵥ P.reference reward Q π ν A s := by
  simpa only [reference, one_smul] using matrixLearningCoordinates_integral
    (P.averagedCoefficient Q π ν A) 1 (P.averagedForce reward Q π ν A) t

def forcePath (reward : Fin 2 → Fin d → ℝ) (ν A : ℝ) (world : ℝ → Fin d)
    (t : ℝ) : Slow d → ℝ :=
  fun c ↦ Quadratic.path (P.force reward c) ν P.rate A world (world t) t

def coefficientPath (ν A : ℝ) (world : ℝ → Fin d) (t : ℝ) :
    Matrix (Slow d) (Slow d) ℝ :=
  fun c k ↦ Quadratic.path (P.coefficient c k) ν P.rate A world (world t) t

theorem forcePath_integrable (reward : Fin 2 → Fin d → ℝ) (ν A : ℝ)
    (world : ℝ → Fin d) (hm : ∀ i, MeasurableSet {t | world t = i})
    {T : ℝ} (hT : 0 ≤ T) : IntervalIntegrable (P.forcePath reward ν A world) volume 0 T := by
  apply intervalIntegrable_of_eval
  intro c
  exact Quadratic.switching_path_integrable (P.force reward c) ν P.rate A world hm hT

theorem coefficientPath_integrable (ν A : ℝ) (world : ℝ → Fin d)
    (hm : ∀ i, MeasurableSet {t | world t = i}) {T : ℝ} (hT : 0 ≤ T) (c k : Slow d) :
    IntervalIntegrable (fun t ↦ P.coefficientPath ν A world t c k) volume 0 T :=
  Quadratic.switching_path_integrable (P.coefficient c k) ν P.rate A world hm hT

/-- The full affine branch, before averaging: II includes both losses,
III includes the endogenous trace derivative and its own kind rate. -/
theorem affine_identity (reward : Fin 2 → Fin d → ℝ) (s : Fin d)
    (x r : Fin d → ℝ) (y : Slow d → ℝ) (c : Slow d) :
    (fun k ↦ (P.force reward k).eval s x r) c -
      ((fun k l ↦ (P.coefficient k l).eval s x r) *ᵥ y) c =
      P.rowRate c * (P.unitParameters.affineWriter (fun b ↦ reward b s)
        (fun i ↦ P.U * requested s i) (expand x) (expand r) y c) := by
  simp only [force, coefficient, Quadratic.eval_smul, mulVec, dotProduct]
  simp_rw [mul_assoc]
  rw [ ← Finset.mul_sum,  ← mul_sub]
  congr 1
  exact congrFun (P.unitParameters.affineWriter_identity reward s x r y).symm c

end Block
end
end MindFormal.A617Choice.Training
