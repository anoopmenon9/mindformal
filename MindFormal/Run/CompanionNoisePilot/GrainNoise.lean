import MindFormal.Equations.CompanionNoisePilot.GrainMaps
import MindFormal.Run.PhysicalBrownianRun
set_option linter.style.header false

namespace MindFormal.CompanionNoisePilot
noncomputable section
open scoped BigOperators NNReal

/-- Exactly four original independent sources: shared activity, shared
relation, and the two independent fine value drivers. -/
def coarseGrainMatrix (γ : ℝ) (ε : Fin 2 → ℝ)
    (c : CoordinateIndex (Fin 1) 2 Unit Unit) (j : Fin 4) : ℝ :=
  match c with
  | .inl _ => if j = 1 then 2 else 0
  | .inr (.inl _) => if j = 0 then 2 * γ else 0
  | .inr (.inr (.inl (_,h,_))) =>
    if h = 0 then (if j = 2 then ε 0 else 0) else (if j = 3 then -ε 1 else 0)
  | .inr (.inr (.inr _)) => 0

def fineGrainMatrix (γ : ℝ) (ε : Fin 2 → ℝ)
    (c : CoordinateIndex (Fin 2) 2 Unit Unit) (j : Fin 4) : ℝ :=
  grainFactor c * coarseGrainMatrix γ ε (grainSource c) j

theorem grain_loading {Ω : Type*} (γ : ℝ) (ε : Fin 2 → ℝ)
    (B : Fin 4 → ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    constantLoading (fineGrainMatrix γ ε) B t ω =
      grainLift (constantLoading (coarseGrainMatrix γ ε) B t ω) := by
  funext c
  simp only [constantLoading,fineGrainMatrix,grainLift_apply,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem fineGrainMatrix_activity (γ : ℝ) (ε : Fin 2 → ℝ) (i : Fin 2) (j : Fin 4) :
    fineGrainMatrix γ ε (.inr (.inl i)) j = if j = 0 then γ else 0 := by
  simp [fineGrainMatrix,grainFactor,grainSource,coarseGrainMatrix]

theorem fineGrainMatrix_relation (γ : ℝ) (ε : Fin 2 → ℝ)
    (i k : Fin 2) (j : Fin 4) :
    fineGrainMatrix γ ε (.inl (i,k)) j = if j = 1 then 1 else 0 := by
  simp [fineGrainMatrix,grainFactor,grainSource,coarseGrainMatrix]

theorem fineGrainMatrix_value (γ : ℝ) (ε : Fin 2 → ℝ) (i h : Fin 2) (j : Fin 4) :
    fineGrainMatrix γ ε (.inr (.inr (.inl (i,h,())))) j =
      if j = (if i = 0 then 2 else 3) then (if h = 0 then ε i else -ε i) else 0 := by
  fin_cases i <;> fin_cases h <;>
    simp [fineGrainMatrix,grainFactor,grainSource,coarseGrainMatrix]

end
end MindFormal.CompanionNoisePilot
