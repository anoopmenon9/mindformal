import MindFormal.Tools.A617Choice.TrainingMarkedProjection
import MindFormal.Tools.A617Choice.TrainingOccupation

set_option linter.style.header false

namespace MindFormal.A617Choice.Training.Marked
noncomputable section
open Set MeasureTheory Matrix A617Judgment.Episodes A617Judgment.SupportLearning
open scoped NNReal BigOperators
variable {d k : ℕ} (P : Training.Block) (cue : Fin k → Fin d)

def deliveryPolynomial (i : Fin (d + 3)) (f : Fin k → ℝ) : Quadratic (Fin k) :=
  if h : i.val < d then
    ∑ a, if cue a = ⟨i.val, h⟩ then Quadratic.rPolynomial a f else 0
  else 0

theorem eval_delivery (i : Fin (d + 3)) (f : Fin k → ℝ)
    (s : Fin k) (x r : Fin k → ℝ) :
    (deliveryPolynomial cue i f).eval s x r = f s * expand (project cue r) i := by
  unfold deliveryPolynomial expand
  split_ifs with h
  · change (Quadratic.evalMap s x r) (∑ a, _) = _
    rw [map_sum]
    change (∑ a, (if cue a = ⟨i.val, h⟩ then
      Quadratic.rPolynomial a f else 0).eval s x r) = _
    simp only [apply_ite (fun p : Quadratic (Fin k) ↦ p.eval s x r),
      Quadratic.eval_rPolynomial, eval_zero, project, Finset.mul_sum, mul_ite, mul_zero]
  · simp only [eval_zero, mul_zero]

def force (reward : Fin 2 → Fin k → ℝ) : Slow d → Quadratic (Fin k)
  | .inl ij => pull cue (P.force (fun _ _ ↦ 0) (.inl ij))
  | .inr (i, b) => P.η b • deliveryPolynomial cue i (reward b)

def coefficient (c l : Slow d) : Quadratic (Fin k) := pull cue (P.coefficient c l)

theorem affine_identity (reward : Fin 2 → Fin k → ℝ) (s : Fin k)
    (x r : Fin k → ℝ) (y : Slow d → ℝ) :
    (fun c ↦ (force P cue reward c).eval s x r) -
      (fun c l ↦ (coefficient P cue c l).eval s x r) *ᵥ y =
      fun c ↦ P.rowRate c * P.unitParameters.affineWriter (fun b ↦ reward b s)
        (fun i ↦ P.U * requested (cue s) i)
        (expand (project cue x)) (expand (project cue r)) y c := by
  have hf : (fun c ↦ (force P cue reward c).eval s x r) =
      fun c ↦ (P.force (fun b _ ↦ reward b s) c).eval (cue s)
        (project cue x) (project cue r) := by
    funext c
    rcases c with ij | ⟨i, b⟩
    · simp only [force, eval_pull, Block.force, Block.rowRate,
        Block.unitParameters, SlowParameters.force]
    · simp only [force, Quadratic.eval_smul, eval_delivery, Block.force,
        Block.rowRate, Block.unitParameters, SlowParameters.force, eval_RSpoly,
        one_mul]
  rw [hf]
  simp only [coefficient, eval_pull]
  funext c
  exact P.affine_identity (fun b _ ↦ reward b s) (cue s)
    (project cue x) (project cue r) y c

end
end MindFormal.A617Choice.Training.Marked
