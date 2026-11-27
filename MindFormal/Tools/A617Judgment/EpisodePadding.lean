import MindFormal.Tools.A617Judgment.EpisodeCoefficientOccupation
set_option linter.style.header false

/-! The unpresented port has zero forcing and zero comparison trajectory.
Its complete binding loss remains in the coefficient matrix. No inverse
is formed at its zero occupancy. -/
namespace MindFormal.A617Judgment.Episodes
noncomputable section
open Set MeasureTheory Matrix
open scoped BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable
variable {N : ℕ}

def padVector (x : Fin N → ℝ) : Fin (N+1) → ℝ := Fin.lastCases 0 x
def padMatrix (M : Matrix (Fin N) (Fin N) ℝ) : Matrix (Fin (N+1)) (Fin (N+1)) ℝ :=
  Fin.lastCases 0 (fun i ↦ padVector (M i))

@[simp] theorem padVector_active (x : Fin N → ℝ) (i : Fin N) :
    padVector x i.castSucc=x i := by simp [padVector]
@[simp] theorem padVector_extra (x : Fin N → ℝ) : padVector x (Fin.last N)=0 := by
  simp [padVector]
@[simp] theorem padMatrix_active (M : Matrix (Fin N) (Fin N) ℝ) (i j : Fin N) :
    padMatrix M i.castSucc j.castSucc=M i j := by simp [padMatrix]
@[simp] theorem padMatrix_extra_row (M : Matrix (Fin N) (Fin N) ℝ) (j : Fin (N + 1)) :
    padMatrix M (Fin.last N) j=0 := by simp [padMatrix]
@[simp] theorem padMatrix_extra_column (M : Matrix (Fin N) (Fin N) ℝ) (i : Fin (N + 1)) :
    padMatrix M i (Fin.last N)=0 := by
  refine Fin.lastCases ?_ (fun i ↦ ?_) i <;> simp [padMatrix]

theorem padMatrix_mulVec (M : Matrix (Fin N) (Fin N) ℝ) (x : Fin N → ℝ) :
    padMatrix M *ᵥ padVector x=padVector (M *ᵥ x) := by
  ext i
  refine Fin.lastCases ?_ (fun i ↦ ?_) i
  · simp [Matrix.mulVec,dotProduct]
  · simp [Matrix.mulVec,dotProduct,Fin.sum_univ_castSucc]

theorem pad_signal (U : ℝ) (world : ℝ → Fin N) (i : Fin N) (t : ℝ) :
    portSignal U (fun s ↦ (world s).castSucc) i.castSucc t=portSignal U world i t := by
  simp [portSignal]

theorem pad_signal_extra (U : ℝ) (world : ℝ → Fin N) (t : ℝ) :
    portSignal U (fun s ↦ (world s).castSucc) (Fin.last N) t=0 := by
  simp [portSignal,Fin.castSucc_ne_last]

theorem pad_baselineX (ν A : ℝ) (world : ℝ → Fin N) (i : Fin N) (t : ℝ) :
    baselineX ν A (fun s ↦ (world s).castSucc) i.castSucc t=baselineX ν A world i t := by
  simp only [baselineX]
  congr 1
  funext s
  exact pad_signal A world i s

theorem pad_baselineX_extra (ν A : ℝ) (world : ℝ → Fin N) (t : ℝ) :
    baselineX ν A (fun s ↦ (world s).castSucc) (Fin.last N) t=0 := by
  simp [baselineX,pad_signal_extra,expConv]

theorem pad_baselineR (ν rate A : ℝ) (world : ℝ → Fin N) (i : Fin N) (t : ℝ) :
    baselineR ν rate A (fun s ↦ (world s).castSucc) i.castSucc t=
      baselineR ν rate A world i t := by
  simp only [baselineR]
  congr 1
  funext s
  exact pad_baselineX ν A world i s

theorem pad_baselineR_extra (ν rate A : ℝ) (world : ℝ → Fin N) (t : ℝ) :
    baselineR ν rate A (fun s ↦ (world s).castSucc) (Fin.last N) t=0 := by
  simp [baselineR,pad_baselineX_extra,expConv]

theorem pad_baselineForce_extra (ν rate A U β : ℝ) (world : ℝ → Fin N)
    (j : Fin (N + 1)) (t : ℝ) :
    baselineForce ν rate A U β (fun s ↦ (world s).castSucc) (Fin.last N) t j=0 := by
  simp [baselineForce,instantForce,pad_signal_extra,pad_baselineX_extra]

theorem pad_baselineForce_active (ν rate A U β : ℝ) (world : ℝ → Fin N)
    (i j : Fin N) (t : ℝ) :
    baselineForce ν rate A U β (fun s ↦ (world s).castSucc) i.castSucc t j.castSucc=
      baselineForce ν rate A U β world i t j := by
  simp only [baselineForce,instantForce,pad_signal,pad_baselineX,pad_baselineR]

theorem pad_baselineForce_column (ν rate A U β : ℝ) (world : ℝ → Fin N)
    (i : Fin (N + 1)) (t : ℝ) :
    baselineForce ν rate A U β (fun s ↦ (world s).castSucc) i t (Fin.last N)=0 := by
  simp [baselineForce,instantForce,pad_baselineR_extra]

end
end MindFormal.A617Judgment.Episodes
