import MindFormal.Tools.A617Judgment.EpisodePadding
set_option linter.style.header false

namespace MindFormal.A617Judgment.Episodes
noncomputable section
open Set MeasureTheory Matrix
open scoped BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable
variable {N : ℕ}

def paddedRowMatrix (Q : Generator (Fin N)) (d : Fin N → ℝ) (ν rate A β : ℝ)
    (i : Fin (N + 1)) : Matrix (Fin (N+1)) (Fin (N+1)) ℝ :=
  (1-β) • padMatrix (traceMoment Q d ν rate A)+(β*A*padVector d i) • 1

def paddedRowForce (Q : Generator (Fin N)) (d : Fin N → ℝ) (ν rate A U β : ℝ)
    (i : Fin (N + 1)) : Fin (N+1) → ℝ :=
  padMatrix (fun k ↦ rowForce Q d ν rate A U β k) i

theorem pad_baselineMatrix_product (ν rate A β : ℝ) (world : ℝ → Fin N)
    (v : Matrix (Fin N) (Fin N) ℝ) (t : ℝ) (i : Fin N) :
    baselineMatrix ν rate A β (fun s ↦ (world s).castSucc) i.castSucc t *ᵥ
      padVector (v i)=padVector (baselineMatrix ν rate A β world i t *ᵥ v i) := by
  ext j
  refine Fin.lastCases ?_ (fun j ↦ ?_) j
  · simp [Matrix.mulVec,dotProduct,baselineMatrix,instantMatrix,pad_baselineR_extra]
  · simp [Matrix.mulVec,dotProduct,baselineMatrix,instantMatrix,
      Fin.sum_univ_castSucc,pad_baselineX,pad_baselineR]

theorem paddedRowMatrix_product (Q : Generator (Fin N)) (d : Fin N → ℝ)
    (ν rate A β : ℝ) (v : Matrix (Fin N) (Fin N) ℝ) (i : Fin N) :
    paddedRowMatrix Q d ν rate A β i.castSucc *ᵥ padVector (v i)=
      padVector (rowMatrix Q d ν rate A β i *ᵥ v i) := by
  rw [paddedRowMatrix,Matrix.add_mulVec,Matrix.smul_mulVec,Matrix.smul_mulVec,
    Matrix.one_mulVec,padVector_active,padMatrix_mulVec]
  ext j
  refine Fin.lastCases ?_ (fun j ↦ ?_) j
  · simp
  · simp [rowMatrix,Matrix.add_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec]

theorem paddedRowForce_extra (Q : Generator (Fin N)) (d : Fin N → ℝ)
    (ν rate A U β : ℝ) : paddedRowForce Q d ν rate A U β (Fin.last N)=0 := by
  ext j
  simp [paddedRowForce,padMatrix]

theorem paddedRowForce_active (Q : Generator (Fin N)) (d : Fin N → ℝ)
    (ν rate A U β : ℝ) (i : Fin N) :
    paddedRowForce Q d ν rate A U β i.castSucc=padVector (rowForce Q d ν rate A U β i) := by
  ext j
  refine Fin.lastCases ?_ (fun j ↦ ?_) j <;> simp [paddedRowForce,padMatrix,padVector]

theorem pad_baselineForce (ν rate A U β : ℝ) (world : ℝ → Fin N) (i : Fin N) (t : ℝ) :
    baselineForce ν rate A U β (fun s ↦ (world s).castSucc) i.castSucc t=
      padVector (baselineForce ν rate A U β world i t) := by
  ext j
  refine Fin.lastCases ?_ (fun j ↦ ?_) j
  · simp [pad_baselineForce_column]
  · simp [pad_baselineForce_active]


theorem pad_baselineMatrix_difference (Q : Generator (Fin N)) (d : Fin N → ℝ)
    (ν rate A β : ℝ) (world : ℝ → Fin N)
    (v : Matrix (Fin N) (Fin N) ℝ) (t : ℝ) (i : Fin N) :
    (baselineMatrix ν rate A β (fun s ↦ (world s).castSucc) i.castSucc t-
      paddedRowMatrix Q d ν rate A β i.castSucc) *ᵥ padVector (v i)=
      padVector ((baselineMatrix ν rate A β world i t-rowMatrix Q d ν rate A β i) *ᵥ v i) := by
  rw [Matrix.sub_mulVec,pad_baselineMatrix_product,paddedRowMatrix_product,
    Matrix.sub_mulVec]
  ext j
  refine Fin.lastCases ?_ (fun j ↦ ?_) j <;> simp [padVector]

end
end MindFormal.A617Judgment.Episodes
