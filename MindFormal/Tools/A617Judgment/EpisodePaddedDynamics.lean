import MindFormal.Tools.A617Judgment.EpisodePaddedRows
import MindFormal.Tools.A617Judgment.EpisodeAveragedCoordinates
import MindFormal.Tools.A617Judgment.EpisodeCoefficientIntegrals
set_option linter.style.header false

namespace MindFormal.A617Judgment.Episodes
noncomputable section
open Set MeasureTheory Matrix
open scoped BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable
variable {N : ℕ}

theorem padVector_continuous {v : ℝ → Fin N → ℝ} (hv : Continuous v) :
    Continuous (fun t ↦ padVector (v t)) := by
  apply continuous_pi
  intro j
  refine Fin.lastCases ?_ (fun j ↦ ?_) j
  · simpa [padVector] using (continuous_const : Continuous (fun _ : ℝ ↦ (0 : ℝ)))
  · simpa [padVector,Function.comp_def] using (continuous_apply j).comp hv

theorem padVector_integral {f : ℝ → Fin N → ℝ} {a b : ℝ}
    (hf : IntervalIntegrable f volume a b) :
    (∫ s in a..b, padVector (f s))=padVector (∫ s in a..b, f s) := by
  have hi : IntervalIntegrable (fun s ↦ padVector (f s)) volume a b := by
    constructor <;> apply Integrable.of_eval <;> intro j <;>
      refine Fin.lastCases ?_ (fun j ↦ ?_) j
    · simp [padVector]
    · simpa [padVector] using hf.1.eval j
    · simp [padVector]
    · simpa [padVector] using hf.2.eval j
  ext j
  rw [intervalIntegral_eval hi]
  refine Fin.lastCases ?_ (fun j ↦ ?_) j
  · simp [padVector]
  · simpa [padVector] using (intervalIntegral_eval hf j).symm

def paddedLearning (Q : Generator (Fin N)) (d : Fin N → ℝ)
    (ν rate A U β m t : ℝ) : Matrix (Fin (N+1)) (Fin (N+1)) ℝ :=
  padMatrix (fun i ↦ matrixLearningCoordinates (rowMatrix Q d ν rate A β i) m
    (rowForce Q d ν rate A U β i) t)

@[simp] theorem paddedLearning_extra (Q : Generator (Fin N)) (d : Fin N → ℝ)
    (ν rate A U β m t : ℝ) : paddedLearning Q d ν rate A U β m t (Fin.last N)=0 := by
  ext j
  simp [paddedLearning,padMatrix]

@[simp] theorem paddedLearning_active (Q : Generator (Fin N)) (d : Fin N → ℝ)
    (ν rate A U β m t : ℝ) (i : Fin N) :
    paddedLearning Q d ν rate A U β m t i.castSucc=
      padVector (matrixLearningCoordinates (rowMatrix Q d ν rate A β i) m
        (rowForce Q d ν rate A U β i) t) := by
  ext j
  simp [paddedLearning,padMatrix]

theorem paddedLearning_continuous (Q : Generator (Fin N)) (d : Fin N → ℝ)
    (ν rate A U β m : ℝ) (i : Fin (N + 1)) :
    Continuous (fun t ↦ paddedLearning Q d ν rate A U β m t i) := by
  refine Fin.lastCases ?_ (fun i ↦ ?_) i
  · simpa using (continuous_const : Continuous (fun _ : ℝ ↦ (0 : Fin (N+1) → ℝ)))
  · simpa using padVector_continuous
      (matrixLearningCoordinates_continuous (rowMatrix Q d ν rate A β i) m
        (rowForce Q d ν rate A U β i))

theorem paddedLearning_integral (Q : Generator (Fin N)) (d : Fin N → ℝ)
    (ν rate A U β m t : ℝ) (i : Fin (N + 1)) :
    paddedLearning Q d ν rate A U β m t i = m •
      (∫ s in 0..t, paddedRowForce Q d ν rate A U β i-
        paddedRowMatrix Q d ν rate A β i *ᵥ paddedLearning Q d ν rate A U β m s i) := by
  refine Fin.lastCases ?_ (fun i ↦ ?_) i
  · simp only [paddedLearning_extra,paddedRowForce_extra,Matrix.mulVec_zero,sub_zero,
      intervalIntegral.integral_zero,smul_zero]
  · simp only [paddedLearning_active,paddedRowForce_active]
    let v := matrixLearningCoordinates (rowMatrix Q d ν rate A β i) m
      (rowForce Q d ν rate A U β i)
    have he (s : ℝ) : paddedRowMatrix Q d ν rate A β i.castSucc *ᵥ padVector (v s)=
        padVector (rowMatrix Q d ν rate A β i *ᵥ v s) :=
      paddedRowMatrix_product Q d ν rate A β
        (fun k ↦ matrixLearningCoordinates (rowMatrix Q d ν rate A β k) m
          (rowForce Q d ν rate A U β k) s) i
    change padVector (v t)=_
    simp_rw [show ∀ s, paddedRowMatrix Q d ν rate A β i.castSucc *ᵥ
      padVector (matrixLearningCoordinates (rowMatrix Q d ν rate A β i) m
        (rowForce Q d ν rate A U β i) s)=
      padVector (rowMatrix Q d ν rate A β i *ᵥ v s) from he]
    have hs (s : ℝ) : padVector (rowForce Q d ν rate A U β i)-
        padVector (rowMatrix Q d ν rate A β i *ᵥ v s)=
        padVector (rowForce Q d ν rate A U β i-rowMatrix Q d ν rate A β i *ᵥ v s) := by
      ext j
      refine Fin.lastCases ?_ (fun j ↦ ?_) j <;> simp [padVector]
    simp_rw [hs]
    rw [padVector_integral]
    · have hv := matrixLearningCoordinates_integral (rowMatrix Q d ν rate A β i) m
        (rowForce Q d ν rate A U β i) t
      rw [show v t=m • (∫ s in 0..t,
        rowForce Q d ν rate A U β i-rowMatrix Q d ν rate A β i *ᵥ v s) from hv]
      ext j
      refine Fin.lastCases ?_ (fun j ↦ ?_) j <;> simp [padVector]
    · exact (continuous_const.sub (by
        apply continuous_pi
        intro j
        change Continuous (fun s ↦ ∑ k, rowMatrix Q d ν rate A β i j k * v s k)
        exact continuous_finsetSum _ fun k _ ↦ continuous_const.mul
          ((continuous_apply k).comp
            (matrixLearningCoordinates_continuous (rowMatrix Q d ν rate A β i) m
              (rowForce Q d ν rate A U β i))))).intervalIntegrable _ _

end
end MindFormal.A617Judgment.Episodes
