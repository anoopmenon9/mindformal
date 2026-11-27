import MindFormal.Tools.A641Awareness.MatrixGeometry
import MindFormal.Tools.StationaryWriterRows.Singular

set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false

namespace MindFormal.A641Awareness
noncomputable section
open Module
open scoped BigOperators
attribute [local instance] Classical.decEq

variable {R C D : Type*} [Fintype R] [Fintype C] [Fintype D]

theorem matrixNorm_rows_le (A : Matrix R C ℝ) (ε : R → ℝ)
    (h : ∀ i,‖(WithLp.toLp 2 (A i) : EuclideanSpace ℝ C)‖ ≤ ε i) :
    matrixNorm A ≤ Real.sqrt (∑ i,ε i^2) := by
  rw [matrixNorm_rows]
  apply Real.sqrt_le_sqrt
  apply Finset.sum_le_sum
  intro i _
  exact pow_le_pow_left₀ (norm_nonneg _) (h i) 2

theorem matrixNorm_sub_comm (A B : Matrix R C ℝ) : matrixNorm (A-B)=matrixNorm (B-A) := by
  rw [← matrixNorm_neg (B-A),neg_sub]

theorem calibration_bill (A P Ω K : Matrix R C ℝ) {m : ℕ} (hp : P.rank ≤ m)
    (ha : A=P+Ω) {εcal εrem : ℝ} (hcal : matrixNorm (A-K) ≤ εcal)
    (hrem : matrixNorm Ω ≤ εrem) : matrixTail K m ≤ εcal+εrem := by
  have he : K-P=(K-A)+Ω := by rw [ha];abel
  calc
    _ ≤ matrixNorm (K-P) := matrixTail_le K P hp
    _ = matrixNorm ((K-A)+Ω) := congrArg matrixNorm he
    _ ≤ matrixNorm (K-A)+matrixNorm Ω := matrixNorm_add _ _
    _ ≤ _ := by rw [matrixNorm_sub_comm K A];linarith

theorem decoder_bill (A P Ω : Matrix R C ℝ) (L : Matrix D R ℝ)
    (N Kout Ktarget : Matrix D C ℝ) {m : ℕ} (hp : P.rank ≤ m)
    (ha : A=P+Ω) (hk : Kout=L*A+N) {εrem : ℝ} (hrem : matrixNorm Ω ≤ εrem) :
    matrixTail Kout m ≤ ‖(Matrix.toEuclideanLin L).toContinuousLinearMap‖*εrem+matrixNorm N ∧
    max (matrixTail Ktarget m-‖(Matrix.toEuclideanLin L).toContinuousLinearMap‖*εrem-
      matrixNorm N) 0 ≤ matrixNorm (Kout-Ktarget) := by
  have hLP : (L*P).rank ≤ m := (Matrix.rank_mul_le_right L P).trans hp
  have he : Kout=L*P+(L*Ω+N) := by rw [hk,ha,Matrix.mul_add];abel
  have hb : matrixNorm (L*Ω+N) ≤
      ‖(Matrix.toEuclideanLin L).toContinuousLinearMap‖*εrem+matrixNorm N := by
    have hh := (matrixNorm_mul L Ω).trans
      (mul_le_mul_of_nonneg_left hrem (norm_nonneg _))
    linarith only [matrixNorm_add (L*Ω) N,hh]
  constructor
  · have hh := matrixTail_le Kout (L*P) hLP
    have he' : Kout-L*P=L*Ω+N := by rw [he];abel
    rw [he'] at hh
    exact hh.trans hb
  · apply max_le
    · have hh := calibration_bill Kout (L*P) (L*Ω+N) Ktarget hLP he le_rfl hb
      linarith
    · exact matrixNorm_nonneg _

theorem identity_two_tail_of_card_two {I : Type*} [Fintype I] (hI : Fintype.card I=2) :
    matrixTail (1 : Matrix I I ℝ) 1=1 := by
  let A : EuclideanSpace ℝ I →ₗ[ℝ] EuclideanSpace ℝ I := LinearMap.id
  have hdim : finrank ℝ (EuclideanSpace ℝ I)=2 := by simp [hI]
  have hid : Matrix.toEuclideanLin (1 : Matrix I I ℝ)=A := Matrix.toLpLin_one 2
  have hs (j : Fin (finrank ℝ (EuclideanSpace ℝ I))) : A.singularValues j=1 := by
    have hh := StationaryWriterRows.singular_direction A j
    simpa only [A,LinearMap.id_apply,hh.1] using hh.2.symm
  unfold matrixTail
  rw [hid]
  unfold spectralTailSquare
  simp_rw [hs]
  rw [hdim]
  simp only [one_pow, Finset.sum_boole, Real.sqrt_eq_one, Nat.cast_eq_one]
  apply Finset.card_eq_one.mpr
  refine ⟨1,?_⟩
  ext j
  simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_singleton]
  constructor
  · intro hj
    apply Fin.ext
    change j.val=1
    omega
  · intro hj
    rw [hj]
    norm_num

theorem identity_two_tail : matrixTail (1 : Matrix (Fin 2) (Fin 2) ℝ) 1=1 := by
  convert identity_two_tail_of_card_two (I:=Fin 2) (by simp) using 1
  congr 1
  exact congrArg (fun d : DecidableEq (Fin 2) ↦
    @One.one (Matrix (Fin 2) (Fin 2) ℝ) (@Matrix.one (Fin 2) ℝ d inferInstance inferInstance))
      (Subsingleton.elim _ _)

end
end MindFormal.A641Awareness
