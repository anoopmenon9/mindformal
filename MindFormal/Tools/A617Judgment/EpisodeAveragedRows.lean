import MindFormal.Tools.A617Judgment.EpisodeRowMatrix
import MindFormal.Tools.A617Judgment.MatrixEvolution
set_option linter.style.header false

/-! The averaged NC1 row, its displayed matrix formula and its Euclidean
norm and total velocity bounds. No symmetry of the row matrix is assumed. -/
namespace MindFormal.A617Judgment
noncomputable section
open Matrix MeasureTheory
open scoped BigOperators RealInnerProductSpace NNReal Norms.Operator
variable {I : Type*} [Fintype I] [DecidableEq I]

theorem matrixOperator_coercive (M : Matrix I I ℝ) (c : ℝ)
    (hc : ∀ v : I → ℝ, c*(∑ j, v j^2) ≤ v ⬝ᵥ (M *ᵥ v))
    (v : EuclideanSpace ℝ I) : c*‖v‖^2 ≤ ⟪v,matrixOperator M v⟫ := by
  rw [EuclideanSpace.real_norm_sq_eq,EuclideanSpace.inner_eq_star_dotProduct,
    matrixOperator_apply,WithLp.ofLp_toLp,star_trivial,dotProduct_comm]
  exact hc (WithLp.ofLp v)

def matrixLearningRow (M : Matrix I I ℝ) (m : ℝ) (f : I → ℝ) (t : ℝ) :
    EuclideanSpace ℝ I := learningRow (matrixOperator M) m (WithLp.toLp 2 f) t

theorem matrixLearningRow_closed (M : Matrix I I ℝ) (hM : IsUnit M)
    (m : ℝ) (f : I → ℝ) (t : ℝ) :
    matrixLearningRow M m f t = WithLp.toLp 2
      ((1-NormedSpace.exp ((-m*t) • M)) *ᵥ (M⁻¹ *ᵥ f)) := by
  have hinv : matrixOperator M (WithLp.toLp 2 (M⁻¹ *ᵥ f)) = WithLp.toLp 2 f := by
    rw [matrixOperator_apply,WithLp.ofLp_toLp,Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv M ((Matrix.isUnit_iff_isUnit_det M).mp hM),Matrix.one_mulVec]
  have he := learningRow_on_range (matrixOperator M) m (WithLp.toLp 2 (M⁻¹ *ᵥ f)) t
  rw [hinv] at he
  unfold matrixLearningRow
  rw [he]
  have hexp : NormedSpace.exp ((m*t) • (-matrixOperator M)) =
      matrixOperator (NormedSpace.exp ((-m*t) • M)) := by
    rw [matrixOperator_exp,matrixOperator_smul]
    congr 1
    simp [neg_smul,smul_neg]
  unfold decay
  rw [hexp,matrixOperator_apply,WithLp.ofLp_toLp]
  apply WithLp.ofLp_injective
  change M⁻¹ *ᵥ f-NormedSpace.exp ((-m*t) • M) *ᵥ (M⁻¹ *ᵥ f) =
    (1-NormedSpace.exp ((-m*t) • M)) *ᵥ (M⁻¹ *ᵥ f)
  rw [Matrix.sub_mulVec,Matrix.one_mulVec]

theorem matrixLearningRow_bound (M : Matrix I I ℝ) {c m : ℝ} (hc : 0 < c)
    (hm : 0 ≤ m) (hM : ∀ v : I → ℝ, c*(∑ j, v j^2) ≤ v ⬝ᵥ (M *ᵥ v))
    (f : I → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    ‖matrixLearningRow M m f t‖ ≤ ‖WithLp.toLp 2 f‖/c :=
  learningRow_bound _ hc hm (matrixOperator_coercive M c hM) _ ht

theorem matrixLearningVelocity_integral_bound (M : Matrix I I ℝ) {c m : ℝ}
    (hc : 0 < c) (hm : 0 ≤ m)
    (hM : ∀ v : I → ℝ, c*(∑ j, v j^2) ≤ v ⬝ᵥ (M *ᵥ v))
    (f : I → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    (∫ s in 0..t, ‖learningVelocity (matrixOperator M) m (WithLp.toLp 2 f) s‖)
      ≤ ‖WithLp.toLp 2 f‖/c :=
  learningVelocity_integral_bound _ hc hm (matrixOperator_coercive M c hM) _ ht

namespace Episodes
variable [MeasurableSpace I] [MeasurableSingletonClass I] [TopologicalSpace I]
  [DiscreteTopology I] [Nonempty I]

def averagedRow (G : Generator I) (d : I → ℝ) (ν rate A U β m : ℝ) (i : I) (t : ℝ) :=
  matrixLearningRow (rowMatrix G d ν rate A β i) m (rowForce G d ν rate A U β i) t

theorem averagedRow_closed (G : Generator I) (hir : G.Irreducible)
    (d : I → ℝ) (hd : d ᵥ* G.Q = 0) (hds : ∑ i, d i = 1) (hdpos : ∀ i, 0 < d i)
    {ν rate A U β m : ℝ} (hν : 0 < ν) (hrate : 0 < rate) (hA : 0 < A)
    (hβ : 0 < β) (hβ1 : β ≤ 1) (q : ℝ≥0) (hq : 0 < (q : ℝ))
    (hcap : ∀ i, -(q : ℝ) ≤ G.Q i i) (i : I) (t : ℝ) :
    averagedRow G d ν rate A U β m i t = WithLp.toLp 2
      ((1-NormedSpace.exp ((-m*t) • rowMatrix G d ν rate A β i)) *ᵥ
        ((rowMatrix G d ν rate A β i)⁻¹ *ᵥ rowForce G d ν rate A U β i)) :=
  matrixLearningRow_closed _
    (rowMatrix_isUnit G hir d hd hds hdpos hν hrate hA hβ hβ1 q hq hcap i) _ _ _

theorem averagedRow_bounds (G : Generator I) (hir : G.Irreducible)
    (d : I → ℝ) (hd : d ᵥ* G.Q = 0) (hds : ∑ i, d i = 1) (hdpos : ∀ i, 0 < d i)
    {ν rate A U β m : ℝ} (hν : 0 < ν) (hrate : 0 < rate) (hA : 0 < A)
    (hβ : 0 < β) (hβ1 : β ≤ 1) (hm : 0 ≤ m) (q : ℝ≥0) (hq : 0 < (q : ℝ))
    (hcap : ∀ i, -(q : ℝ) ≤ G.Q i i) (i : I) {t : ℝ} (ht : 0 ≤ t) :
    ‖averagedRow G d ν rate A U β m i t‖ ≤
        ‖WithLp.toLp 2 (rowForce G d ν rate A U β i)‖/(β*A*d i) ∧
    (∫ s in 0..t, ‖learningVelocity (matrixOperator (rowMatrix G d ν rate A β i))
        m (WithLp.toLp 2 (rowForce G d ν rate A U β i)) s‖) ≤
        ‖WithLp.toLp 2 (rowForce G d ν rate A U β i)‖/(β*A*d i) := by
  have hc := mul_pos (mul_pos hβ hA) (hdpos i)
  have hM := rowMatrix_coercive G hir d hd hds hν hrate hA.le hβ1 q hq hcap i
  exact ⟨matrixLearningRow_bound _ hc hm hM _ ht,
    matrixLearningVelocity_integral_bound _ hc hm hM _ ht⟩

end Episodes
end
end MindFormal.A617Judgment
