import MindFormal.Example.A617Judgment.EpisodeAcquisitionParameters
set_option linter.style.header false

/-! The comparison matrix is the full averaged II solution, with its
closed exponential form and its proved Euclidean ceiling. -/
namespace MindFormal.A617Judgment.EpisodeFamily
noncomputable section
open Matrix Episodes
open scoped BigOperators NNReal
variable {N : ℕ} [NeZero N]

def learnedMatrix (P : Parameters) (Q : Generator (Fin N)) (d : Fin N → ℝ)
    (U T : ℝ) (i : Fin N) : Fin N → ℝ :=
  matrixLearningCoordinates (rowMatrix Q d P.activity.ν P.rate (amplitude P U) P.β i)
    P.m (rowForce Q d P.activity.ν P.rate (amplitude P U) U P.β i) T

theorem learnedMatrix_closed (P : Parameters) (Q : Generator (Fin N)) (hir : Q.Irreducible)
    (d : Fin N → ℝ) (hd : d ᵥ* Q.Q = 0) (hds : ∑ i, d i = 1) (hdpos : ∀ i, 0 < d i)
    {U : ℝ} (hA : 0 < amplitude P U) (q : ℝ≥0) (hq : 0 < (q : ℝ))
    (hcap : ∀ i, -(q : ℝ) ≤ Q.Q i i) (T : ℝ) (i : Fin N) :
    learnedMatrix P Q d U T i =
      (1-NormedSpace.exp ((-P.m*T) • rowMatrix Q d P.activity.ν P.rate (amplitude P U) P.β i))
        *ᵥ ((rowMatrix Q d P.activity.ν P.rate (amplitude P U) P.β i)⁻¹ *ᵥ
          rowForce Q d P.activity.ν P.rate (amplitude P U) U P.β i) := by
  unfold learnedMatrix matrixLearningCoordinates
  rw [matrixLearningRow_closed _ (rowMatrix_isUnit Q hir d hd hds hdpos
    P.activity.ν_pos P.rate_pos hA P.β_pos P.β_lt_one.le q hq hcap i)]

theorem learnedMatrix_bound (P : Parameters) (Q : Generator (Fin N)) (hir : Q.Irreducible)
    (d : Fin N → ℝ) (hd : d ᵥ* Q.Q = 0) (hds : ∑ i, d i = 1) (hdpos : ∀ i, 0 < d i)
    {U T : ℝ} (hA : 0 < amplitude P U) (hT : 0 ≤ T)
    (q : ℝ≥0) (hq : 0 < (q : ℝ)) (hcap : ∀ i, -(q : ℝ) ≤ Q.Q i i) (i j : Fin N) :
    |learnedMatrix P Q d U T i j| ≤ learnedCeiling P Q d U := by
  have hc : 0 < P.β*amplitude P U*d i := mul_pos (mul_pos P.β_pos hA) (hdpos i)
  have hco := rowMatrix_coercive Q hir d hd hds P.activity.ν_pos P.rate_pos
    hA.le P.β_lt_one.le q hq hcap i
  have hh := (matrixLearningCoordinates_bounds _ hc P.m_pos.le hco
    (rowForce Q d P.activity.ν P.rate (amplitude P U) U P.β i) hT j).1
  apply hh.trans
  exact (le_abs_self _).trans (by simpa only [Real.norm_eq_abs,learnedCeiling] using
    (norm_le_pi_norm (fun k ↦
      ‖WithLp.toLp 2 (rowForce Q d P.activity.ν P.rate (amplitude P U) U P.β k)‖ /
        (P.β*amplitude P U*d k)) i))

end
end MindFormal.A617Judgment.EpisodeFamily
