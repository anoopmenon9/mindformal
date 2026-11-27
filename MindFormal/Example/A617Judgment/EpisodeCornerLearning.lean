import MindFormal.Example.A617Judgment.EpisodeTuning
import MindFormal.Tools.A617Judgment.EpisodeFiniteCorner
set_option linter.style.header false

/-! Slowing the learner while lengthening training preserves the full
averaged matrix at its chosen dose, including both writers. -/
namespace MindFormal.A617Judgment.EpisodeFamily
noncomputable section
open Matrix Episodes
open scoped BigOperators NNReal
variable {N : ℕ} [NeZero N]

theorem slow_learnedMatrix (P : Parameters) (Q : Generator (Fin N))
    (hir : Q.Irreducible) (d : Fin N → ℝ) (hd : d ᵥ* Q.Q = 0)
    (hds : ∑ i, d i = 1) (hdpos : ∀ i, 0 < d i)
    {U dose R bx bw : ℝ} (hA : 0 < amplitude P U)
    (hdose : 0 < dose) (hR : 0 < R) (hbx : 0 < bx) (hbw : 0 < bw)
    (q : ℝ≥0) (hq : 0 < (q : ℝ)) (hcap : ∀ i, -(q : ℝ) ≤ Q.Q i i) (i : Fin N) :
    learnedMatrix (slowParameters P dose R bx bw hdose hR hbx hbw) Q d U (R^4) i =
      matrixLearningCoordinates (rowMatrix Q d P.activity.ν P.rate (amplitude P U) P.β i)
        1 (rowForce Q d P.activity.ν P.rate (amplitude P U) U P.β i) dose := by
  change matrixLearningCoordinates
    (rowMatrix Q d P.activity.ν P.rate (amplitude P U) P.β i) (dose/R^4)
    (rowForce Q d P.activity.ν P.rate (amplitude P U) U P.β i) (R^4) = _
  conv_lhs => rw [matrixLearningCoordinates_dose _
    (rowMatrix_isUnit Q hir d hd hds hdpos P.activity.ν_pos P.rate_pos hA
      P.β_pos P.β_lt_one.le q hq hcap i)]
  congr 1
  field_simp

theorem corner_slow_learnedMatrix (P : Parameters) (Q : Generator (Fin N))
    (hir : Q.Irreducible) (d : Fin N → ℝ) (hd : d ᵥ* Q.Q = 0)
    (hds : ∑ i, d i = 1) (hdpos : ∀ i, 0 < d i)
    {t dose R bw : ℝ} (ht : 0 < t) (ht1 : t < 1)
    (hA : 0 < cornerAmplitude P.activity.σ P.activity.g t)
    (hdose : 0 < dose) (hR : 0 < R) (hbw : 0 < bw)
    (q : ℝ≥0) (hq : 0 < (q : ℝ)) (hcap : ∀ i, -(q : ℝ) ≤ Q.Q i i) (i : Fin N) :
    learnedMatrix (slowParameters (finiteCorner P t ht ht1) dose R t bw hdose hR ht hbw)
      Q d t⁻¹ (R^4) i = matrixLearningCoordinates
        (cornerMatrix Q d P.rate P.activity.σ P.activity.g t i) 1
        (cornerForce Q d P.rate P.activity.σ P.activity.g t i) dose := by
  rw [slow_learnedMatrix _ Q hir d hd hds hdpos
    (by rwa [finiteCorner_amplitude]) hdose hR ht hbw q hq hcap]
  rw [cornerMatrix_eq Q d P.rate P.activity.σ P.activity.g ht,
    cornerForce_eq Q d P.rate P.activity.σ P.activity.g ht]
  rw [finiteCorner_amplitude]
  rfl

end
end MindFormal.A617Judgment.EpisodeFamily
