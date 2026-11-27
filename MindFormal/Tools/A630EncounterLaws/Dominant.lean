import MindFormal.Tools.A630EncounterLaws.Experience
import MindFormal.Tools.A630EncounterLaws.BinaryGaussian

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.A630EncounterLaws
noncomputable section
open FiniteDecision A640Standards.MenuGames MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal
attribute [local instance] Classical.decEq Classical.propDecidable

variable {A : Type*} [Fintype A] {C : A → Type*} [∀ i, Fintype (C i)]
  [∀ i, Nonempty (C i)] [∀ i, LinearOrder (C i)]

omit [∀ i, LinearOrder (C i)] in
theorem dominant_calibration (training free : Law A C)
    (u : A → ((j : A) → C j) → ℝ) (learned : (i : A) → C i → ℝ)
    (i : A) (best other : C i) (cover : ∀ a, a=best ∨ a=other)
    (positive : 0 < training.marginal i best) (Δ : ℝ)
    (gap : ∀ s, u i (Function.update s i best)=Δ+u i (Function.update s i other))
    (acquired : learned i best-learned i other=
      experienced training u i best-experienced training u i other) :
    experienced training u i best-experienced training u i other=
      Δ+conditionalMean training i best (fun s ↦ u i (Function.update s i other))-
        conditionalMean training i other (fun s ↦ u i (Function.update s i other)) ∧
    free.payoff u i best-free.payoff u i other=Δ ∧
    fit (learned i) (free.payoff u i)=
      |conditionalMean training i best (fun s ↦ u i (Function.update s i other))-
        conditionalMean training i other (fun s ↦ u i (Function.update s i other))|/2 ∧
    (fit (learned i) (free.payoff u i)=0 ↔
      conditionalMean training i best (fun s ↦ u i (Function.update s i other))=
        conditionalMean training i other (fun s ↦ u i (Function.update s i other))) := by
  have h := dominant_experience training free u i best other positive Δ gap
  have hf : fit (learned i) (free.payoff u i)=
      |conditionalMean training i best (fun s ↦ u i (Function.update s i other))-
        conditionalMean training i other (fun s ↦ u i (Function.update s i other))|/2 := by
    rw [fit_two _ _ best other cover,acquired,h.1,h.2]
    congr 2
    ring
  refine ⟨h.1,h.2,hf,?_⟩
  rw [hf,div_eq_zero_iff]
  norm_num [abs_eq_zero,sub_eq_zero]

def dominantScores (best : (i : A) → C i) (Δ : A → ℝ) (i : A) (a : C i) : ℝ :=
  if a=best i then Δ i else 0

theorem dominant_response (training free : Law A C)
    (u : A → ((j : A) → C j) → ℝ) (best other : (i : A) → C i)
    (distinct : ∀ i, best i ≠ other i) (cover : ∀ i a, a=best i ∨ a=other i)
    (positive : ∀ i, 0 < training.marginal i (best i)) (Δ : A → ℝ)
    (gap : ∀ i s, u i (Function.update s i (best i))=
      Δ i+u i (Function.update s i (other i))) (σ : A → ℝ≥0)
    (hs : ∀ i, 0 < σ i) (i : A) :
    Quantal.response (gaussianErrors (σ i)) (free.payoff u i)=
      Quantal.response (gaussianErrors (σ i)) (dominantScores best Δ i) := by
  apply (Quantal.gaussian_response_identifies (fun _ ↦ (σ i)^2)
    (fun _ ↦ pow_pos (hs i) 2) _ _).mpr
  intro a b
  have h := (dominant_experience training free u i (best i) (other i)
    (positive i) (Δ i) (gap i)).2
  rcases cover i a with rfl | rfl <;> rcases cover i b with rfl | rfl <;>
    simp [dominantScores,Ne.symm (distinct i)] <;> linarith

/-- In a binary constant-gap game the specified Gaussian response is
constant in all opponent mixtures, so its product fixed point exists
and is unique. The probit coordinate is derived from private errors. -/
theorem dominant_unique_qre (training : Law A C)
    (u : A → ((j : A) → C j) → ℝ) (best other : (i : A) → C i)
    (distinct : ∀ i, best i ≠ other i) (cover : ∀ i a, a=best i ∨ a=other i)
    (positive : ∀ i, 0 < training.marginal i (best i)) (Δ : A → ℝ)
    (gap : ∀ i s, u i (Function.update s i (best i))=
      Δ i+u i (Function.update s i (other i))) (σ : A → ℝ≥0)
    (hs : ∀ i, 0 < σ i) :
    ∃ Q : Law A C, Quantal Q u (fun i ↦ Quantal.response (gaussianErrors (σ i))) ∧
      (∀ S : Law A C, Quantal S u (fun i ↦ Quantal.response (gaussianErrors (σ i))) → S=Q) ∧
      ∀ i, Q.marginal i (best i)=
        A617Market.normalCDF (Δ i/(Real.sqrt 2*(σ i:ℝ))) := by
  let p := fun i ↦ Quantal.response (gaussianErrors (σ i)) (dominantScores best Δ i)
  have hp (i : A) : Probability (p i) := Quantal.response_probability _ _
  let Q := Law.independentLaw p hp
  have hm (i : A) : Q.marginal i=p i := funext (Law.independent_marginal p hp i)
  have hresponse (S : Law A C) (i : A) :
      Quantal.response (gaussianErrors (σ i)) (S.payoff u i)=p i :=
    dominant_response training S u best other distinct cover positive Δ gap σ hs i
  have hQ : Quantal Q u (fun i ↦ Quantal.response (gaussianErrors (σ i))) := by
    refine ⟨?_,?_⟩
    · intro s
      change (∏ i, p i (s i))=∏ i, Q.marginal i (s i)
      simp only [hm]
    · intro i
      exact (hm i).trans (hresponse Q i).symm
  refine ⟨Q,hQ,?_,?_⟩
  · intro S hS
    have hS' (i : A) : S.marginal i=p i := (hS.2 i).trans (hresponse S i)
    have hj : S.joint=Q.joint := by
      funext s
      rw [hS.1 s]
      simp only [hS']
      rfl
    have hext (L R : Law A C) (h : L.joint=R.joint) : L=R := by
      cases L
      cases R
      cases h
      rfl
    exact hext S Q hj
  · intro i
    rw [hm]
    change Quantal.response (gaussianErrors (σ i)) (dominantScores best Δ i) (best i)=_
    rw [binary_gaussian _ (hs i) (best i) (other i) (distinct i) (cover i)]
    simp [dominantScores,Ne.symm (distinct i)]

end
end MindFormal.A630EncounterLaws
