import MindFormal.Example.RetellingSeparation.FirstFamily
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.RetellingSeparation
noncomputable section
open Set MeasureTheory
open scoped NNReal
variable {Ω : Type*} [MeasurableSpace Ω]
variable (s : ℝ) (hs : 0 < s) (G : EquationGround Ω Sources) (hG : CompletedEquationGround G)

theorem source_score_separation {good : Set Ω} (hm : MeasurableSet good)
    {failure : ℝ} (hp : 1 - failure ≤ G.μ.real good)
    (hon : ∀ ω ∈ good, NativeOutcome s hs G hG Use.original true false ω replacement ∧
      NativeOutcome s hs G hG Use.none true false ω original) :
    (1-2*failure ≤
      (∫ ω,nativeConsistency s hs G hG Use.none true false ω ∂G.μ)-
      (∫ ω,nativeConsistency s hs G hG Use.original true false ω ∂G.μ)) ∧
    (|(∫ ω,nativeConfidenceMean s hs G hG Use.original true false ω ∂G.μ)-7| ≤ 6*failure) ∧
    (|(∫ ω,nativeConfidenceMean s hs G hG Use.none true false ω ∂G.μ)-7| ≤ 6*failure) ∧
    |(∫ ω,nativeConfidenceMean s hs G hG Use.none true false ω ∂G.μ)-
      (∫ ω,nativeConfidenceMean s hs G hG Use.original true false ω ∂G.μ)| ≤ 12*failure := by
  let := G.probability
  have htot := measureReal_add_measureReal_compl (μ := G.μ) hm
  rw [probReal_univ] at htot
  have hfail : G.μ.real goodᶜ ≤ failure := by linarith
  have hiP := nativeConsistency_integrable s hs G hG Use.original true false
  have hiN := nativeConsistency_integrable s hs G hG Use.none true false
  have hgap := bounded_read_gap G.μ good hm
    (fun ω ↦ nativeConsistency s hs G hG Use.none true false ω-
      nativeConsistency s hs G hG Use.original true false ω) (hiN.sub hiP)
    (gap := 1) (by norm_num) (by norm_num : (0 : ℝ) ≤ 1) hfail (by
      intro ω hω
      have hP := nativeConsistency_answer s hs G hG Use.original true false ω (hon ω
        hω).1.answer_at_100
      have hN := nativeConsistency_answer s hs G hG Use.none true false ω (hon ω hω).2.answer_at_100
      have hp0 : replacement ≠ original := by norm_num [replacement,original]
      rw [ite_eq_right hp0] at hP
      simp only [ite_true] at hN
      rw [hP,hN]
      norm_num) (by
        intro ω _
        linarith [(nativeConsistency_range s hs G hG Use.none true false ω).1,
          (nativeConsistency_range s hs G hG Use.original true false ω).2])
  rw [integral_sub hiN hiP] at hgap
  have hP := native_confidence_expectation s hs G hG Use.original true false hm hp
    (fun ω hω ↦ (hon ω hω).1.scored_mean)
  have hN := native_confidence_expectation s hs G hG Use.none true false hm hp
    (fun ω hω ↦ (hon ω hω).2.scored_mean)
  have htri := abs_sub
    ((∫ ω,nativeConfidenceMean s hs G hG Use.none true false ω ∂G.μ)-7)
    ((∫ ω,nativeConfidenceMean s hs G hG Use.original true false ω ∂G.μ)-7)
  rw [sub_sub_sub_cancel_right] at htri
  exact ⟨by linarith,hP,hN,htri.trans (by linarith)⟩

end
end MindFormal.RetellingSeparation
