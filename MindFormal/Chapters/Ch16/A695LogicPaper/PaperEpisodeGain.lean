import MindFormal.Chapters.Ch16.A695LogicPaper.PaperEpisodeComparison

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.A695LogicPaper.PaperGames.PreparedGame
noncomputable section
open Set MeasureTheory A595Paper PrivatePaper RandomInput
open scoped NNReal
variable {n m q : ℕ} (G : PreparedGame n m) {Ω : Type*} [MeasurableSpace Ω]
  (ground : EquationGround Ω (PageFamily.Coord (viewCount Symbol+4)))
  (complete : CompletedEquationGround ground)
  (v : (Fin n ⊕ Fin m) → Fin (viewCount Symbol+4) → PageFamily.Values)

/-- A single explicitly declared prize scale pays for all finitely many
specified comparisons. All preparation, diagnostics, failed execution,
submission, waiting and payoff-baseline primary deliveries are included. -/
theorem native_episode_gain (pairs : Fin q → Fin n × Fin n) {ε δ : ℝ}
    (hε : 0 < ε) (hδ : 0 < δ)
    (hgap : ∀ k,δ ≤ G.reference (pairs k).1-G.reference (pairs k).2-G.range*ε-G.range*ε) :
    ∃ (P : EnvelopeParameters (viewCount Symbol)) (σs : ℝ) (hs : P.parameters.σ ≤ σs)
      (Λ : ℝ) (hΛ : 0 < Λ),
      InstanceAdmission (drawMind P σs) ∧ P.parameters.κ=gameDelivery (viewCount Symbol) ∧
      0 < P.parameters.σ ∧ 0 < σs ∧
      (∀ B : Set Ω,MeasurableSet[ground.filtration 0] B →
        ground.μ.real (B ∩ G.bad P σs hs ground complete v Λ hΛ.le) ≤
          ε*ground.μ.real B) ∧
      ∀ k,(∫ ω,G.total P σs hs ground complete v Λ hΛ.le (pairs k).2 ω ∂ground.μ)<
        (∫ ω,G.total P σs hs ground complete v Λ hΛ.le (pairs k).1 ω ∂ground.μ) := by
  obtain ⟨P,σs,hs,had,hκ,hσ,hσs,hgame⟩:=G.native_episode ground complete v hε
  obtain ⟨Λ,hΛ,hprice⟩:=scaled_positive (cost:=(9/4)*(G.paymentTime+G.paymentTime : ℝ)) hδ
  obtain ⟨hbad,hcompare,_⟩:=hgame Λ hΛ
  refine ⟨P,σs,hs,Λ,hΛ,had,hκ,hσ,hσs,hbad,?_⟩
  intro k
  have h:=hcompare (pairs k).1 (pairs k).2
  have hm:=mul_le_mul_of_nonneg_left (hgap k) hΛ.le
  linarith

end
end MindFormal.A695LogicPaper.PaperGames.PreparedGame
