import MindFormal.Chapters.Ch16.A695LogicPaper.PaperGameEpisode

set_option linter.style.header false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695LogicPaper.PaperGames.PreparedGame
noncomputable section
open Set MeasureTheory A595Paper PrivatePaper RandomInput BooleanArithmetic IntegerProgram
open scoped BigOperators NNReal
attribute [local instance] Classical.propDecidable Classical.decEq
variable {n m : ℕ} (G : PreparedGame n m) {Ω : Type*} [MeasurableSpace Ω]
  (P : EnvelopeParameters (viewCount Symbol)) (σs : ℝ) (hs : P.parameters.σ ≤ σs)
  (ground : EquationGround Ω (PageFamily.Coord (viewCount Symbol+4)))
  (complete : CompletedEquationGround ground)
  (v : (Fin n ⊕ Fin m) → Fin (viewCount Symbol+4) → PageFamily.Values)
  (Λ : ℝ) (hΛ : 0 ≤ Λ)
local notation "E" => G.run P σs hs ground complete v Λ hΛ
local notation "opp" => G.opponentRecord P σs hs ground complete v Λ hΛ

def bad : Set Ω := ⋃ i,{ω | ¬committedAgreement (E i) (G.programs i) ω}

theorem bad_measurable : MeasurableSet (G.bad P σs hs ground complete v Λ hΛ) :=
  MeasurableSet.iUnion fun i ↦ (committed_agreement_measurable (E i) (G.programs i)).compl

theorem gross_integrable (i : Fin n) : Integrable (G.gross P σs hs ground complete v Λ hΛ i)
    ground.μ :=
  receipt_score_integrable (E (.inl i)) (G.focal i) (G.focalRegisters i) opp
    ((G.opponent_record_adapted P σs hs ground complete v Λ hΛ).mono
      (ground.filtration.le _) le_rfl) (G.score i) G.range (G.score_bounds i)

theorem gross_bounds (i : Fin n) (ω : Ω) :
    0 ≤ G.gross P σs hs ground complete v Λ hΛ i ω ∧
      G.gross P σs hs ground complete v Λ hΛ i ω ≤ G.range := G.score_bounds i _ _

theorem reference_bounds (i : Fin n) : 0 ≤ G.reference i ∧ G.reference i ≤ G.range :=
  G.score_bounds i _ _

theorem gross_agreement (i : Fin n) (ω : Ω)
    (hg : ω∉G.bad P σs hs ground complete v Λ hΛ) :
    G.gross P σs hs ground complete v Λ hΛ i ω=G.reference i := by
  have hgood (j : Fin n ⊕ Fin m) : committedAgreement (E j) (G.programs j) ω := by
    by_contra hn
    exact hg (mem_iUnion.mpr ⟨j,hn⟩)
  have ho : opp ω=(fun j ↦ idealWords (G.opponent j) (G.opponentRegisters j)) := by
    funext j k
    exact hgood (.inr j) (G.opponentRegisters j k)
  exact receipt_score_agreement (E (.inl i)) (G.focal i) (G.focalRegisters i) opp
    (G.score i) _ ω (hgood (.inl i)) ho

theorem loss_bill (hκ : P.parameters.κ=gameDelivery (viewCount Symbol)) (i : Fin n) :
    Integrable (G.loss P σs hs ground complete v Λ hΛ i) ground.μ ∧
    ∀ᵐ ω ∂ground.μ,0 ≤ G.loss P σs hs ground complete v Λ hΛ i ω ∧
      G.loss P σs hs ground complete v Λ hΛ i ω ≤ 9*(G.paymentTime : ℝ)/4 :=
  receipt_processing_bill P σs hs ground complete (v (.inl i)) (G.focal i).initial
    drawView bitGlyph (.write 1 ((G.focal i).initial.view 1)) RandomInput.table
    (G.focalInstrument P σs hs ground complete v Λ hΛ i) hκ

/-- These totals are actual primary deliveries: the post-commit reward
pulse minus all signed primary loss through payment time, including waits.
The payoff-pulse background is charged once. -/
theorem physical_total (hκ : P.parameters.κ=gameDelivery (viewCount Symbol))
    (i : Fin n) : ∀ᵐ ω ∂ground.μ,
    G.total P σs hs ground complete v Λ hΛ i ω=
      (∫ t in Ioc (G.paymentTime : ℝ) (G.paymentTime+1),
        P.parameters.κ (((E (.inl i)).supportHistory ω).input t) 0-
          P.parameters.κ (((E (.inl i)).supportHistory ω).input t) 1)-
        G.loss P σs hs ground complete v Λ hΛ i ω := by
  filter_upwards [physicalBrownian_good_ae (E (.inl i)).own.data.toPhysicalNoiseData] with ω hg
  have hp:=receipt_physical_payment P σs hs ground complete (v (.inl i)) (G.focal i).initial
    drawView bitGlyph (.write 1 ((G.focal i).initial.view 1)) RandomInput.table
    (G.focalInstrument P σs hs ground complete v Λ hΛ i) hκ ω hg
  change (∫ t in Ioc (G.paymentTime : ℝ) (G.paymentTime+1),
    P.parameters.κ (((E (.inl i)).supportHistory ω).input t) 0-
      P.parameters.κ (((E (.inl i)).supportHistory ω).input t) 1)=
        Λ*(G.gross P σs hs ground complete v Λ hΛ i ω-0)-paymentBaseline (Γ:=Symbol) at hp
  rw [hp]
  unfold total
  ring

end
end MindFormal.A695LogicPaper.PaperGames.PreparedGame
