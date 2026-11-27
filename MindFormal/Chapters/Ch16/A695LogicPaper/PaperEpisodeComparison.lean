import MindFormal.Chapters.Ch16.A695LogicPaper.PaperEpisodeBounds
import MindFormal.Tools.A695LogicPaper.PaperGameBilling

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
  (Λ : ℝ) (hΛ : 0 < Λ)
local notation "gross" => G.gross P σs hs ground complete v Λ hΛ.le
local notation "loss" => G.loss P σs hs ground complete v Λ hΛ.le
local notation "bad" => G.bad P σs hs ground complete v Λ hΛ.le
local notation "total" => G.total P σs hs ground complete v Λ hΛ.le

/-- An actual finite game comparison, including complete participant
errors, all processing through payment time and the physical pulse baseline.
The prize scale is a declared part of the instrument. -/
theorem episode_comparison (hκ : P.parameters.κ=gameDelivery (viewCount Symbol))
    (ε : ℝ) (hp : ground.μ.real bad ≤ ε) (i j : Fin n) :
    Λ*(G.reference i-G.reference j-G.range*ε-G.range*ε)-
      (9/4)*(G.paymentTime+G.paymentTime : ℝ) ≤
        (∫ ω,total i ω ∂ground.μ)-(∫ ω,total j ω ∂ground.μ) := by
  let := ground.probability
  have hi:=G.gross_integrable P σs hs ground complete v Λ hΛ.le i
  have hj:=G.gross_integrable P σs hs ground complete v Λ hΛ.le j
  have hgb := gross_comparison ground.μ (gross i) (gross j)
    (fun _ ↦ G.reference i) (fun _ ↦ G.reference j) hi hj (integrable_const _)
    (integrable_const _) bad bad
    (G.bad_measurable P σs hs ground complete v Λ hΛ.le)
    (G.bad_measurable P σs hs ground complete v Λ hΛ.le)
    G.range G.range ε ε (G.reference i-G.reference j) G.range_nonnegative G.range_nonnegative
    (fun ω ↦ by linarith [(G.reference_bounds i).2,
      (G.gross_bounds P σs hs ground complete v Λ hΛ.le i ω).1])
    (fun ω ↦ by linarith [(G.reference_bounds j).1,
      (G.gross_bounds P σs hs ground complete v Λ hΛ.le j ω).2])
    (G.gross_agreement P σs hs ground complete v Λ hΛ.le i)
    (G.gross_agreement P σs hs ground complete v Λ hΛ.le j) hp hp (by simp)
  have hli:=G.loss_bill P σs hs ground complete v Λ hΛ.le hκ i
  have hlj:=G.loss_bill P σs hs ground complete v Λ hΛ.le hκ j
  have hupper : (∫ ω,loss i ω ∂ground.μ) ≤ 9*(G.paymentTime : ℝ)/4 := by
    have hb:=integral_mono_ae hli.1 (integrable_const (9*(G.paymentTime : ℝ)/4))
      (hli.2.mono fun _ h ↦ h.2)
    simpa using hb
  have hnonnegative : 0 ≤ ∫ ω,loss j ω ∂ground.μ:=
    integral_nonneg_of_ae (hlj.2.mono fun _ h ↦ h.1)
  have hcost : (∫ ω,loss i ω ∂ground.μ)-(∫ ω,loss j ω ∂ground.μ) ≤
      (9/4)*(G.paymentTime+G.paymentTime : ℝ) := by
    linarith [G.paymentTime.coe_nonneg]
  have hx : (∫ _ : Ω,paymentBaseline (Γ:=Symbol) ∂ground.μ)-
      (∫ _ : Ω,paymentBaseline (Γ:=Symbol) ∂ground.μ) ≤ (0 : ℝ)+0 := by linarith
  have ht:=total_comparison ground.μ (gross i) (gross j) (loss i) (loss j)
    (fun _ ↦ paymentBaseline (Γ:=Symbol)) (fun _ ↦ paymentBaseline (Γ:=Symbol))
    hi hj hli.1 hlj.1 (integrable_const _) (integrable_const _)
    Λ (G.reference i-G.reference j-G.range*ε-G.range*ε)
    G.paymentTime G.paymentTime 0 0 hΛ hgb hcost hx
  simpa only [PreparedGame.total,sub_zero] using ht

omit P σs hs Λ hΛ in
/-- The member is chosen once before every declared scale and score in
this finite prepared game. Its original-noise participant failure bound
and actual total-return comparisons are simultaneous. -/
theorem native_episode {ε : ℝ} (hε : 0 < ε) :
    ∃ (P : EnvelopeParameters (viewCount Symbol)) (σs : ℝ) (hs : P.parameters.σ ≤ σs),
      InstanceAdmission (drawMind P σs) ∧ P.parameters.κ=gameDelivery (viewCount Symbol) ∧
      0 < P.parameters.σ ∧ 0 < σs ∧ ∀ (Λ : ℝ) (hΛ : 0 < Λ),
      (∀ B : Set Ω,MeasurableSet[ground.filtration 0] B →
        ground.μ.real (B ∩ G.bad P σs hs ground complete v Λ hΛ.le) ≤
          ε*ground.μ.real B) ∧
      (∀ i j : Fin n,
        Λ*(G.reference i-G.reference j-G.range*ε-G.range*ε)-
          (9/4)*(G.paymentTime+G.paymentTime : ℝ) ≤
            (∫ ω,G.total P σs hs ground complete v Λ hΛ.le i ω ∂ground.μ)-
              (∫ ω,G.total P σs hs ground complete v Λ hΛ.le j ω ∂ground.μ)) ∧
      ∀ i : Fin n,∀ᵐ ω ∂ground.μ,G.total P σs hs ground complete v Λ hΛ.le i ω=
        (∫ t in Ioc (G.paymentTime : ℝ) (G.paymentTime+1),
          P.parameters.κ (((G.run P σs hs ground complete v Λ hΛ.le (.inl i)).supportHistory
            ω).input t) 0-
          P.parameters.κ (((G.run P σs hs ground complete v Λ hΛ.le (.inl i)).supportHistory
            ω).input t) 1)-G.loss P σs hs ground complete v Λ hΛ.le i ω := by
  let := ground.probability
  obtain ⟨P,σs,hs,had,hκ,hσ,hσs,hQ⟩:=finite_receipt_execution
    (Y:=Fin m → Fin 2 → ℕ) ground complete G.programs v hε
  refine ⟨P,σs,hs,had,hκ,hσ,hσs,?_⟩
  intro Λ hΛ
  obtain ⟨_,hprob⟩:=hQ (G.instruments P σs hs ground complete v Λ hΛ.le)
    (fun i ↦ by cases i <;> exact G.deadline_window _)
  have hb : ground.μ.real (G.bad P σs hs ground complete v Λ hΛ.le) ≤ ε := by
    simpa only [PreparedGame.bad,PreparedGame.run,univ_inter,probReal_univ,mul_one]
      using hprob univ MeasurableSet.univ
  exact ⟨hprob,G.episode_comparison P σs hs ground complete v Λ hΛ hκ ε hb,
    G.physical_total P σs hs ground complete v Λ hΛ.le hκ⟩

end
end MindFormal.A695LogicPaper.PaperGames.PreparedGame
