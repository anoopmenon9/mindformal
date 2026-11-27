import MindFormal.Run.GroupsWorld.NativeMargins
import MindFormal.Tools.A630EncounterLaws.StageMargins

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.A630EncounterLaws
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld FiniteDecision A640Standards
open scoped NNReal

variable {Ω A J O : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Fintype O]
  {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}

/-- A complete stage certificate uses actual IV release and qualification,
every native focus rival, acquired payoff error, opponent error and live
score error. Its conclusion is an actual focus record, not an assumed
successful history or prescribed native winner. -/
structure FocusStage (r : ObservedContinuation μ ℱ A N n V Λ J)
    (H : ℝ≥0) (ω : Ω) (a : A) (index : ℕ) (winner : Fin (N a)) where
  left : ℝ
  right : ℝ
  p : O → ℝ
  q : O → ℝ
  p_probability : Probability p
  q_probability : Probability q
  payoff : Fin (N a) → O → ℝ
  acquired : Fin (N a) → ℝ
  U : ℝ
  ε : ℝ
  γ : ℝ
  scoreError : ℝ
  payoff_nonnegative : 0 ≤ U
  range : ∀ i o, payoff i o ∈ Icc 0 U
  opponent : MarkError.tv p q ≤ ε
  acquisition : ∀ i, |acquired i-mean p (payoff i)| ≤ γ
  payoff_gap : ∀ i, i ≠ winner →
    2*U*ε+2*γ+2*scoreError < mean q (payoff winner)-mean q (payoff i)
  released : r.nativeRelease H ω a true index ≤ right
  deadline : right ≤ H
  before : ∀ t, r.nativeRelease H ω a true index ≤ t → t < left →
    ∀ i, r.nativeGuard H ω a true t i < 0
  qualifies : 0 ≤ r.nativeGuard H ω a true right winner
  guard : ∀ t ∈ Icc left right, ∀ i, i ≠ winner →
    0 ≤ r.nativeGuard H ω a true t i → 0 ≤ r.nativeGuard H ω a true t winner
  score : ∀ t ∈ Icc left right, ∀ i,
    |r.nativeScore H ω a true t i-acquired i| ≤ scoreError

theorem FocusStage.native_mark {r : ObservedContinuation μ ℱ A N n V Λ J}
    {H : ℝ≥0} {ω : Ω} {a : A} {index : ℕ} {winner : Fin (N a)}
    (s : FocusStage (O:=O) r H ω a index winner) :
    ∃ t ∈ Icc s.left s.right,
      (r.records H ω a true).val.val index=(t,Sum.inl winner) := by
  apply ObservedContinuation.RaceMargin.native_mark
  refine ⟨s.released,s.deadline,s.before,s.qualifies,?_⟩
  intro t ht i hi hq
  refine ⟨s.guard t ht i hi hq,?_⟩
  have hop := opponent_gap s.p s.q s.p_probability s.q_probability s.payoff
    s.payoff_nonnegative s.range s.opponent winner i
  have ha := s.acquisition winner
  have hb := s.acquisition i
  have hsw := s.score t ht winner
  have hsi := s.score t ht i
  have hg := s.payoff_gap i hi
  linarith [(abs_le.mp hop).1,(abs_le.mp ha).1,(abs_le.mp hb).2,
    (abs_le.mp hsw).1,(abs_le.mp hsi).2]

end
end MindFormal.A630EncounterLaws
