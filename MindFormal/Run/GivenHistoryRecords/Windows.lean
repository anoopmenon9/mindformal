import MindFormal.Run.GivenHistoryRecords.Native
set_option linter.style.header false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

/-! Literal finite-window native searches of a supplied history. The added
guard carries the entering release; it never resets an ongoing clock. -/
namespace MindFormal.GivenHistoryRecords
noncomputable section
open Set MeasureTheory GroupsWorld
open scoped NNReal

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}

/-- The full-score window certificate: primitive inequalities and calendar
conditions only, with no event or successful record supplied. -/
structure WindowTests (r : ObservedContinuation μ ℱ A N n V Λ J)
    (H : ℝ≥0) (a : A) (ω : Ω) {K : ℕ}
    (label : Fin K → Fin (N a)) (center radius phase : Fin K → ℝ) : Prop where
  radius_nonnegative : ∀ q, 0 ≤ radius q
  hH : ∀ q, center q+radius q ≤ H
  hout : ∀ q, (r.member a).reads.outputs (label q)=true
  before : ∀ q t, phase q ≤ t → t < center q-radius q →
      ∀ j, (r.member a).reads.outputs j=true →
        score r H a ω t j < (r.member a).reads.actionBar
  winner : ∀ q, (r.member a).reads.actionBar ≤
      score r H a ω (center q+radius q) (label q)
  rivals : ∀ q, ∀ t ∈ Icc (center q-radius q) (center q+radius q), ∀ j,
      j ≠ label q → (r.member a).reads.outputs j=true →
      (r.member a).reads.actionBar ≤ score r H a ω t j →
      score r H a ω t j ≤ score r H a ω t (label q) ∧
      (score r H a ω t j=score r H a ω t (label q) → label q ≤ j)
  initial : ∀ h : 0<K, phase ⟨0,h⟩ ≤ (r.release a ω false : ℝ) ∧
      (r.release a ω false : ℝ) ≤ center ⟨0,h⟩+radius ⟨0,h⟩
  next : ∀ (q : Fin K) (h : q.val+1<K),
      phase ⟨q.val+1,h⟩ ≤ center q-radius q+(r.member a).pause false ∧
      center q+radius q+(r.member a).pause false ≤
        center ⟨q.val+1,h⟩+radius ⟨q.val+1,h⟩

theorem windows_of_tests (r : ObservedContinuation μ ℱ A N n V Λ J)
    (H : ℝ≥0) (a : A) (ω : Ω) {K : ℕ}
    (label : Fin K → Fin (N a)) (center radius phase : Fin K → ℝ)
    (h : WindowTests r H a ω label center radius phase) :
    ∀ q, ∃ t, (search r H a ω q.val).event=some (t,label q) ∧
      (r.records H ω a false).val.val q.val=(t,Sum.inl (label q)) ∧
      |t-center q| ≤ radius q :=
  windows r H a ω label center radius phase h.radius_nonnegative h.hH h.hout
    h.before h.winner h.rivals h.initial h.next

end
end MindFormal.GivenHistoryRecords
