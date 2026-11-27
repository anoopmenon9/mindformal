import MindFormal.Run.A617Market.WriterRows
import MindFormal.Run.A617Market.Marks

set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false
namespace MindFormal.A617Market
noncomputable section
open MeasureTheory Set GroupsWorld A595Trade
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

variable {C T Λ : Type*} {n : ℕ} [Fintype C] [Fintype Λ]

/-- Changing a delivered packet at the SAME full state shifts every
forecast residual by its actual primary encoding, including all horizons. -/
theorem returned_residual_difference (d : MindDriftData C n T Λ)
    (u u' : C → ℝ) (s : MindState C n T Λ) (a : T) (k : Fin n) :
    assembledResidual d u' s a k=assembledResidual d u s a k+
      (d.reward u' k-d.reward u k) := by
  unfold assembledResidual
  ring

/-- Exact section 4 partial of III. There is no universal sign because
the complete nonlinear response and both packets remain in the difference. -/
theorem returned_value_writer_difference (d : MindDriftData C n T Λ)
    (u u' q : C → ℝ) (s : MindState C n T Λ) (i : C) (a : T) (k : Fin n) :
    assembledDrift d u' q s (.inr (.inr (.inl (i,k,a))))-
      assembledDrift d u q s (.inr (.inr (.inl (i,k,a))))=
      d.presence (mindTrace s i)*d.η k*
        (d.response (fun v ↦ assembledResidual d u s a v+(d.reward u' v-d.reward u v)) k-
          d.response (assembledResidual d u s a) k) := by
  have he : assembledResidual d u' s a=
      fun v ↦ assembledResidual d u s a v+(d.reward u' v-d.reward u v) :=
    funext fun v ↦ returned_residual_difference d u u' s a v
  change d.presence (mindTrace s i)*d.η k*d.response (assembledResidual d u' s a) k-
    d.presence (mindTrace s i)*d.η k*d.response (assembledResidual d u s a) k=_
  rw [he]
  ring

/-- II keeps its whole two-writer row and received-surprise gain. Returned
packets also enter the actual drive; no own-cue delta replaces its forecast. -/
theorem returned_relation_writer (d : MindDriftData C n T Λ)
    (u q : C → ℝ) (s : MindState C n T Λ) (i j : C) :
    assembledDrift d u q s (.inl (i,j))=
      d.gain (fun a k ↦ |assembledResidual d u s a k|)*
        ((1-d.β)*d.presence (mindTrace s j)*
          (d.drive (u i) (q i) (mindValue s i)-
            ∑ l, mindRelation s i l*mindActivity s l)+
          d.β*mindActivity s i*(d.presence (mindTrace s j)-mindRelation s i j)) := by
  change _*_=_
  ring

theorem actual_trade_selection {N : ℕ} {M : Fin N → ℕ}
    (o : Ticket M) (h : Histories M) (s : Ledger N) :
    o.Legal h s ↔ o.represented=true ∧ 0 ≤ o.price ∧
      o.seller.val ∈ s.holders ∧ o.buyer.val ∉ s.holders ∧ o.price ≤ s.cash o.buyer ∧
      (o.nativeQuote=true → FirstMark h o.quoter o.quoteIndex o.quoteLabel o.entry o.quoteDeadline) ∧
      (o.nativeQuote=true → o.quoteDeadline < o.assentEntry) ∧
      FirstMark h o.seller o.sellerIndex o.sellerLabel o.assentEntry o.deadline ∧
      FirstMark h o.buyer o.buyerIndex o.buyerLabel o.assentEntry o.deadline := Iff.rfl

theorem actual_transfer {N : ℕ} {M : Fin N → ℕ}
    (o : Ticket M) (h : Histories M) (s : Ledger N) (hl : o.Legal h s) :
    (o.settle h s).holders=transfer s.holders o.seller.val o.buyer.val ∧
      (o.settle h s).cash=cashTransfer s.cash o.seller o.buyer o.price := by
  simp [Ticket.settle,hl]

end
end MindFormal.A617Market
