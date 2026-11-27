import MindFormal.Run.CountableContinuationRepair.CommonBattery
import MindFormal.Run.CountableContinuationRepair.Margins
import MindFormal.Run.A595Trade.Ledger

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A617Transaction
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld ItoFiltration A595Trade
open CountableContinuationRepair
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

variable {Ω J : Type*} [mΩ : MeasurableSpace Ω] {N : ℕ}
  {M n : Fin N → ℕ} {V Λ : Fin N → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  {E : CompleteExperiment (A := Fin N) (N := M) (n := n) (V := V) (Λ := Λ) hB}
  {H : ℝ≥0} {a : Fin N} {C : CorridorControl E a H} {ω : Ω}

/-- All reference guards, all scores, and the literal carried release
are used on either of the two native clocks. No successful record is an input. -/
structure WindowMargins (C : CorridorControl E a H) (ω : Ω)
    (c : Bool) (index : ℕ) (winner : Fin (M a)) where
  reads : C.ReadBounds ω c
  lower : ℝ
  upper : ℝ
  lower_nonneg : 0 ≤ lower
  ordered : lower ≤ upper
  within : upper ≤ H
  release : E.observed.nativeRelease H ω a c index ≤ upper
  before : ∀ t, E.observed.nativeRelease H ω a c index ≤ t → t < lower → ∀ i,
    C.referenceGuard ω c t i < -reads.guardL i*C.error
  endpoint : reads.guardL winner*C.error ≤ C.referenceGuard ω c upper winner
  rivals : ∀ t ∈ Icc lower upper, ∀ j, j≠winner →
    -reads.guardL j*C.error ≤ C.referenceGuard ω c t j →
    reads.guardL winner*C.error ≤ C.referenceGuard ω c t winner ∧
      (reads.scoreL j+reads.scoreL winner)*C.error <
        C.referenceScore ω c t winner-C.referenceScore ω c t j

namespace WindowMargins

theorem mark {c index winner} (Q : WindowMargins C ω c index winner) (ht : C.Tube ω) :
    ∃ t ∈ Icc Q.lower Q.upper,
      (E.observed.records H ω a c).val.val index=(t,Sum.inl winner) :=
  ht.native_mark c Q.reads index winner Q.lower_nonneg Q.ordered Q.within
    Q.release Q.before Q.endpoint Q.rivals

theorem race {c index winner} (Q : WindowMargins C ω c index winner) (ht : C.Tube ω) :
    E.observed.RaceMargin H ω a c index winner Q.lower Q.upper := by
  refine ⟨Q.release,Q.within,?_,?_,?_⟩
  · intro t hr hb i
    have hz : 0 ≤ t := (E.observed.release a ω c).coe_nonneg.trans ((le_max_right _ _).trans hr)
    have hh := (abs_le.mp (ht.guard c Q.reads ⟨hz,hb.le.trans (Q.ordered.trans Q.within)⟩ i)).2
    linarith [Q.before t hr hb i]
  · have hh := (abs_le.mp (ht.guard c Q.reads ⟨Q.lower_nonneg.trans Q.ordered,Q.within⟩ winner)).1
    linarith [Q.endpoint]
  · intro t ht' j hj hg
    have htH : t ∈ Icc 0 (H:ℝ) := ⟨Q.lower_nonneg.trans ht'.1,ht'.2.trans Q.within⟩
    have hgj := abs_le.mp (ht.guard c Q.reads htH j)
    have hdom := Q.rivals t ht' j hj (by linarith [hgj.2])
    have hgw := abs_le.mp (ht.guard c Q.reads htH winner)
    have hsj := abs_le.mp (ht.score c Q.reads htH j)
    have hsw := abs_le.mp (ht.score c Q.reads htH winner)
    constructor
    · linarith [hdom.1,hgw.1]
    · nlinarith [hdom.2,hsj.2,hsw.1]
end WindowMargins

/-- Every earlier slot is certified early by its own reference race, or
certified absent by all its guards. This avoids assuming firstness. -/
def PriorWindow (C : CorridorControl E a H) (ω : Ω) (index : ℕ) (entry : ℝ) : Prop :=
  (∃ (R : C.ReadBounds ω false), ∀ t ∈ Icc (E.observed.nativeRelease H ω a false index) (H:ℝ),
    ∀ i, C.referenceGuard ω false t i < -R.guardL i*C.error) ∨
  ∃ (i : Fin (M a)) (Q : WindowMargins C ω false index i), Q.upper < entry

theorem PriorWindow.early {index entry} (Q : PriorWindow C ω index entry) (ht : C.Tube ω) :
    ((E.observed.records H ω a false).val.val index).2 ≠ Sum.inr () →
      ((E.observed.records H ω a false).val.val index).1 < entry := by
  intro hn
  rcases Q with ⟨R,hq⟩ | ⟨i,Q,hQ⟩
  · have he := ht.native_defers false R index hq
    exact False.elim (hn (by rw [he]; rfl))
  · obtain ⟨t,hm,he⟩ := Q.mark ht
    simpa only [he] using hm.2.trans_lt hQ

structure FirstReferenceMargins (C : CorridorControl E a H) (ω : Ω)
    (index : ℕ) (winner : Fin (M a)) (entry deadline : ℝ) where
  window : WindowMargins C ω false index winner
  entry_before : entry ≤ window.lower
  deadline_after : window.upper ≤ deadline
  prior : ∀ j, j < index → PriorWindow C ω j entry

theorem FirstReferenceMargins.native {index winner entry deadline}
    (Q : FirstReferenceMargins C ω index winner entry deadline) (ht : C.Tube ω) :
    FirstMargin E.observed H ω a index winner entry deadline :=
  ⟨Q.window.lower,Q.window.upper,Q.entry_before,Q.deadline_after,Q.window.race ht,
    fun j hj ↦ (Q.prior j hj).early ht⟩

structure TicketReferenceMargins (C : ∀ a, CorridorControl E a H) (ω : Ω) (o : Ticket M) where
  quote : o.nativeQuote=true → FirstReferenceMargins (C o.quoter) ω o.quoteIndex
    o.quoteLabel o.entry o.quoteDeadline
  quoteBeforeAssent : o.nativeQuote=true → o.quoteDeadline<o.assentEntry
  seller : FirstReferenceMargins (C o.seller) ω o.sellerIndex o.sellerLabel o.assentEntry o.deadline
  buyer : FirstReferenceMargins (C o.buyer) ω o.buyerIndex o.buyerLabel o.assentEntry o.deadline

theorem TicketReferenceMargins.native {C : ∀ a, CorridorControl E a H} {o : Ticket M}
    (Q : TicketReferenceMargins C ω o) (ht : ∀ a, (C a).Tube ω) :
    TicketMargins E.observed H ω o :=
  ⟨fun h ↦ (Q.quote h).native (ht _),Q.quoteBeforeAssent,
    Q.seller.native (ht _),Q.buyer.native (ht _)⟩

/-- The full original-row tube and one shared preparation/run bill deliver
all tracked IV/V events and all quotes and both assents simultaneously. -/
theorem native_event_battery [Countable J]
    (C : ∀ a, CorridorControl E a H) (cap : Set Ω) (hm : MeasurableSet cap)
    {ε : ℝ} (hp : 1-ε ≤ μ.real cap) (hc : ∀ a, cap ⊆ (C a).enclosure)
    {Track Offer : Type*}
    (member : Track → Fin N) (clock : Track → Bool) (index : Track → ℕ)
    (winner : ∀ k, Fin (M (member k))) (offers : Offer → Ticket M)
    (Q : ∀ ω ∈ cap, ∀ k, WindowMargins (C (member k)) ω (clock k) (index k) (winner k))
    (T : ∀ ω ∈ cap, ∀ k, TicketReferenceMargins C ω (offers k)) :
    ∃ good : Set Ω, MeasurableSet good ∧ good ⊆ cap ∧
      1-min 1 (ε+∑ a, ∑ c, CountableScopeRepair.rowPrice ((C a).allowance c)
        ((C a).rowBound c^2*(H:ℝ))) ≤ μ.real good ∧
      ∀ ω ∈ good, (∀ a, (C a).Tube ω) ∧
        (∀ hω : ω ∈ cap, ∀ k, ∃ t ∈ Icc (Q ω hω k).lower (Q ω hω k).upper,
          (E.observed.records H ω (member k) (clock k)).val.val (index k)=(t,Sum.inl (winner k))) ∧
        ∀ k, (offers k).Marks (nativeHistories E.observed H ω) := by
  obtain ⟨good,hgm,hgc,hp',ht⟩ := finite_native_common (fun _ : Fin N ↦ E) id H C cap hm hp hc
  refine ⟨good,hgm,hgc,hp',?_⟩
  intro ω hω
  have ht' : ∀ a, (C a).Tube ω := fun a ↦ (ht ω hω a).2.1
  exact ⟨ht',fun hcap k ↦ (Q ω hcap k).mark (ht' _),
    fun k ↦ ((T ω (hgc hω) k).native ht').marks⟩

end
end MindFormal.A617Transaction
