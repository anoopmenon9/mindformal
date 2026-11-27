import MindFormal.Tools.AstraTrade.Sweeps
import MindFormal.Run.AstraTrade.FirstAct
set_option linter.style.header false

/-! Finite meetings and represented prices, settled from the full native
history. The public calendar is fixed independently of hidden banks. An
ineligible pair is a skipped opportunity; neither an assent nor a payment is
invented for it. Nonoverlapping windows prevent reusing an act in two offers. -/

namespace MindFormal.AstraTrade
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld
open scoped NNReal
attribute [local instance] Classical.propDecidable

structure Encounter (N P : ℕ) where
  seller : Fin N
  buyer : Fin N
  price : Fin P
  entry : ℝ≥0
  deadline : ℝ≥0

variable {Ω J : Type*} [mΩ : MeasurableSpace Ω] {N P : ℕ}
  {C n : Fin N → ℕ} {V Λ : Fin N → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
  (r : ObservedContinuation μ ℱ (Fin N) C n V Λ J)

structure Protocol (P : ℕ) where
  horizon : ℝ≥0
  price : Fin P → ℝ
  nonnegative : ∀ p, 0 ≤ price p
  accept : (a : Fin N) → Bool → Fin P → Fin (C a) → Prop
  initial : Ledger N
  cash_nonnegative : ∀ a, 0 ≤ initial.cash a
  calendar : ℕ → List (Encounter N P)
  complete : ∀ k < sweepBudget initial, ∀ s b : Fin N, s ≠ b → ∀ p,
    ∃ o ∈ calendar k, o.seller = s ∧ o.buyer = b ∧ o.price = p
  windows : ∀ k < sweepBudget initial, ∀ o ∈ calendar k,
    o.entry ≤ o.deadline ∧ o.deadline ≤ horizon
  separate : ((List.range (sweepBudget initial)).flatMap calendar).Pairwise
    (fun o p ↦ o.deadline < p.entry)

namespace Protocol
variable (Q : Protocol (C := C) P)

def ticket (ω : Ω) (o : Encounter N P) : Ticket N where
  seller := o.seller
  buyer := o.buyer
  price := Q.price o.price
  assents :=
    Accepts (r.records Q.horizon ω o.seller false).val o.entry o.deadline
      (Q.accept o.seller false o.price) ∧
    Accepts (r.records Q.horizon ω o.buyer false).val o.entry o.deadline
      (Q.accept o.buyer true o.price)

def book (ω : Ω) (k : ℕ) : List (Ticket N) := (Q.calendar k).map (Q.ticket r ω)

def state (ω : Ω) (k : ℕ) : Ledger N := route (Q.book r ω) Q.initial k

def entering (ω : Ω) (k : ℕ) (before : List (Encounter N P)) : Ledger N :=
  run (before.map (Q.ticket r ω)) (Q.state r ω k)

/-- Fixed comparison data, not a utility installed in V. Money is a ledger
coordinate. Only these finite tests are calibrated to the actual native reads. -/
structure Reference where
  cutoff : Fin N → ℝ
  nonnegative : ∀ a, 0 ≤ cutoff a
  increasing : StrictMono cutoff
  avoids : ∀ a p, cutoff a ≠ Q.price p
  covered : ∀ s b, s < b → ∃ p, cutoff s < Q.price p ∧ Q.price p < cutoff b

variable {r Q}

/-- The printed whole-route hypotheses, checked at EVERY actual entering
ledger. Comparisons concern the actual first native act, not a favorable
score at a selected time. Negative comparisons also permit actual timeouts.
Affordability is checked after all preceding payments. -/
def Certified (Q : Protocol (C := C) P) (R : Q.Reference) (ω : Ω) : Prop :=
  ∀ k < sweepBudget Q.initial, ∀ before o after,
    Q.calendar k = before ++ o :: after →
    o.seller ∈ (Q.entering r ω k before).owners →
    o.buyer ∉ (Q.entering r ω k before).owners →
    Comparison r Q.horizon ω o.seller false o.entry o.deadline
      (Q.accept o.seller false o.price) (R.cutoff o.seller < Q.price o.price) ∧
    Comparison r Q.horizon ω o.buyer false o.entry o.deadline
      (Q.accept o.buyer true o.price) (Q.price o.price < R.cutoff o.buyer) ∧
    (R.cutoff o.seller < Q.price o.price → Q.price o.price < R.cutoff o.buyer →
      Q.price o.price ≤ (Q.entering r ω k before).cash o.buyer)

private theorem improving_map {X : Type*} (f : X → Ticket N) (book : List X) (s : Ledger N)
    (h : ∀ before o after, book = before ++ o :: after →
      (f o).Executes (run (before.map f) s) → (f o).seller < (f o).buyer) :
    Improving (book.map f) s := by
  induction book generalizing s with
  | nil => trivial
  | cons o os ih =>
    refine ⟨h [] o os rfl, ih (f o |>.settle s) ?_⟩
    intro before p after he
    exact h (o :: before) p after (by simp only [he, List.cons_append])

theorem Certified.improving {Q : Protocol (C := C) P} {R : Q.Reference} {ω : Ω}
    (hc : Q.Certified (r := r) R ω) {k : ℕ} (hk : k < sweepBudget Q.initial) :
    Improving (Q.book r ω k) (Q.state r ω k) := by
  apply improving_map
  intro before o after he hx
  have hcert := hc k hk before o after he hx.1.1 hx.1.2.1
  have hs := (hcert.1.implements r).mp hx.2.1
  have hb := (hcert.2.1.implements r).mp hx.2.2
  exact R.increasing.lt_iff_lt.mp (hs.trans hb)

theorem Certified.coverage {Q : Protocol (C := C) P} {R : Q.Reference} {ω : Ω}
    (hc : Q.Certified (r := r) R ω) {k : ℕ} (hk : k < sweepBudget Q.initial) :
    QuietCoverage (Q.book r ω k) (Q.state r ω k) := by
  intro s hs b hb hsb heq
  obtain ⟨p, hps, hpb⟩ := R.covered s b hsb
  obtain ⟨o, ho, hos, hob, hop⟩ := Q.complete k hk s b (ne_of_lt hsb) p
  obtain ⟨before, after, he⟩ := List.mem_iff_append.mp ho
  have hquiet := (run_quiet (hc.improving hk) heq).2
  have hpre : Q.entering r ω k before = Q.state r ω k := by
    apply run_idle
    intro t ht
    apply hquiet t
    rw [book, he, List.map_append]
    exact List.mem_append_left _ ht
  have hcs : o.seller ∈ (Q.entering r ω k before).owners := by simpa [hpre, hos] using hs
  have hcb : o.buyer ∉ (Q.entering r ω k before).owners := by simpa [hpre, hob] using hb
  have hcert := hc k hk before o after he hcs hcb
  have hps' : R.cutoff o.seller < Q.price o.price := by simpa [hos, hop] using hps
  have hpb' : Q.price o.price < R.cutoff o.buyer := by simpa [hob, hop] using hpb
  refine ⟨Q.ticket r ω o, List.mem_map.mpr ⟨o, ho, rfl⟩, hos, hob, ?_⟩
  refine ⟨⟨?_, ?_, Q.nonnegative _, ?_⟩,
    (hcert.1.implements r).mpr hps', (hcert.2.1.implements r).mpr hpb'⟩
  · simpa only [ticket, hos] using hs
  · simpa only [ticket, hob] using hb
  · simpa only [ticket, hpre] using hcert.2.2 hps' hpb'

theorem Certified.holders {Q : Protocol (C := C) P} {R : Q.Reference} {ω : Ω}
    (hc : Q.Certified (r := r) R ω) :
    ∀ a, a ∈ (Q.state r ω (sweepBudget Q.initial)).owners ↔
      N - Q.initial.owners.card ≤ a.val := by
  have ht := complete_sweeps (Q.book r ω) Q.initial
    (fun _ hk ↦ hc.improving hk) (fun _ hk ↦ hc.coverage hk)
  intro a
  have hh := top_membership ht a
  simpa only [state, route_card] using hh

theorem conservation (Q : Protocol (C := C) P) (ω : Ω) (k : ℕ) :
    (Q.state r ω k).owners.card = Q.initial.owners.card ∧
    (∑ a, (Q.state r ω k).cash a) = ∑ a, Q.initial.cash a ∧
    ∀ a, 0 ≤ (Q.state r ω k).cash a :=
  ⟨route_card _ _ _, route_cash _ _ _, route_funded _ _ Q.cash_nonnegative _⟩

end Protocol
end
end MindFormal.AstraTrade
