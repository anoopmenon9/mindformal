import MindFormal.Chapters.Ch16.MarketMeasurable
import MindFormal.Run.MarkedRows
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 256

namespace MindFormal.MarketReplay
noncomputable section
open Set MeasureTheory RetainedClock
open scoped NNReal
attribute [local instance] Classical.propDecidable firstSpace finiteOptionSpace
  finiteOptionSingleton

variable {A Price M : Type*} {N : A → ℕ}
  [Finite A] [DecidableEq A] [MeasurableSpace A] [MeasurableSingletonClass A]
  [Finite Price] [MeasurableSpace Price] [MeasurableSingletonClass Price]
  [MeasurableSpace M]

omit [Finite A] [DecidableEq A] [MeasurableSpace A] [MeasurableSingletonClass A]
  [MeasurableSpace Price] [MeasurableSingletonClass Price] in
/-- A fixed offer's paid-price test is measurable on the actual entering
ledger and finite native records, with no independent acceptance flags. -/
theorem paidPrice_measurable (price : Price → ℝ)
    (accept : (a : A) → Fin (N a) → Bool) (offer : Bilateral.Offer A Price) :
    Measurable (fun p : Bilateral.Ledger A ×
      ((a : A) → FiniteActionHistory (Fin (N a))) ↦
      Bilateral.paidPrice price offer p.1 accept p.2) := by
  have ha a : Measurable (fun p : Bilateral.Ledger A ×
      ((a : A) → FiniteActionHistory (Fin (N a))) ↦
      Bilateral.firstAccepts (accept a) (p.2 a)) := by
    have hs : Measurable (fun p : Bilateral.Ledger A ×
        ((a : A) → FiniteActionHistory (Fin (N a))) ↦ ((p.2 a).val 0).2) :=
      ((measurable_pi_apply 0).comp (measurable_subtype_coe.comp
        ((measurable_pi_apply a).comp measurable_snd))).snd
    convert (measurable_of_countable (fun c : Fin (N a) ⊕ Unit ↦
      Sum.elim (accept a) (fun _ ↦ false) c)).comp hs using 1
    funext p
    cases hs' : ((p.2 a).val 0).2 <;> simp [Bilateral.firstAccepts, hs']
  have he : MeasurableSet {p : Bilateral.Ledger A ×
      ((a : A) → FiniteActionHistory (Fin (N a))) |
      Bilateral.Executes price offer p.1 accept p.2} :=
    (measurableSet_eq_fun (ha offer.1) measurable_const).inter
      ((measurableSet_eq_fun (ha offer.2.1) measurable_const).inter
        ((measurableSet_le measurable_const
          ((measurable_pi_apply offer.1).comp measurable_fst.fst)).inter
          (measurableSet_le measurable_const
            ((measurable_pi_apply offer.2.1).comp measurable_fst.snd))))
  exact measurable_const.ite he measurable_const

/-- The market's paid mark: an offered phase reads the actual bilateral
price; every idle phase has no mark. Refusals, absent acts and infeasible
offers are already absence in the existing paid-price read. -/
def paidMark (price : Price → ℝ) (accept : (a : A) → Fin (N a) → Bool)
    (m : Memory M A N Price)
    (h : (a : A) → FiniteActionHistory (Fin (N a))) : Option Price :=
  match m.2.2.1 with
  | .inl offer => Bilateral.paidPrice price offer m.2.1 accept h
  | .inr _ => none

omit [DecidableEq A] in
/-- The paid mark is jointly measurable in full memory and native records. -/
theorem paidMark_measurable (price : Price → ℝ)
    (accept : (a : A) → Fin (N a) → Bool) : Measurable (fun p :
      Memory M A N Price × ((a : A) → FiniteActionHistory (Fin (N a))) ↦
      paidMark price accept p.1 p.2) := by
  have hf : Measurable (fun p : (Memory M A N Price ×
      ((a : A) → FiniteActionHistory (Fin (N a)))) × Option (Bilateral.Offer A Price) ↦
      match p.2 with
      | none => none
      | some offer => Bilateral.paidPrice price offer p.1.1.2.1 accept p.1.2) := by
    apply measurable_from_prod_countable_left
    intro q
    cases q with
    | none => exact measurable_const
    | some offer =>
      exact (paidPrice_measurable price accept offer).comp
        (measurable_fst.snd.fst.prodMk measurable_snd)
  have hx : Measurable (fun p : Memory M A N Price ×
      ((a : A) → FiniteActionHistory (Fin (N a))) ↦ (p, planOffer p.1.2.2.1)) :=
    measurable_id.prodMk (planOffer_measurable.comp measurable_fst.snd.snd.fst)
  convert hf.comp hx using 1
  funext p
  cases hp : p.1.2.2.1 <;> simp [paidMark, planOffer, hp]

omit [Finite A] [DecidableEq A] [MeasurableSpace A] [MeasurableSingletonClass A] [Finite Price]
  [MeasurableSpace Price] [MeasurableSingletonClass Price] [MeasurableSpace M] in
/-- Idle steps carry no paid-price mark. -/
theorem paidMark_idle (price : Price → ℝ) (accept : (a : A) → Fin (N a) → Bool)
    (m : Memory M A N Price) (h) {t : ℝ≥0} (hi : m.2.2.1 = .inr t) :
    paidMark price accept m h = none := by simp [paidMark, hi]

end
end MindFormal.MarketReplay

namespace MindFormal.MarkedMass
noncomputable section
open scoped BigOperators
variable {Price : Type*} [Fintype Price] [DecidableEq Price]

omit [DecidableEq Price] in
/-- With an optional paid price, accepted mass is precisely the sum of
the present-price masses; the absent mark contributes zero. -/
theorem option_accepted (M : MarkedMass (Option Price)) :
    M.accepted Option.isSome = ∑ p, M.mass (some p) := by
  simp [accepted]

/-- The price distribution on the grid is the normalized paid-price mass. -/
theorem option_price_some (M : MarkedMass (Option Price)) (p : Price) :
    M.price Option.isSome id (some p) = M.mass (some p) / ∑ q, M.mass (some q) := by
  simp [price, option_accepted, Fintype.sum_option]

/-- No accepted probability is assigned to the absent mark. -/
theorem option_price_none (M : MarkedMass (Option Price)) :
    M.price Option.isSome id none = 0 := by
  simp [price, Fintype.sum_option]

/-- The single-price accepted flag selects exactly its joint mass. -/
theorem option_mass_eq_accepted (M : MarkedMass (Option Price)) (p : Price) :
    M.mass (some p) = M.accepted (fun r ↦ decide (r = some p)) := by
  simp [accepted]

/-- Positive accepted mass gives a probability on the price grid itself,
by the existing finite-mark normalization, excluding the absent marker. -/
theorem option_price_normalized (M : MarkedMass (Option Price))
    (hp : 0 < M.accepted Option.isSome) :
    (∀ p : Price, 0 ≤ M.price Option.isSome id (some p)) ∧
      (∑ p : Price, M.price Option.isSome id (some p)) = 1 := by
  have h := M.accepted_price_normalized Option.isSome id hp
  refine ⟨fun p ↦ h.1 (some p), ?_⟩
  simpa only [Fintype.sum_option, option_price_none, zero_add] using h.2

end
end MindFormal.MarkedMass
