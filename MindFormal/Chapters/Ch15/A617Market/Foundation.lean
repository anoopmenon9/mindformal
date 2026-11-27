import MindTag
import MindFormal.Run.A617Market.Marks

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A617Market
noncomputable section
open MeasureTheory Set GroupsWorld A595Trade ItoFiltration
open scoped NNReal
local instance (priority := low) foundationSourceFintype {J : Type*} [Finite J] : Fintype J := Fintype.ofFinite J

variable {Ω J : Type*} [mΩ : MeasurableSpace Ω] [Finite J]
  {N : ℕ} {M n : Fin N → ℕ} {V Λ : Fin N → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}

/-- 18.11.1, L618. P: any finite admitted population, its finite original Brownian ground, physical entering states, both initial releases and unfinished pulses, represented finite offers, a feasible cash/inventory ledger and its nonnegative sensed delivery encoding. H: the ground is completed at time zero and right continuous, exactly as required by F4's installed native existence constructor. C: there is a native interacting continuation with its regulator; actual received inputs are the declared settlement encoding evaluated on strictly past native action records, goods and cash are conserved, nonnegative initial cash remains funded, and every real-valued paid-price record read is measurable. Quotes, mutual assents, rivals, first-act windows and affordability are computed by the native ticket rule, never supplied as winners. This constructs the joint process; it supplies no invariant distribution or positive trading frequency. -/
@[clause "18.11" 1]
theorem result_18_11_1_L618 [ℱ.IsRightContinuous]
    {B : J → ℝ≥0 → Ω → ℝ} (hB : BrownianFiltration μ ℱ B)
    (hnull : ∀ E : Set Ω, μ E=0 → MeasurableSet[ℱ 0] E)
    (member : (a : Fin N) → EquationInstance (M a) (n a) (V a) (Λ a) J)
    (admission : ∀ a, HSInstanceAdmission (member a))
    (start : (a : Fin N) → Ω → MindState (Fin (M a)) (n a) (V a) (Λ a))
    (known : ∀ a, StronglyMeasurable[ℱ 0] (start a))
    (physical : ∀ a, ∀ᵐ ω ∂μ, PhysicalMindState (start a ω))
    (release : (a : Fin N) → Ω → Bool → ℝ≥0)
    (hr : ∀ a, Measurable[ℱ 0] (release a))
    (pulse : (a : Fin N) → Ω → Fin (M a) → ℝ≥0)
    (hp : ∀ a, Measurable[ℱ 0] (pulse a))
    (offers : List (Ticket M)) (initial : Ledger N)
    (delivery : Ledger N → GroupInput (Fin N) M)
    (hn : ∀ s, 0 ≤ delivery s)
    (ho : ∀ s a i, i ∉ (member a).sensed → delivery s a i=0) :
    ∃ r : PrimitiveGroup.NativeContinuation
      (tradeGroup member admission start known physical release hr pulse hp
        offers initial delivery hn ho) hB,
      ∃ L : r.Regulator,
        (∀ t H : ℝ≥0, t ≤ H → ∀ ω,
          L.observed.input t ω=delivery (Ticket.run offers
            (fun a ↦ actionPast t (r.records H ω a false).val) initial)) ∧
        (∀ t H : ℝ≥0, ∀ ω,
          (Ticket.run offers
            (fun a ↦ actionPast t (r.records H ω a false).val) initial).holders.card=
              initial.holders.card ∧
          (∑ a, (Ticket.run offers
            (fun a ↦ actionPast t (r.records H ω a false).val) initial).cash a)=
              ∑ a, initial.cash a) ∧
        (∀ H, (∀ a, 0 ≤ initial.cash a) → ∀ ω a,
          0 ≤ (Ticket.run offers (nativeHistories L.observed H ω) initial).cash a) ∧
        (∀ H (f : List ℝ → ℝ), Measurable (fun ω ↦
          f (Ticket.paidPrices offers (nativeHistories L.observed H ω) initial))) := by
  obtain ⟨r,L,hinput,hcons⟩ := legal_native_continuation hB hnull member admission start
    known physical release hr pulse hp offers initial delivery hn ho
  exact ⟨r,L,hinput,hcons,
    fun H hf ω ↦ Ticket.run_funded _ _ _ hf,
    fun H f ↦ paidPrices_read_measurable (nativeHistories_measurable L.observed H) offers initial f⟩

end
end MindFormal.A617Market
