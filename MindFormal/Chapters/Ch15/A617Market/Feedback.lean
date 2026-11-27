import MindTag
import MindFormal.Run.A617Market.Feedback

set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false
namespace MindFormal.A617Market
noncomputable section
open MeasureTheory Set GroupsWorld A595Trade ItoFiltration
open scoped NNReal
local instance (priority := low) feedbackSourceFintype {J : Type*} [Finite J] : Fintype J := Fintype.ofFinite J

variable {Ω J : Type*} [mΩ : MeasurableSpace Ω] [Finite J]
  {N : ℕ} {M n : Fin N → ℕ} {V Λ : Fin N → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}

/-- 18.11.25, L618. P: the full admitted F4 trade-and-delivery institution,
including every native quote/assent window, feasibility and strict-past
returns. H: completed right-continuous original Brownian ground and its
printed admission conditions. C: it has a native continuation whose actual
later received stream is settlement's encoding; settlement is selected by
both actual first assents and affordability/ownership. At every later full
state its III response to a changed returned packet is exactly the complete
nonlinear residual difference below. II retains its received gain and both
writers by returned_relation_writer. This is causal signed dependence, not
a claim that every packet or every writer has a universally strict sign. -/
@[clause "18.11" 25]
theorem result_18_11_25_L618 [ℱ.IsRightContinuous]
    {B : J → ℝ≥0 → Ω → ℝ} (hB : BrownianFiltration μ ℱ B)
    (hnull : ∀ U : Set Ω,μ U=0 → MeasurableSet[ℱ 0] U)
    (member : (a : Fin N) → EquationInstance (M a) (n a) (V a) (Λ a) J)
    (admission : ∀ a,HSInstanceAdmission (member a))
    (start : (a : Fin N) → Ω → MindState (Fin (M a)) (n a) (V a) (Λ a))
    (known : ∀ a,StronglyMeasurable[ℱ 0] (start a))
    (physical : ∀ a,∀ᵐ ω ∂μ,PhysicalMindState (start a ω))
    (release : (a : Fin N) → Ω → Bool → ℝ≥0)
    (hr : ∀ a,Measurable[ℱ 0] (release a))
    (pulse : (a : Fin N) → Ω → Fin (M a) → ℝ≥0)
    (hp : ∀ a,Measurable[ℱ 0] (pulse a))
    (offers : List (Ticket M)) (initial : Ledger N)
    (delivery : Ledger N → GroupInput (Fin N) M)
    (hn : ∀ s,0 ≤ delivery s)
    (ho : ∀ s a i,i ∉ (member a).sensed → delivery s a i=0) :
    ∃ r : PrimitiveGroup.NativeContinuation
      (tradeGroup member admission start known physical release hr pulse hp
        offers initial delivery hn ho) hB,
      ∃ L : r.Regulator,
        (∀ t H : ℝ≥0,t ≤ H → ∀ ω,L.observed.input t ω=delivery (Ticket.run offers
          (fun a ↦ actionPast t (r.records H ω a false).val) initial)) ∧
        (∀ H ω (o : Ticket M) s,o.Legal (nativeHistories L.observed H ω) s ↔
          o.represented=true ∧ 0 ≤ o.price ∧ o.seller.val ∈ s.holders ∧
          o.buyer.val ∉ s.holders ∧ o.price ≤ s.cash o.buyer ∧
          o.Marks (nativeHistories L.observed H ω)) ∧
        (∀ a t ω u' i k v,
          let d := (member a).drift
          let s := L.observed.path a t ω
          let u := L.observed.input t ω a
          let q := L.observed.rawMode t ω a
          assembledDrift d u' q s (.inr (.inr (.inl (i,k,v))))-
            assembledDrift d u q s (.inr (.inr (.inl (i,k,v))))=
            d.presence (mindTrace s i)*d.η k*
              (d.response (fun b ↦ assembledResidual d u s v b+(d.reward u' b-d.reward u b)) k-
                d.response (assembledResidual d u s v) k)) := by
  obtain ⟨r,L,hi,_⟩ := legal_native_continuation hB hnull member admission start known physical
    release hr pulse hp offers initial delivery hn ho
  exact ⟨r,L,hi,fun _ _ _ _ ↦ Iff.rfl,
    fun a t ω u' i k v ↦ returned_value_writer_difference (member a).drift _ u' _ _ i v k⟩

end
end MindFormal.A617Market
