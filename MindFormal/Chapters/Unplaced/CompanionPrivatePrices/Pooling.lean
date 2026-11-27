import MindTag
import MindFormal.Run.CompanionPrivatePrices.Pooling

set_option linter.style.header false
set_option synthInstance.maxSize 256

namespace MindFormal.CompanionPrivatePrices
noncomputable section
open MeasureTheory ProbabilityTheory Set GroupsWorld A617Market
open scoped NNReal BigOperators

variable {Ω Θ J : Type*} [mΩ : MeasurableSpace Ω] [Countable J]
  {N K : ℕ} {M n : Fin N → ℕ} {V Λ : Fin N → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}

omit [Countable J] in
/-- 18.17.1, L873. For every declared actual PM1/IM1 positive-acceptance
channel, separation of the pooled implication is exactly the law-fiber
criterion. The native count case proves pooling AND absence from every
complete premarket private input/innovation record under PM1's printed
own-clue independence and actual strictly increasing high-price response.
No decoder, favorable native seed, acquired calibration or event is assumed.
These are distribution statements; a single observed price needs separate
support and sampling premises. Measurable implementation is additional,
and no blanket measurable quotient premise is asserted. -/
@[clause "18.17" 1]
theorem result_18_17_1
    (C : AcceptedPriceChannel (Θ := Θ) (K := K) (M := M) (n := n)
      (V := V) (Λ := Λ) (hB := hB))
    {U : Type*} [Nonempty U] (target : Θ → U) :
    (Identifies C.law target ↔ ∀ θ θ', C.law θ = C.law θ' → target θ = target θ') ∧
    (∀ {Z : Type*} (record : Θ → Z),
      Identifies record target ↔ ∀ θ θ', record θ = record θ' → target θ = target θ') ∧
    (∀ (D : AcceptedPriceChannel (Θ := Fin N → Bool) (K := K) (M := M) (n := n)
      (V := V) (Λ := Λ) (hB := hB)),
      2 ≤ N → ∀ (high : Fin K) (response : ℕ → ℝ), StrictMono response →
      (∀ v, D.law v high = response (classCount v)) →
      ∀ {T : Type*} [MeasurableSpace T]
        (privateRecord : Fin N → (Fin N → Bool) → Ω → T)
        (ownLaw : Fin N → Bool → Measure T) [∀ i b, IsProbabilityMeasure (ownLaw i b)],
        (∀ i v, μ.map (privateRecord i v) = ownLaw i (v i)) →
        Identifies D.law classCount ∧
          (∀ i, ¬ ∃ decode : T → ℝ, ∀ v : Fin N → Bool,
            ∀ᵐ z ∂μ.map (privateRecord i v), decode z = response (classCount v))) ∧
    (∀ {m : ℕ}
      (D : Fin 3 → AcceptedPriceChannel (Θ := Θ) (K := K) (M := M) (n := n)
        (V := V) (Λ := Λ) (hB := hB))
      (state : Θ → Fin 3) (clue : Θ → Fin m → Fin 3),
      (∀ θ i, clue θ i ≠ state θ) →
      (∀ θ d, d ≠ state θ → ∃ i, clue θ i = d) →
      ∀ (high : Fin K) (response : ℕ → ℝ), StrictMono response →
      (∀ θ d, (D d).law θ high =
        response (m - (Finset.univ.filter (fun i ↦ clue θ i = d)).card)) →
      (∀ θ d, d ≠ state θ → (D d).law θ high < (D (state θ)).law θ high) ∧
        Identifies (fun θ d ↦ (D d).law θ) state) := by
  refine ⟨C.recovery_iff target, fun record ↦ identifies_iff record target, ?_, ?_⟩
  · intro D size high response strict actual T _ privateRecord ownLaw _ own
    exact D.pooled_private_count size high response strict actual privateRecord ownLaw own
  · intro m D state clue valid joint high response strict actual
    exact AcceptedPriceChannel.pooled_complementary_clues D state clue valid joint high response
      strict actual

omit [Countable J] in
/-- 18.17.5, L873. In the actual native two-price count channel, permutation
anonymity is derived from the measured count response and normalization.
Every owner bit is unrecoverable from that anonymous law, while the relevant
pooled count IS recoverable. Thus loss of owner identity is compatible with
pooling, conditional on the source's actual separation condition. All I--V,
original innovations, the full pool, both clocks and causal book continue;
no frozen count-to-price setting rule is substituted for their actual law. -/
@[clause "18.17" 5]
theorem result_18_17_5
    (C : AcceptedPriceChannel (Θ := Fin N → Bool) (K := 2) (M := M) (n := n)
      (V := V) (Λ := Λ) (hB := hB)) (size : 2 ≤ N)
    (response : ℕ → ℝ) (strict : StrictMono response)
    (actual : ∀ v, C.law v 1 = response (classCount v)) :
    (∀ (σ : Equiv.Perm (Fin N)) v, C.law (v ∘ σ) = C.law v) ∧
      Identifies C.law classCount ∧
      (∀ owner : Fin N, ¬ Identifies C.law (fun v ↦ v owner)) := by
  obtain ⟨anonymous, pools⟩ := C.anonymous_two_price response strict actual
  exact ⟨anonymous, pools, anonymous_owner_obstruction size C.law anonymous⟩

omit [Countable J] in
/-- 18.17.6, L873. The full PM1 activity error below 1/40 proves the actual
cue loses D7 access under display, while the retained native price-channel
gap still identifies the pooled implication. This is the printed conditional
comparison: no inference that awareness loss erases W, v or V is made.
The last universal statement identifies the exact distinction between IV's
awareness gate and V's own output gate on every physical state. Price loss
would additionally require destruction of the remaining priced-action and
returned-input separation. No empirical B/C failure cause is inferred. -/
@[clause "18.17" 6]
theorem result_18_17_6
    (plain : AcceptedPriceChannel (Θ := Θ) (K := K) (M := M) (n := n)
      (V := V) (Λ := Λ) (hB := hB))
    (shown : NativeComparison (Θ := Θ) (K := K) (M := M) (n := n)
      (V := V) (Λ := Λ) (hB := hB))
    {U : Type*} [Nonempty U] (target : Θ → U)
    (separation : ∀ θ θ', target θ ≠ target θ' →
      shown.error θ + shown.error θ' < tv (shown.referenceLaw θ) (shown.referenceLaw θ'))
    (θ : Θ) (owner : Fin N) (cue : Fin (M owner)) (ω : Ω)
    (rate allowance : ℝ) (time : rate * shown.horizon = Real.log 10)
    (small : allowance < 1 / 40)
    (plainBar : ((plain.experiment θ).observed.member owner).reads.awarenessBar = 1 / 5)
    (shownBar : ((shown.experiment θ).observed.member owner).reads.awarenessBar = 1 / 5)
    (plainError : |mindActivity ((plain.experiment θ).observed.path owner shown.horizon ω) cue -
      displayReference (2 / 5) rate shown.horizon| ≤ allowance)
    (shownError : |mindActivity ((shown.experiment θ).observed.path owner shown.horizon ω) cue -
      displayReference (3 / 20) rate shown.horizon| ≤ allowance) :
    ((((plain.experiment θ).observed.member owner).reads.awarenessBar ≤ mindActivity
      ((plain.experiment θ).observed.path owner shown.horizon ω) cue ∧
      mindActivity ((shown.experiment θ).observed.path owner shown.horizon ω) cue <
        ((shown.experiment θ).observed.member owner).reads.awarenessBar) ∧
      Identifies shown.channel.law target) ∧
    (∀ {L b : ℕ} {T Λ' : Type*} (reads : PhysicalNativeReads L b T)
      (state : PhysicalState L b T Λ') (cue : Fin L),
      mindActivity state.val cue < reads.awarenessBar → reads.outputs cue = true →
      reads.actionBar ≤ reads.output (physicalReadState cue state) →
        reads.guards true state cue < 0 ∧ 0 ≤ reads.guards false state cue) := by
  exact ⟨crowded_pooling plain shown target separation θ owner cue ω rate allowance time small
    plainBar shownBar plainError shownError, fun reads state cue below output qualifies ↦
      awareness_and_output reads state cue below output qualifies⟩

end
end MindFormal.CompanionPrivatePrices
