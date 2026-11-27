import MindFormal.Run.CompanionPrivatePrices.FiniteComparison
import MindFormal.Tools.CompanionPrivatePrices.PrivatePooling
import MindFormal.Run.A617Market.Display

set_option linter.style.header false
set_option synthInstance.maxSize 256

namespace MindFormal.CompanionPrivatePrices
noncomputable section
open MeasureTheory ProbabilityTheory Set GroupsWorld A617Market
open scoped NNReal BigOperators

variable {Ω J : Type*} [mΩ : MeasurableSpace Ω] [Countable J]
  {N K : ℕ} {M n : Fin N → ℕ} {V Λ : Fin N → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}

namespace AcceptedPriceChannel

omit [Countable J] in
/-- IM4.3's complementary-exclusion consumer. Each visible security uses
its own actual accepted money-price law; the security label is an observable
index, never an owner/ticket label hidden in a price. The homogeneous strictly
increasing response remains the named response/separation condition. -/
theorem pooled_complementary_clues {Θ : Type*} {m : ℕ}
    (C : Fin 3 → AcceptedPriceChannel (Θ := Θ) (K := K) (M := M) (n := n)
      (V := V) (Λ := Λ) (hB := hB))
    (state : Θ → Fin 3) (clue : Θ → Fin m → Fin 3)
    (valid : ∀ θ i, clue θ i ≠ state θ)
    (joint : ∀ θ d, d ≠ state θ → ∃ i, clue θ i = d)
    (high : Fin K) (response : ℕ → ℝ) (strict : StrictMono response)
    (actual : ∀ θ d, (C d).law θ high =
      response (m - (Finset.univ.filter (fun i ↦ clue θ i = d)).card)) :
    (∀ θ d, d ≠ state θ → (C d).law θ high < (C (state θ)).law θ high) ∧
      Identifies (fun θ d ↦ (C d).law θ) state := by
  classical
  apply complementary_exclusions state
    (fun θ d ↦ (Finset.univ.filter (fun i ↦ clue θ i = d)).card)
    (fun _ _ ↦ (Finset.card_filter_le _ _).trans_eq (Fintype.card_fin m))
    (fun θ ↦ by simp [valid θ])
    (fun θ d hd ↦ by
      obtain ⟨i, hi⟩ := joint θ d hd
      exact Finset.card_pos.mpr ⟨i, by simp [hi]⟩)
    (fun θ d ↦ (C d).law θ) (fun law d ↦ law d high) response strict actual

omit [Countable J] in
/-- Native form of PM1's private-record comparison. The complete private
input/innovation instrument is retained, with its printed conditional law;
no record is replaced by an isolated bit. Strict response is a condition on
the actual positive-acceptance law, not a desired decoder supplied as data. -/
theorem pooled_private_count
    (C : AcceptedPriceChannel (Θ := Fin N → Bool) (K := K) (M := M) (n := n)
      (V := V) (Λ := Λ) (hB := hB)) (hN : 2 ≤ N)
    (high : Fin K) (response : ℕ → ℝ) (strict : StrictMono response)
    (actual : ∀ v, C.law v high = response (classCount v))
    {T : Type*} [MeasurableSpace T]
    (privateRecord : Fin N → (Fin N → Bool) → Ω → T)
    (ownLaw : Fin N → Bool → Measure T) [∀ i b, IsProbabilityMeasure (ownLaw i b)]
    (own : ∀ i v, μ.map (privateRecord i v) = ownLaw i (v i)) :
    Identifies C.law classCount ∧
      (∀ i, ¬ ∃ decode : T → ℝ, ∀ v : Fin N → Bool,
        ∀ᵐ z ∂μ.map (privateRecord i v), decode z = response (classCount v)) := by
  refine ⟨(C.recovery_iff classCount).mpr ?_, ?_⟩
  · intro v w equal
    apply strict.injective
    rw [← actual v, ← actual w, equal]
  · intro i
    simpa only [own i] using private_record_no_decoder hN i (ownLaw i) response strict

omit [Countable J] in
/-- A two-price count response loses owner labels while retaining the
pooled implication. Anonymity is DERIVED from the actual normalized law
and the permutation identity for count, rather than assumed to destroy it. -/
theorem anonymous_two_price
    (C : AcceptedPriceChannel (Θ := Fin N → Bool) (K := 2) (M := M) (n := n)
      (V := V) (Λ := Λ) (hB := hB))
    (response : ℕ → ℝ) (strict : StrictMono response)
    (actual : ∀ v, C.law v 1 = response (classCount v)) :
    (∀ (σ : Equiv.Perm (Fin N)) v, C.law (v ∘ σ) = C.law v) ∧
      Identifies C.law classCount := by
  refine ⟨?_, (C.recovery_iff classCount).mpr ?_⟩
  · intro σ v
    have count : classCount (v ∘ σ) = classCount v := by
      exact Equiv.sum_comp σ (fun i ↦ (v i).toNat)
    have total := (C.probability v).2
    have total' := (C.probability (v ∘ σ)).2
    simp only [Fin.sum_univ_two] at total total'
    funext k
    fin_cases k
    · change C.law (v ∘ σ) 0 = C.law v 0
      have := actual v
      have := actual (v ∘ σ)
      rw [count] at this
      linarith
    · change C.law (v ∘ σ) 1 = C.law v 1
      rw [actual, actual, count]
  · intro v w equal
    apply strict.injective
    rw [← actual v, ← actual w, equal]

end AcceptedPriceChannel

/-- D7 is an IV eligibility condition. A retained output read uses V's
own qualification and can remain qualified below the awareness bar. -/
theorem awareness_and_output {L b : ℕ} {T : Type*}
    (reads : PhysicalNativeReads L b T) {Λ' : Type*}
    (state : PhysicalState L b T Λ') (cue : Fin L)
    (below : mindActivity state.val cue < reads.awarenessBar)
    (output : reads.outputs cue = true)
    (qualifies : reads.actionBar ≤ reads.output (physicalReadState cue state)) :
    reads.guards true state cue < 0 ∧ 0 ≤ reads.guards false state cue := by
  constructor
  · change min (mindActivity state.val cue - reads.awarenessBar) _ < 0
    exact lt_of_le_of_lt (min_le_left _ _) (sub_neg.mpr below)
  · change 0 ≤ if reads.outputs cue then
      reads.output (physicalReadState cue state) - reads.actionBar else -1
    rw [output]
    exact sub_nonneg.mpr qualifies

variable {Θ : Type*}

omit [Countable J] in
/-- The source's complete activity margin proves actual D7 loss, while
the surviving accepted-price separation proves pooling. All continuous,
clock and returned-input errors remain in the two native comparisons. -/
theorem crowded_pooling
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
    (((plain.experiment θ).observed.member owner).reads.awarenessBar ≤ mindActivity
      ((plain.experiment θ).observed.path owner shown.horizon ω) cue ∧
      mindActivity ((shown.experiment θ).observed.path owner shown.horizon ω) cue <
        ((shown.experiment θ).observed.member owner).reads.awarenessBar) ∧
      Identifies shown.channel.law target := by
  obtain ⟨hp, hs⟩ := display_reference_endpoint time
  rw [hp] at plainError
  rw [hs] at shownError
  rw [plainBar, shownBar]
  exact ⟨⟨by linarith [(abs_le.mp plainError).1],
    by linarith [(abs_le.mp shownError).2]⟩, shown.pooling target separation⟩

end
end MindFormal.CompanionPrivatePrices
