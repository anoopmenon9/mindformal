import MindFormal.Tools.A617Market.PrivateCount
import MindFormal.Tools.CompanionPrivatePrices.Information

set_option linter.style.header false

namespace MindFormal.CompanionPrivatePrices
noncomputable section
open A617Market MeasureTheory Set
open scoped BigOperators

/-- Complementary exclusions: there is exactly one state excluded by no
holder. Strictly increasing high-price fractions then identify that state.
No trader is handed the pooled answer. The channel law, not one sample,
supplies the three component frequencies. -/
theorem complementary_exclusions {Θ Z : Type*} {m : ℕ}
    (state : Θ → Fin 3) (excluded : Θ → Fin 3 → ℕ)
    (valid : ∀ θ d, excluded θ d ≤ m)
    (true_zero : ∀ θ, excluded θ (state θ) = 0)
    (other_positive : ∀ θ d, d ≠ state θ → 0 < excluded θ d)
    (channel : Θ → Z) (frequency : Z → Fin 3 → ℝ)
    (response : ℕ → ℝ) (strict : StrictMono response)
    (actual : ∀ θ d, frequency (channel θ) d = response (m - excluded θ d)) :
    (∀ θ d, d ≠ state θ → frequency (channel θ) d <
      frequency (channel θ) (state θ)) ∧ Identifies channel state := by
  have largest (θ : Θ) (d : Fin 3) (hd : d ≠ state θ) :
      frequency (channel θ) d < frequency (channel θ) (state θ) := by
    rw [actual, actual, true_zero, Nat.sub_zero]
    apply strict
    have := other_positive θ d hd
    have := valid θ d
    omega
  refine ⟨largest, (identifies_iff channel state).mpr ?_⟩
  intro θ θ' equal
  by_contra different
  have h := largest θ (state θ') (Ne.symm different)
  have h' := largest θ' (state θ) different
  rw [equal] at h
  linarith

/-- Anonymous owners can share exactly the same complete price channel
while its count remains recoverable. No owner identity is required for the
different task of pooling the implication. -/
theorem anonymous_count_pooling {N Z : Type*}
    (channel : (N → Bool) → Z) (summary : Z → ℝ) (count : (N → Bool) → ℕ)
    (response : ℕ → ℝ) (strict : StrictMono response)
    (actual : ∀ v, summary (channel v) = response (count v))
    (permutation : Equiv.Perm N)
    (anonymous : ∀ v, channel (v ∘ permutation) = channel v) :
    (∀ v, channel (v ∘ permutation) = channel v) ∧ Identifies channel count := by
  refine ⟨anonymous, (identifies_iff channel count).mpr ?_⟩
  intro v w equal
  apply strict.injective
  rw [← actual v, ← actual w, equal]

/-- The count channel identifies a pooled implication absent from every
individual complete premarket record, at the printed own-clue independence
condition. The record is arbitrary and may retain all inputs and innovations. -/
theorem private_count_pooling {N : ℕ} (hN : 2 ≤ N) {Z T : Type*}
    [MeasurableSpace T] (channel : (Fin N → Bool) → Z) (summary : Z → ℝ)
    (response : ℕ → ℝ) (strict : StrictMono response)
    (actual : ∀ v, summary (channel v) = response (classCount v))
    (record : Fin N → (Fin N → Bool) → Measure T)
    [∀ i v, IsProbabilityMeasure (record i v)]
    (ownLaw : Fin N → Bool → Measure T)
    [∀ i b, IsProbabilityMeasure (ownLaw i b)]
    (own : ∀ i v, record i v = ownLaw i (v i)) :
    Identifies channel classCount ∧
      (∀ i, ¬ ∃ decode : T → ℝ, ∀ v : Fin N → Bool,
        ∀ᵐ z ∂record i v, decode z = response (classCount v)) := by
  refine ⟨(identifies_iff channel classCount).mpr ?_, ?_⟩
  · intro v w equal
    apply strict.injective
    rw [← actual v, ← actual w, equal]
  · intro i
    simpa only [own i] using private_record_no_decoder hN i (ownLaw i) response strict

/-- An owner bit cannot be recovered by a wholly anonymous channel.
This says nothing against recovery of its permutation-invariant count. -/
theorem anonymous_owner_obstruction {N : ℕ} (hN : 2 ≤ N) {Z : Type*}
    (channel : (Fin N → Bool) → Z)
    (anonymous : ∀ (σ : Equiv.Perm (Fin N)) v, channel (v ∘ σ) = channel v)
    (owner : Fin N) : ¬ Identifies channel (fun v ↦ v owner) := by
  classical
  have size : 1 < Fintype.card (Fin N) := by simpa using (show 1 < N by omega)
  obtain ⟨other, different⟩ := Fintype.exists_ne_of_one_lt_card size owner
  let v : Fin N → Bool := fun i ↦ decide (i = owner)
  apply equal_channel_obstruction channel (fun v ↦ v owner)
    (anonymous (Equiv.swap owner other) v)
  simp [v, Equiv.swap_apply_left, different]

end
end MindFormal.CompanionPrivatePrices
