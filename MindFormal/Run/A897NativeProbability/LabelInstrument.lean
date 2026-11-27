import MindFormal.Run.A897NativeProbability.RobustWords
set_option linter.style.header false

/-! A countable literal label instrument on the actual finite native
record. Its deterministic cap follows from the native refractory clock;
silence is retained. Robust timing cells map into the corresponding
label atom. Cross-world positivity is not assumed or concluded. -/

namespace MindFormal.A897NativeProbability
noncomputable section
open Set MeasureTheory GroupsWorld
open scoped NNReal

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}

def nativeLabelCap (r : ObservedContinuation μ ℱ A N n V Λ J)
    (H : ℝ≥0) (a : A) (c : Bool) : ℕ :=
  1 + ⌊(H : ℝ) / (r.member a).pause c⌋₊

def nativeLabelRead (r : ObservedContinuation μ ℱ A N n V Λ J)
    (H : ℝ≥0) (a : A) (c : Bool) (ω : Ω) :
    Fin (nativeLabelCap r H a c) → Fin (N a) ⊕ Unit :=
  fun k ↦ (horizonSlot r H a c k ω).2

/-- The omitted suffix is literally empty, rather than censored by the
instrument. The native positive pause supplies this finite count. -/
theorem native_label_tail (r : ObservedContinuation μ ℱ A N n V Λ J)
    (H : ℝ≥0) (a : A) (c : Bool) (ω : Ω) (k : ℕ)
    (hk : nativeLabelCap r H a c ≤ k) :
    horizonSlot r H a c k ω = emptyActionSlot (Fin (N a)) := by
  rw [horizonSlot, r.native_record_slot]
  cases he : (r.nativeSearch H ω a c k).event with
  | none => rfl
  | some p =>
    have he' : ((r.nativeSchedule H ω a c).search k).event = some p := he
    have hb := native_event_index_cap (r.nativeSchedule H ω a c) he'
    unfold nativeLabelCap at hk
    omega

theorem nativeLabelRead_measurable (r : ObservedContinuation μ ℱ A N n V Λ J)
    (H : ℝ≥0) (a : A) (c : Bool) : Measurable[ℱ H] (nativeLabelRead r H a c) := by
  have hm (k : Fin (nativeLabelCap r H a c)) :
      Measurable[ℱ H] (fun ω ↦ (horizonSlot r H a c k ω).2) :=
    (horizonSlot_measurable r H a c k).snd
  let : MeasurableSpace Ω := ℱ H
  exact Measurable.of_eval hm

/-- The finite instrument retains the entire label word, including its
empty suffix, while discarding real event times. -/
theorem nativeLabelRead_complete (r : ObservedContinuation μ ℱ A N n V Λ J)
    (H : ℝ≥0) (a : A) (c : Bool) (ω z : Ω) :
    nativeLabelRead r H a c ω = nativeLabelRead r H a c z ↔
      ∀ k, (horizonSlot r H a c k ω).2 = (horizonSlot r H a c k z).2 := by
  constructor
  · intro he k
    by_cases hk : k < nativeLabelCap r H a c
    · exact congrFun he ⟨k, hk⟩
    · rw [native_label_tail r H a c ω k (le_of_not_gt hk),
        native_label_tail r H a c z k (le_of_not_gt hk)]
  · intro he
    exact funext fun k ↦ he k

def paddedWord {m K M : ℕ} (word : Fin m → Fin M) (k : Fin K) : Fin M ⊕ Unit :=
  if hk : (k : ℕ) < m then Sum.inl (word ⟨k, hk⟩) else Sum.inr ()

/-- A robust timing cell is contained in its literal native label atom.
Both the nonempty and the silence cells use the same instrument. -/
theorem nativeWordCell_label_atom (r : ObservedContinuation μ ℱ A N n V Λ J)
    (H : ℝ≥0) (a : A) (c : Bool) (m : ℕ) (word : Fin m → Fin (N a))
    (L U : ℕ → ℝ) (ω : Ω) (hcell : nativeWordCell r H a c m word L U ω) :
    nativeLabelRead r H a c ω = paddedWord word := by
  funext k
  unfold nativeLabelRead paddedWord
  by_cases hk : (k : ℕ) < m
  · obtain ⟨t, _ht, he⟩ := hcell.1 k hk
    simp only [dite_eq_left hk, horizonSlot, he]
  · simp only [dite_eq_right hk, horizonSlot, hcell.2 k (le_of_not_gt hk), emptyActionSlot]

end
end MindFormal.A897NativeProbability
