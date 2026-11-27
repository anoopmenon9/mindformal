import MindFormal.Run.A761WidthSharpness.Records
import MindFormal.Run.A897NativeProbability.AllHorizon
set_option linter.style.header false

/-! A finite family of deterministic score panels forces the complete
carried native word and terminal silence. The induction uses the actual
hit plus pause, rather than a nominal release. This is a deterministic
consumer for the value-support construction, not a probability premise. -/

namespace MindFormal.A897NativeProbability
noncomputable section
open Set MeasureTheory GroupsWorld A761WidthSharpness
open scoped NNReal

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}

def panelEntry (release pause : ℝ) (L : ℕ → ℝ) (k : ℕ) : ℝ :=
  if k = 0 then release else L (k - 1) + pause

def nativeWordCell (r : ObservedContinuation μ ℱ A N n V Λ J)
    (H : ℝ≥0) (a : A) (c : Bool) (m : ℕ) (word : Fin m → Fin (N a))
    (L U : ℕ → ℝ) (ω : Ω) : Prop :=
  (∀ (k : ℕ) (hk : k < m), ∃ t ∈ Icc (L k) (U k),
    (r.records H ω a c).val.val k = (t, Sum.inl (word ⟨k, hk⟩))) ∧
  ∀ k, m ≤ k → (r.records H ω a c).val.val k = emptyActionSlot (Fin (N a))

/-- Score panels are statements about the continuing path. They neither
specify event times nor suppress the other native clock or any writer.
The terminal panel also covers the empty word, giving literal silence. -/
theorem native_word_of_panels (r : ObservedContinuation μ ℱ A N n V Λ J)
    (H : ℝ≥0) (ω : Ω) (a : A) (c : Bool) (m : ℕ)
    (word : Fin m → Fin (N a)) (L U : ℕ → ℝ)
    (hfirst : ∀ k < m, k = 0 → (r.release a ω c : ℝ) ≤ U k)
    (hnext : ∀ k < m, 0 < k → U (k - 1) + (r.member a).pause c ≤ U k)
    (hH : ∀ k < m, U k ≤ H)
    (hquiet : ∀ k < m, ∀ t,
      panelEntry (r.release a ω c) ((r.member a).pause c) L k ≤ t → t < L k →
      ∀ j, r.nativeGuard H ω a c t j < 0)
    (hqual : ∀ (k : ℕ) (hk : k < m),
      0 ≤ r.nativeGuard H ω a c (U k) (word ⟨k, hk⟩))
    (hrivals : ∀ (k : ℕ) (hk : k < m), ∀ t ∈ Icc (L k) (U k),
      ∀ j, j ≠ word ⟨k, hk⟩ →
      r.nativeGuard H ω a c t j < 0)
    (hterminal : ∀ t ∈ Icc
      (panelEntry (r.release a ω c) ((r.member a).pause c) L m) (H : ℝ),
      ∀ j, r.nativeGuard H ω a c t j < 0) :
    nativeWordCell r H a c m word L U ω := by
  have hit : ∀ (k : ℕ) (hk : k < m), ∃ t ∈ Icc (L k) (U k),
      (r.nativeSearch H ω a c k).event = some (t, word ⟨k, hk⟩) := by
    intro k
    induction k with
    | zero =>
      intro hk
      apply native_first_certificate (r.nativeSearch H ω a c 0) (word ⟨0, hk⟩)
        (by rw [nativeRelease_zero r]; exact hfirst 0 hk rfl) (hH 0 hk)
      · intro t ht hLt
        apply hquiet 0 hk t
        · simpa only [panelEntry, ite_true, nativeRelease_zero r] using ht
        · exact hLt
      · exact hqual 0 hk
      · intro t ht j hj hq
        exact False.elim ((not_lt_of_ge hq) (hrivals 0 hk t ht j hj))
    | succ k ih =>
      intro hk
      obtain ⟨s, hs, he⟩ := ih (by omega)
      have hrel := nativeRelease_next r he
      have hu : r.nativeRelease H ω a c (k + 1) ≤ U (k + 1) := by
        rw [hrel]
        have hn := hnext (k + 1) hk (by omega)
        simp only [Nat.add_sub_cancel] at hn
        linarith only [hs.2, hn]
      apply native_first_certificate (r.nativeSearch H ω a c (k + 1)) (word ⟨k + 1, hk⟩)
        hu (hH (k + 1) hk)
      · intro t ht hLt
        apply hquiet (k + 1) hk t
        · simp only [panelEntry, Nat.add_eq_zero_iff, one_ne_zero, and_false,
            ite_false, Nat.add_sub_cancel]
          rw [hrel] at ht
          linarith only [hs.1, ht]
        · exact hLt
      · exact hqual (k + 1) hk
      · intro t ht j hj hq
        exact False.elim ((not_lt_of_ge hq) (hrivals (k + 1) hk t ht j hj))
  have hlast : (r.records H ω a c).val.val m = emptyActionSlot (Fin (N a)) := by
    apply r.native_defers
    intro t ht
    apply hterminal t ⟨?_, ht.2⟩
    cases m with
    | zero => simpa only [panelEntry, ite_true, nativeRelease_zero r] using ht.1
    | succ k =>
      obtain ⟨s, hs, he⟩ := hit k (by omega)
      rw [nativeRelease_next r he] at ht
      simp only [panelEntry, Nat.add_eq_zero_iff, one_ne_zero, and_false,
        ite_false, Nat.add_sub_cancel]
      linarith only [hs.1, ht.1]
  refine ⟨?_, slot_empty_from r hlast⟩
  intro k hk
  obtain ⟨t, ht, he⟩ := hit k hk
  exact ⟨t, ht, by rw [r.native_record_slot, he]⟩

/-- Membership in a timing cell is a measurable read of the actual
native slots. The empty word remains meaningful for an empty label type. -/
theorem nativeWordCell_measurable (r : ObservedContinuation μ ℱ A N n V Λ J)
    (H : ℝ≥0) (a : A) (c : Bool) (m : ℕ) (word : Fin m → Fin (N a))
    (L U : ℕ → ℝ) : MeasurableSet[ℱ H] {ω | nativeWordCell r H a c m word L U ω} := by
  let : MeasurableSingletonClass (Fin (N a) ⊕ Unit) := ⟨fun x ↦ by
    cases x with
    | inl i => simpa only [image_singleton] using (measurableSet_singleton i).inl_image
    | inr u => simpa only [image_singleton] using (measurableSet_singleton u).inr_image⟩
  have hslot (k : ℕ) := horizonSlot_measurable r H a c k
  have hm : MeasurableSet[ℱ H] {ω |
      (∀ (k : ℕ) (hk : k < m),
        (horizonSlot r H a c k ω).1 ∈ Icc (L k) (U k) ∧
        (horizonSlot r H a c k ω).2 = Sum.inl (word ⟨k, hk⟩)) ∧
      ∀ k, m ≤ k → horizonSlot r H a c k ω = emptyActionSlot (Fin (N a))} := by
    simp only [ofPred_and, ofPred_forall]
    refine (MeasurableSet.iInter fun k ↦ MeasurableSet.iInter fun hk ↦ ?_).inter
      (MeasurableSet.iInter fun k ↦ MeasurableSet.iInter fun _ ↦ ?_)
    · exact ((hslot k).fst measurableSet_Icc).inter
        (measurableSet_eq_fun (hslot k).snd measurable_const)
    · exact measurableSet_eq_fun (hslot k) measurable_const
  convert hm using 1
  ext ω
  simp only [mem_ofPred_eq, nativeWordCell, horizonSlot]
  constructor
  · rintro ⟨hw, hq⟩
    refine ⟨?_, hq⟩
    intro k hk
    obtain ⟨t, ht, he⟩ := hw k hk
    rw [he]
    exact ⟨ht, rfl⟩
  · rintro ⟨hw, hq⟩
    refine ⟨?_, hq⟩
    intro k hk
    exact ⟨((r.records H ω a c).val.val k).1, (hw k hk).1,
      Prod.ext rfl (hw k hk).2⟩

end
end MindFormal.A897NativeProbability
