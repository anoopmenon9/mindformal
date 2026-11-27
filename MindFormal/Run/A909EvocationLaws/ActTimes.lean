import MindFormal.Run.A897NativeProbability.AllHorizon
set_option linter.style.header false

/-! The actual response clock on the all-horizon native record. The time
of the `k`-th emitted act is read from the compatible finite records; it is
a stopping time, and the trial history at the `k`-th choice is the history
at the preceding act. No act, label or block event is supplied. -/

namespace MindFormal.A909EvocationLaws
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld A897NativeProbability
open scoped NNReal

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
  (R : ObservedContinuation μ ℱ A N n V Λ J) (a : A)

/-- A slot at an earlier horizon is the later slot censored at that horizon. -/
theorem slot_restrict {S T : ℝ≥0} (hST : S ≤ T) (c : Bool) (k : ℕ) (ω : Ω) :
    horizonSlot R S a c k ω =
      if slotTime (horizonSlot R T a c k ω) ≤ (S : WithTop ℝ≥0)
      then horizonSlot R T a c k ω else emptyActionSlot (Fin (N a)) := by
  have he := congrArg (fun h : ClockHistories (N a) ↦ (h c).val.val k)
    (R.records_prefix hST ω a)
  simp only [cutClocks, censorHistory_val] at he
  unfold horizonSlot
  convert he using 2

theorem slotFull_empty {C : Type*} : ¬ SlotFull (emptyActionSlot C) := by
  simp [SlotFull, emptyActionSlot]

/-- A present slot is kept, unchanged, at every later horizon. -/
theorem slot_later {S T : ℝ≥0} (hST : S ≤ T) (c : Bool) (k : ℕ) (ω : Ω)
    (h : SlotFull (horizonSlot R S a c k ω)) :
    horizonSlot R S a c k ω = horizonSlot R T a c k ω ∧
      slotTime (horizonSlot R T a c k ω) ≤ (S : WithTop ℝ≥0) := by
  rw [slot_restrict R a hST] at h ⊢
  split_ifs at h ⊢ with ht
  · exact ⟨rfl, ht⟩
  · exact absurd h slotFull_empty

/-- A slot present at a later horizon with time before an earlier horizon is
already present there. -/
theorem slot_earlier {S T : ℝ≥0} (hST : S ≤ T) (c : Bool) (k : ℕ) (ω : Ω)
    (ht : slotTime (horizonSlot R T a c k ω) ≤ (S : WithTop ℝ≥0)) :
    horizonSlot R S a c k ω = horizonSlot R T a c k ω := by
  rw [slot_restrict R a hST]
  simp only [ht, ↓reduceIte]

/-- Two present readings of one slot are the same slot. -/
theorem slot_unique {S T : ℝ≥0} (c : Bool) (k : ℕ) (ω : Ω)
    (hS : SlotFull (horizonSlot R S a c k ω)) (hT : SlotFull (horizonSlot R T a c k ω)) :
    horizonSlot R S a c k ω = horizonSlot R T a c k ω :=
  (slot_later R a (le_max_left S T) c k ω hS).1.trans
    (slot_later R a (le_max_right S T) c k ω hT).1.symm

/-- The time of the `k`-th emitted act, or `⊤` when that act never occurs. -/
def actTime (k : ℕ) (ω : Ω) : WithTop ℝ≥0 :=
  ⨅ (H : ℕ) (_ : SlotFull (horizonSlot R H a false k ω)),
    slotTime (horizonSlot R H a false k ω)

theorem actTime_eq {k : ℕ} {ω : Ω} {S : ℝ≥0}
    (h : SlotFull (horizonSlot R S a false k ω)) :
    actTime R a k ω = slotTime (horizonSlot R S a false k ω) := by
  have hN : SlotFull (horizonSlot R (⌈(S : ℝ)⌉₊ : ℝ≥0) a false k ω) := by
    have hle : S ≤ (⌈(S : ℝ)⌉₊ : ℝ≥0) := by
      rw [← NNReal.coe_le_coe, NNReal.coe_natCast]
      exact Nat.le_ceil _
    rw [← (slot_later R a hle false k ω h).1]
    exact h
  apply le_antisymm
  · rw [slot_unique R a false k ω h hN]
    exact (iInf₂_le (⌈(S : ℝ)⌉₊) hN)
  · refine le_iInf₂ fun H hH ↦ ?_
    rw [slot_unique R a false k ω h hH]

theorem actTime_top {k : ℕ} {ω : Ω}
    (h : ∀ H : ℕ, ¬ SlotFull (horizonSlot R H a false k ω)) : actTime R a k ω = ⊤ := by
  unfold actTime
  simp [h]

theorem slotTime_le_horizon {k : ℕ} {ω : Ω} {S : ℝ≥0}
    (h : SlotFull (horizonSlot R S a false k ω)) :
    slotTime (horizonSlot R S a false k ω) ≤ (S : WithTop ℝ≥0) := by
  have h2 := slot_later R a (le_refl S) false k ω h
  rw [← h2.1] at h2
  exact h2.2

/-- The act has occurred by `t` exactly when its slot is present in the
record read at `t`. -/
theorem actTime_le_iff (k : ℕ) (ω : Ω) (t : ℝ≥0) :
    actTime R a k ω ≤ (t : WithTop ℝ≥0) ↔ SlotFull (horizonSlot R t a false k ω) := by
  constructor
  · intro ht
    by_cases hex : ∃ H : ℕ, SlotFull (horizonSlot R H a false k ω)
    · obtain ⟨H, hH⟩ := hex
      rw [actTime_eq R a hH] at ht
      have hl := slot_later R a (le_max_left (H : ℝ≥0) t) false k ω hH
      have hfull : SlotFull (horizonSlot R (max (H : ℝ≥0) t) a false k ω) := by
        rw [← hl.1]
        exact hH
      rw [slot_earlier R a (le_max_right (H : ℝ≥0) t) false k ω (by rw [← hl.1]; exact ht)]
      exact hfull
    · simp only [not_exists] at hex
      rw [actTime_top R a hex] at ht
      exact absurd ht (not_le.mpr (WithTop.coe_lt_top t))
  · intro h
    rw [actTime_eq R a h]
    exact slotTime_le_horizon R a h

theorem actTime_stopping (k : ℕ) : IsStoppingTime ℱ (actTime R a k) := by
  intro t
  have he : {ω | actTime R a k ω ≤ (t : WithTop ℝ≥0)} =
      {ω | SlotFull (horizonSlot R t a false k ω)} := by
    ext ω
    exact actTime_le_iff R a k ω t
  rw [he]
  exact measurableSet_slotFull (horizonSlot_measurable R t a false k)

theorem actTime_lt_top_iff (k : ℕ) (ω : Ω) :
    actTime R a k ω < ⊤ ↔ ∃ H : ℕ, SlotFull (horizonSlot R H a false k ω) := by
  constructor
  · intro h
    by_contra hn
    simp only [not_exists] at hn
    rw [actTime_top R a hn] at h
    exact lt_irrefl _ h
  · rintro ⟨H, hH⟩
    rw [actTime_eq R a hH]
    exact WithTop.coe_lt_top _

/-- Records are chronological: a later present act has a strictly later
time and every earlier act is present. -/
theorem slot_previous {S : ℝ≥0} {k : ℕ} {ω : Ω}
    (h : SlotFull (horizonSlot R S a false (k + 1) ω)) :
    SlotFull (horizonSlot R S a false k ω) ∧
      (horizonSlot R S a false k ω).1 < (horizonSlot R S a false (k + 1) ω).1 := by
  have hc := (R.records S ω a false).property
  obtain ⟨d, hd⟩ : ∃ d, (horizonSlot R S a false (k + 1) ω).2 = Sum.inl d := by
    rcases hx : (horizonSlot R S a false (k + 1) ω).2 with d | u
    · exact ⟨d, rfl⟩
    · exact absurd hx h
  obtain ⟨c, hc'⟩ := hc.2.2.1 k (k + 1) d (Nat.lt_succ_self k) hd
  refine ⟨fun hx ↦ ?_, hc.2.1 k (k + 1) c d (Nat.lt_succ_self k) hc' hd⟩
  change (horizonSlot R S a false k ω).2 = Sum.inl c at hc'
  rw [hc'] at hx
  cases hx

theorem actTime_mono (k : ℕ) (ω : Ω) : actTime R a k ω ≤ actTime R a (k + 1) ω := by
  by_cases hex : ∃ H : ℕ, SlotFull (horizonSlot R H a false (k + 1) ω)
  · obtain ⟨H, hH⟩ := hex
    obtain ⟨hk, hlt⟩ := slot_previous R a hH
    rw [actTime_eq R a hk, actTime_eq R a hH]
    exact WithTop.coe_le_coe.mpr (Real.toNNReal_le_toNNReal hlt.le)
  · simp only [not_exists] at hex
    rw [actTime_top R a hex]
    exact le_top

/-- The history at the `k`-th choice: the start for the first choice, and
otherwise the time of the preceding act. -/
def trialStart : ℕ → Ω → WithTop ℝ≥0
  | 0 => fun _ ↦ 0
  | k + 1 => actTime R a k

theorem trialStart_stopping (k : ℕ) : IsStoppingTime ℱ (trialStart R a k) := by
  cases k with
  | zero => exact isStoppingTime_const ℱ 0
  | succ k => exact actTime_stopping R a k

theorem trialStart_mono {j k : ℕ} (hjk : j ≤ k) (ω : Ω) :
    trialStart R a j ω ≤ trialStart R a k ω := by
  induction k with
  | zero => rw [Nat.le_zero.mp hjk]
  | succ k ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.mp (Nat.lt_succ_of_le hjk) with h | h
    · refine (ih (Nat.lt_succ_iff.mp h)).trans ?_
      cases k with
      | zero => exact bot_le
      | succ k => exact actTime_mono R a k ω
    · rw [h]

/-- The trial filtration: the stopped sigma-fields at successive choices. -/
def trialFiltration : Filtration ℕ mΩ where
  seq k := (trialStart_stopping (ℱ := ℱ) R a k).measurableSpace
  mono' _ _ hjk := IsStoppingTime.measurableSpace_mono _ _ (trialStart_mono R a hjk)
  le' k := (trialStart_stopping R a k).measurableSpace_le

/-- The actual correct and wrong choices, with an absent act neither. -/
abbrev correct (answer : Ω → ℕ → Fin (N a)) : ℕ → Set Ω := allNativeCorrect R a answer
abbrev wrong (answer : Ω → ℕ → Fin (N a)) : ℕ → Set Ω := allNativeWrong R a answer

theorem correct_present (answer : Ω → ℕ → Fin (N a)) {k : ℕ} {ω : Ω}
    (h : ω ∈ correct R a answer k) : actTime R a k ω < ⊤ := by
  obtain ⟨H, hH⟩ := mem_iUnion.mp h
  rw [actTime_lt_top_iff]
  refine ⟨H, fun hx ↦ ?_⟩
  change (horizonSlot R H a false k ω).2 = Sum.inl (answer ω k) at hH
  rw [hH] at hx
  cases hx

theorem wrong_present (answer : Ω → ℕ → Fin (N a)) {k : ℕ} {ω : Ω}
    (h : ω ∈ wrong R a answer k) : actTime R a k ω < ⊤ := by
  obtain ⟨i, hi, _⟩ := mem_iUnion.mp h
  exact correct_present R a (fun _ _ ↦ i) hi

/-- The `k`-th choice's correct label is known by the time of that act. -/
def AnswerKnown (answer : Ω → ℕ → Fin (N a)) : Prop :=
  ∀ k (i : Fin (N a)),
    MeasurableSet[(actTime_stopping (ℱ := ℱ) R a k).measurableSpace] {ω | answer ω k = i}

theorem answer_measurable {answer : Ω → ℕ → Fin (N a)} (h : AnswerKnown R a answer)
    (k : ℕ) :
    Measurable (fun ω ↦ answer ω k) := by
  refine measurable_to_countable' fun i ↦ ?_
  exact (actTime_stopping R a k).measurableSpace_le _ (h k i)

/-- Each actual choice outcome is determined by the history at the next
choice. -/
theorem correct_trial_measurable {answer : Ω → ℕ → Fin (N a)} (h : AnswerKnown R a answer)
    (k : ℕ) : MeasurableSet[trialFiltration R a (k + 1)] (correct R a answer k) := by
  let : MeasurableSingletonClass (Fin (N a) ⊕ Unit) := ⟨fun x ↦ by
    cases x with
    | inl i => simpa only [image_singleton] using (measurableSet_singleton i).inl_image
    | inr u => simpa only [image_singleton] using (measurableSet_singleton u).inr_image⟩
  have hτ := actTime_stopping (ℱ := ℱ) R a k
  change MeasurableSet[hτ.measurableSpace] _
  rw [IsStoppingTime.measurableSet]
  have he : ∀ t : ℝ≥0,
      correct R a answer k ∩ {ω | actTime R a k ω ≤ (t : WithTop ℝ≥0)} =
      ⋃ i : Fin (N a), ({ω | (horizonSlot R t a false k ω).2 = Sum.inl i} ∩
        ({ω | answer ω k = i} ∩ {ω | actTime R a k ω ≤ (t : WithTop ℝ≥0)})) := by
    intro t
    ext ω
    simp only [mem_inter_iff, mem_iUnion, mem_ofPred_eq]
    constructor
    · rintro ⟨hc, ht⟩
      obtain ⟨H, hH⟩ := mem_iUnion.mp hc
      change (horizonSlot R H a false k ω).2 = Sum.inl (answer ω k) at hH
      have hfH : SlotFull (horizonSlot R H a false k ω) := by
        intro hx; rw [hH] at hx; cases hx
      have hft := (actTime_le_iff R a k ω t).mp ht
      refine ⟨answer ω k, ?_, rfl, ht⟩
      rw [slot_unique R a false k ω hft hfH, hH]
    · rintro ⟨i, hi, hai, ht⟩
      refine ⟨mem_iUnion.mpr ⟨⌈(t : ℝ)⌉₊, ?_⟩, ht⟩
      have hft : SlotFull (horizonSlot R t a false k ω) := by
        intro hx; rw [hi] at hx; cases hx
      have hle : t ≤ (⌈(t : ℝ)⌉₊ : ℝ≥0) := by
        rw [← NNReal.coe_le_coe, NNReal.coe_natCast]
        exact Nat.le_ceil _
      have := (slot_later R a hle false k ω hft).1
      exact (congrArg Prod.snd this).symm.trans (hi.trans (by rw [hai]))
  refine ⟨?_, fun t ↦ ?_⟩
  · have hm : MeasurableSet[⨆ t, ℱ t] (correct R a answer k) := by
      refine MeasurableSet.iUnion fun H ↦ ?_
      have hs : Measurable[⨆ t, ℱ t] (horizonSlot R (H : ℝ≥0) a false k) :=
        (horizonSlot_measurable R (H : ℝ≥0) a false k).mono (le_iSup ℱ _) le_rfl
      have ha : Measurable[⨆ t, ℱ t] (fun ω ↦ answer ω k) :=
        @measurable_to_countable' (Fin (N a)) Ω _ _ (⨆ t, ℱ t) _
          fun i ↦ hτ.measurableSpace_le' _ (h k i)
      exact measurableSet_eq_fun (measurable_snd.comp hs) (measurable_inl.comp ha)
    exact hm
  · rw [he t]
    refine MeasurableSet.iUnion fun i ↦ MeasurableSet.inter ?_ ?_
    · exact measurableSet_eq_fun (measurable_snd.comp (horizonSlot_measurable R t a false k))
        measurable_const
    · exact (h k i).2 t

end
end MindFormal.A909EvocationLaws
