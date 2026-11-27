import MindFormal.Run.A907OutputSupport.Control
import MindFormal.Run.A897NativeProbability.LabelInstrument
import MindFormal.Run.A699Shared.CutRecords
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.unusedFintypeInType false
set_option linter.unusedSectionVars false

/-! Where the actual input first exceeds a level, the world's continuation from
the history at the last action before that time exceeds it. Every action slot
within the horizon is a stopping time, and the history at it is known there.
The world reads its randomness and the strict-past actions only. -/

namespace MindFormal.A907OutputSupport
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld Filter
open A897NativeProbability
open MathFin.ItoIntegralL2 (timeMeasure)
open scoped NNReal ENNReal BigOperators
attribute [local instance] Classical.propDecidable

section Fixed
variable {A : Type*} [Fintype A] {N : A → ℕ} {Z : Type*} [MeasurableSpace Z]

/-- The time the world's continuation from the fixed history `h` spends above `K`
for member `a`, on `(0, H']`. -/
def fixedExcess (Φ : ℝ≥0 → ((b : A) → FiniteActionHistory (Fin (N b))) → Z → GroupInput A N)
    (a : A) (K H' : ℝ≥0) (h : ActionHistories A N) (z : Z) : ℝ≥0∞ :=
  timeMeasure {s | s ∈ Ioc 0 H' ∧ (K : ℝ) < ‖Φ s (fun b ↦ actionPast s (h b).val) z a‖}

theorem fixedExcess_measurable
    {Φ : ℝ≥0 → ((b : A) → FiniteActionHistory (Fin (N b))) → Z → GroupInput A N}
    (hΦ : Measurable fun p : ℝ≥0 × (ActionHistories A N × Z) ↦
      Φ p.1 (fun b ↦ actionPast p.1 (p.2.1 b).val) p.2.2) (a : A) (K H' : ℝ≥0) :
    Measurable fun q : ActionHistories A N × Z ↦ fixedExcess Φ a K H' q.1 q.2 := by
  have hS : MeasurableSet {p : ℝ≥0 × (ActionHistories A N × Z) | p.1 ∈ Ioc 0 H' ∧
      (K : ℝ) < ‖Φ p.1 (fun b ↦ actionPast p.1 (p.2.1 b).val) p.2.2 a‖} :=
    (measurableSet_Ioc.preimage measurable_fst).inter
      (measurableSet_lt measurable_const ((measurable_pi_apply a).comp hΦ).norm)
  exact measurable_measure_prodMk_right hS

theorem fixedExcess_antitone
    (Φ : ℝ≥0 → ((b : A) → FiniteActionHistory (Fin (N b))) → Z → GroupInput A N)
    (a : A) (H' : ℝ≥0) (h : ActionHistories A N) (z : Z) :
    Antitone fun K : ℕ ↦ fixedExcess Φ a K H' h z := by
  intro K K' hK
  apply measure_mono
  intro s ⟨hs, hlt⟩
  exact ⟨hs, lt_of_le_of_lt (by exact_mod_cast hK) hlt⟩

/-- A locally bounded continuation has no excess above a large level. -/
theorem fixedExcess_eventually_zero
    (Φ : ℝ≥0 → ((b : A) → FiniteActionHistory (Fin (N b))) → Z → GroupInput A N)
    (a : A) (H' : ℝ≥0) (h : ActionHistories A N) (z : Z)
    (hb : ∃ U : ℝ, ∀ t ≤ H', ‖Φ t (fun b ↦ actionPast t (h b).val) z‖ ≤ U) :
    ∃ K : ℕ, fixedExcess Φ a K H' h z = 0 := by
  obtain ⟨U, hU⟩ := hb
  obtain ⟨K, hK⟩ := exists_nat_ge U
  refine ⟨K, ?_⟩
  apply measure_mono_null (t := ∅) _ measure_empty
  intro s ⟨hs, hlt⟩
  have := (norm_le_pi_norm (Φ s (fun b ↦ actionPast s (h b).val) z) a).trans (hU s hs.2)
  push_cast at hlt
  linarith

end Fixed

section Slots
variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
  (r : ObservedContinuation μ ℱ A N n V Λ J)

/-- The time of action slot `k` of member `b` within the horizon; one past it
when the slot is empty. -/
def slotStop (H' : ℝ≥0) (b : A) (k : ℕ) (ω : Ω) : ℝ≥0 :=
  if (horizonSlot r H' b false k ω).2 = Sum.inr () then H' + 1
  else (horizonSlot r H' b false k ω).1.toNNReal

/-- A slot at a shorter horizon is the longer horizon's slot, when its time is
within the shorter horizon, and empty otherwise. -/
theorem horizonSlot_cut {S T : ℝ≥0} (hST : S ≤ T) (b : A) (c : Bool) (k : ℕ) (ω : Ω) :
    horizonSlot r S b c k ω = if slotTime (horizonSlot r T b c k ω) ≤ (S : WithTop ℝ≥0)
      then horizonSlot r T b c k ω else emptyActionSlot (Fin (N b)) := by
  have he := congrArg (fun h : ClockHistories (N b) ↦ (h c).val.val k) (r.records_prefix hST ω b)
  change horizonSlot r S b c k ω = (censorHistory S (r.records T ω b c).val).val k at he
  rw [he, censorHistory_val]
  rfl

theorem full_slot_time_le {H' : ℝ≥0} {b : A} {k : ℕ} {ω : Ω}
    (hf : (horizonSlot r H' b false k ω).2 ≠ Sum.inr ()) :
    slotTime (horizonSlot r H' b false k ω) ≤ (H' : WithTop ℝ≥0) := by
  have h := horizonSlot_cut r (le_refl H') b false k ω
  by_contra hn
  simp only [hn, ↓reduceIte] at h
  exact hf (by rw [h]; rfl)

theorem full_slot_nonneg {H' : ℝ≥0} {b : A} {k : ℕ} {ω : Ω}
    (hf : (horizonSlot r H' b false k ω).2 ≠ Sum.inr ()) :
    0 ≤ (horizonSlot r H' b false k ω).1 := by
  obtain ⟨i, hi⟩ : ∃ i, (horizonSlot r H' b false k ω).2 = Sum.inl i := by
    cases h : (horizonSlot r H' b false k ω).2 with
    | inl i => exact ⟨i, rfl⟩
    | inr u => exact absurd h hf
  exact (r.records H' ω b false).property.1 k i hi

theorem slotStop_isStoppingTime (H' : ℝ≥0) (b : A) (k : ℕ) :
    IsStoppingTime ℱ (fun ω ↦ (slotStop r H' b k ω : WithTop ℝ≥0)) := by
  intro t
  by_cases ht : H' + 1 ≤ t
  · convert MeasurableSet.univ using 1
    ext ω
    simp only [mem_ofPred_eq, mem_univ, iff_true]
    apply WithTop.coe_le_coe.mpr
    unfold slotStop
    split_ifs with he
    · exact ht
    · have h1 := full_slot_time_le r he
      refine le_trans ?_ ht
      have h2 : (horizonSlot r H' b false k ω).1.toNNReal ≤ H' := by
        simpa only [slotTime, WithTop.coe_le_coe] using h1
      exact h2.trans (le_add_of_nonneg_right zero_le_one)
  · push Not at ht
    set S := min t H'
    have hm : MeasurableSet[ℱ t] {ω | (horizonSlot r S b false k ω).2 ≠ Sum.inr ()} := by
      have h := ((horizonSlot_measurable r S b false k).snd (measurableSet_singleton
        (Sum.inr () : Fin (N b) ⊕ Unit)))
      exact (ℱ.mono (min_le_left t H') _ h).compl
    convert hm using 1
    ext ω
    simp only [mem_ofPred_eq]
    rw [horizonSlot_cut r (min_le_right t H') b false k ω]
    unfold slotStop
    split_ifs with he hle hle
    · simp only [WithTop.coe_le_coe]
      constructor
      · intro h
        exact absurd h (not_le.mpr ht)
      · intro h
        exact absurd (by rw [he]) h
    · simp only [WithTop.coe_le_coe]
      constructor
      · intro h
        exact absurd h (not_le.mpr ht)
      · intro h
        exact absurd rfl h
    · simp only [WithTop.coe_le_coe, ne_eq, he, not_false_eq_true, iff_true]
      have := hle
      simp only [slotTime, WithTop.coe_le_coe, le_min_iff] at this
      exact this.1
    · simp only [WithTop.coe_le_coe, emptyActionSlot, ne_eq, not_true_eq_false, iff_false,
        not_le]
      simp only [slotTime, WithTop.coe_le_coe, le_min_iff, not_and_or, not_le] at hle
      rcases hle with h | h
      · exact h
      · exact absurd (full_slot_time_le r he) (by
          simp only [slotTime, WithTop.coe_le_coe, not_le]
          exact h)

/-- The action histories at a slot stop: every action at or before it. -/
def slotHist (H' : ℝ≥0) (b : A) (k : ℕ) (ω : Ω) : ActionHistories A N :=
  fun b' ↦ r.records (slotStop r H' b k ω) ω b' false

theorem slotHist_measurable [ℱ.IsRightContinuous] (H' : ℝ≥0) (b : A) (k : ℕ) :
    Measurable[(slotStop_isStoppingTime r H' b k).measurableSpace] (slotHist r H' b k) := by
  have hm := A699Shared.cut_records_measurable r (slotStop_isStoppingTime r H' b k)
  have he : Measurable (fun h : GroupClockHistories A N ↦ fun b' ↦ h b' false) :=
    Measurable.of_eval fun b' ↦ (measurable_pi_apply false).comp (measurable_pi_apply b')
  exact he.comp hm

end Slots

section Cause
variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Countable J]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)
  {Z : Type*} [MeasurableSpace Z]

/-- A uniform bound on the action-slot indices of all members within the horizon. -/
def slotCap (H' : ℝ≥0) : ℕ := Finset.univ.sup fun b ↦ nativeLabelCap E.observed H' b false

theorem full_index_lt {H' : ℝ≥0} {b : A} {k : ℕ} {ω : Ω}
    (hf : (horizonSlot E.observed H' b false k ω).2 ≠ Sum.inr ()) : k < slotCap E H' := by
  have hk : k < nativeLabelCap E.observed H' b false := by
    by_contra h
    push Not at h
    exact hf (by rw [native_label_tail E.observed H' b false ω k h]; rfl)
  exact lt_of_lt_of_le hk (Finset.le_sup (f := fun b ↦ nativeLabelCap E.observed H' b false)
    (Finset.mem_univ b))

/-- Strict-past reads agree when no action falls strictly between the cut and the read. -/
theorem actionPast_censor_gap {C : Type*} {h : FiniteActionHistory C}
    (hh : ChronologicalHistory h) {σ : ℝ≥0} {s : ℝ} (hσs : (σ : ℝ) < s)
    (hgap : ∀ k, SlotFull (h.val k) → (h.val k).1 ≤ σ ∨ s ≤ (h.val k).1) :
    actionPast s (censorHistory σ h) = actionPast s h := by
  apply Subtype.ext
  funext k
  simp only [actionPast, censorHistory_val]
  by_cases hf : SlotFull (h.val k)
  · obtain ⟨i, hi⟩ : ∃ i, (h.val k).2 = Sum.inl i := by
      cases hq : (h.val k).2 with
      | inl i => exact ⟨i, rfl⟩
      | inr u => exact absurd hq hf
    have h0 : 0 ≤ (h.val k).1 := hh.1 k i hi
    rcases hgap k hf with hle | hge
    · have hst : slotTime (h.val k) ≤ (σ : WithTop ℝ≥0) := by
        simp only [slotTime, WithTop.coe_le_coe]
        exact Real.toNNReal_le_iff_le_coe.mpr hle
      simp only [hst, ↓reduceIte]
    · have hst : ¬ slotTime (h.val k) ≤ (σ : WithTop ℝ≥0) := by
        simp only [slotTime, WithTop.coe_le_coe, not_le]
        exact (Real.lt_toNNReal_iff_coe_lt).mpr (lt_of_lt_of_le hσs hge)
      have hns : ¬ (h.val k).1 < s := not_lt.mpr hge
      simp only [hst, hns, ↓reduceIte, emptyActionSlot]
      split_ifs <;> rfl
  · have he : h.val k = emptyActionSlot C := hh.2.2.2 k (by
      by_contra hne
      exact hf (fun h' ↦ hne h'))
    simp only [he]
    split_ifs <;> rfl

/-- **The exit cause.** If the actual input of member `a` spends positive time
above `K` right after `σ`, the world's continuation from the history at the last
action at or before `σ` (or from the start, if there is none) exceeds `K`. -/
theorem exit_cause
    (Φ : ℝ≥0 → ((b : A) → FiniteActionHistory (Fin (N b))) → Z → GroupInput A N) (ζ : Ω → Z)
    (hemit : ∀ t h ω, E.receipts.emit t h ω = Φ t h (ζ ω)) (a : A)
    {H' K : ℝ≥0} {ω : Ω} {σ : ℝ≥0} (hσ : σ < H')
    (hpos : ∀ t : ℝ≥0, σ < t → t ≤ H' →
      0 < timeMeasure {s | s ∈ Ioc σ t ∧ (K : ℝ) < ‖E.observed.input s ω a‖}) :
    0 < fixedExcess Φ a K H' (fun b ↦ E.observed.records 0 ω b false) (ζ ω) ∨
      ∃ b : A, ∃ k < slotCap E H', slotStop E.observed H' b k ω ≤ σ ∧
        0 < fixedExcess Φ a K H' (slotHist E.observed H' b k ω) (ζ ω) := by
  set R := E.observed
  set M := slotCap E H'
  set Idx : Finset (A × ℕ) := Finset.univ ×ˢ Finset.range M
  let full : A × ℕ → Prop := fun p ↦ (horizonSlot R H' p.1 false p.2 ω).2 ≠ Sum.inr ()
  let time : A × ℕ → ℝ≥0 := fun p ↦ (horizonSlot R H' p.1 false p.2 ω).1.toNNReal
  have htime : ∀ p, full p → ((time p : ℝ≥0) : ℝ) = (horizonSlot R H' p.1 false p.2 ω).1 :=
    fun p hp ↦ Real.coe_toNNReal _ (full_slot_nonneg R hp)
  -- a read point before the first later action
  set Later := Idx.filter fun p ↦ full p ∧ σ < time p
  obtain ⟨t', hσt', ht'H, ht'L⟩ : ∃ t' : ℝ≥0, σ < t' ∧ t' ≤ H' ∧ ∀ p ∈ Later, t' < time p := by
    by_cases hL : Later.Nonempty
    · obtain ⟨p₀, hp₀, hmin⟩ := Later.exists_min_image time hL
      have h0 : σ < time p₀ := (Finset.mem_filter.mp hp₀).2.2
      refine ⟨min H' ((σ + time p₀) / 2), lt_min hσ ?_, min_le_left _ _, fun p hp ↦ ?_⟩
      · rw [← NNReal.coe_lt_coe] at h0 ⊢
        push_cast
        linarith
      · refine lt_of_le_of_lt (min_le_right _ _) (lt_of_lt_of_le ?_ (hmin p hp))
        rw [← NNReal.coe_lt_coe] at h0 ⊢
        push_cast
        linarith
    · exact ⟨H', hσ, le_rfl, fun p hp ↦ absurd ⟨p, hp⟩ hL⟩
  set Hσ : ActionHistories A N := fun b ↦ R.records σ ω b false
  -- on the gap the actual input is the continuation from `Hσ`
  have hgap : ∀ s : ℝ≥0, σ < s → s ≤ t' →
      R.input s ω = Φ s (fun b ↦ actionPast s (Hσ b).val) (ζ ω) := by
    intro s hs hst
    rw [E.receipts.actual, hemit]
    congr 1
    funext b
    rw [R.actionPast_horizon (Nat.le_ceil s) (hst.trans ht'H) ω b]
    have hcut := congrArg (fun h : ClockHistories (N b) ↦ (h false).val)
      (R.records_prefix (hσ.le) ω b)
    change (R.records σ ω b false).val = censorHistory σ (R.records H' ω b false).val at hcut
    change actionPast s (R.records H' ω b false).val = actionPast s (R.records σ ω b false).val
    rw [hcut, actionPast_censor_gap (R.records H' ω b false).property (by exact_mod_cast hs)]
    intro k hk
    by_cases hle : (horizonSlot R H' b false k ω).1 ≤ σ
    · exact Or.inl hle
    · right
      have hfull : full (b, k) := hk
      have hlt : σ < time (b, k) := by
        rw [← NNReal.coe_lt_coe, htime (b, k) hfull]
        exact lt_of_not_ge hle
      have hmem : (b, k) ∈ Later := Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨Finset.mem_univ b, Finset.mem_range.mpr
          (full_index_lt E hfull)⟩, hfull, hlt⟩
      have h2 := ht'L (b, k) hmem
      rw [← NNReal.coe_lt_coe, htime (b, k) hfull] at h2
      change (s : ℝ) ≤ (horizonSlot R H' b false k ω).1
      exact le_of_lt (lt_of_le_of_lt (by exact_mod_cast hst) h2)
  have hexcess : 0 < fixedExcess Φ a K H' Hσ (ζ ω) := by
    refine lt_of_lt_of_le (hpos t' hσt' ht'H) (measure_mono ?_)
    intro s ⟨hs, hK⟩
    refine ⟨⟨lt_of_le_of_lt (zero_le) hs.1, hs.2.trans ht'H⟩, ?_⟩
    rw [← hgap s hs.1 hs.2]
    exact hK
  -- the history at `σ` is the history at the last action at or before it
  set Before := Idx.filter fun p ↦ full p ∧ time p ≤ σ
  have hcongr : ∀ θ : ℝ≥0, θ ≤ H' → (∀ b j, full (b, j) →
      (time (b, j) ≤ σ ↔ time (b, j) ≤ θ)) → Hσ = fun b ↦ R.records θ ω b false := by
    intro θ hθ hiff
    funext b
    apply Subtype.ext
    have h1 := congrArg (fun h : ClockHistories (N b) ↦ (h false).val)
      (R.records_prefix hσ.le ω b)
    have h2 := congrArg (fun h : ClockHistories (N b) ↦ (h false).val)
      (R.records_prefix hθ ω b)
    change (R.records σ ω b false).val = censorHistory σ (R.records H' ω b false).val at h1
    change (R.records θ ω b false).val = censorHistory θ (R.records H' ω b false).val at h2
    change (R.records σ ω b false).val = (R.records θ ω b false).val
    rw [h1, h2]
    apply censorHistory_congr (R.records H' ω b false).property
    intro j hj
    have hf : full (b, j) := hj
    simp only [slotTime, WithTop.coe_le_coe]
    exact hiff b j hf
  by_cases hB : Before.Nonempty
  · obtain ⟨p, hp, hmax⟩ := Before.exists_max_image time hB
    obtain ⟨hpI, hpf, hpσ⟩ := Finset.mem_filter.mp hp
    have hstop : slotStop R H' p.1 p.2 ω = time p := by
      unfold slotStop
      exact ite_eq_right_iff.mpr fun h ↦ absurd h hpf
    refine Or.inr ⟨p.1, p.2, Finset.mem_range.mp (Finset.mem_product.mp hpI).2, ?_, ?_⟩
    · rw [hstop]
      exact hpσ
    · have he := hcongr (time p) (hpσ.trans hσ.le) (fun b j hf ↦ ⟨fun h ↦ hmax (b, j)
        (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ b,
          Finset.mem_range.mpr (full_index_lt E hf)⟩, hf, h⟩), fun h ↦ h.trans hpσ⟩)
      have hs : slotHist R H' p.1 p.2 ω = Hσ := by
        rw [he]
        funext b
        simp only [slotHist, hstop]
      rw [hs]
      exact hexcess
  · left
    have he := hcongr 0 (zero_le) (fun b j hf ↦ ⟨fun h ↦ absurd ⟨(b, j),
        Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ b,
          Finset.mem_range.mpr (full_index_lt E hf)⟩, hf, h⟩⟩ hB,
      fun h ↦ h.trans (zero_le)⟩)
    rw [← he]
    exact hexcess

end Cause

end
end MindFormal.A907OutputSupport
