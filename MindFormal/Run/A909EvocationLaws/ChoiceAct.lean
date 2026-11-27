import MindFormal.Run.A909EvocationLaws.ChoiceTube
set_option linter.style.header false
set_option linter.style.longLine false

/-! The `k`-th act from the corridor: the carried release, the read margins
on the reference and the actual first-hit rule give the correct label in the
window; with the conditional prices this is the one-step conditional chance
at every unresolved history of the `k`-th choice. -/

namespace MindFormal.A909EvocationLaws
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld ItoFiltration Filter
open CountableContinuationRepair A897NativeProbability A881NativeLaw CountableScopeRepair
open scoped NNReal ENNReal BigOperators Topology
attribute [local instance] Classical.propDecidable

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Fintype J]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  {E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB} {a : A}
  {answer : Ω → ℕ → Fin (N a)} {k : ℕ}

omit [Fintype J] in
/-- The carried release of the `k`-th search: one pause after the preceding
act (or the start for the first choice), never before the entering release. -/
theorem release_window {ω : Ω} (hact : trialStart E.observed a k ω < ⊤) {Hn : ℝ≥0}
    (hHn : startAt E a k ω ≤ Hn) :
    (startAt E a k ω : ℝ) + (if k = 0 then 0 else (E.observed.member a).pause false) ≤
        E.observed.nativeRelease Hn ω a false k ∧
      E.observed.nativeRelease Hn ω a false k =
        max ((startAt E a k ω : ℝ) + (if k = 0 then 0 else (E.observed.member a).pause false))
          ((E.observed.release a ω false : ℝ≥0) : ℝ) := by
  have h0 := trialStart_eq E a hact
  cases k with
  | zero =>
    have hτ : startAt E a 0 ω = 0 := by
      have : trialStart E.observed a 0 ω = 0 := rfl
      rw [this] at h0
      exact (WithTop.coe_eq_zero.mp h0.symm)
    have hr0 := (E.observed.nativeSchedule Hn ω a false).initial_release
    unfold ObservedContinuation.nativeRelease
    rw [hr0, hτ]
    simp only [NNReal.coe_zero, ↓reduceIte, add_zero]
    exact ⟨le_max_left _ _, by trivial⟩
  | succ k =>
    have hτk : actTime E.observed a k ω = (startAt E a (k + 1) ω : WithTop ℝ≥0) := h0
    have hfull : SlotFull (horizonSlot E.observed Hn a false k ω) :=
      (actTime_le_iff E.observed a k ω Hn).mp (by rw [hτk]; exact_mod_cast hHn)
    have htime := actTime_eq E.observed a hfull
    rw [hτk] at htime
    have hslot := E.observed.native_record_slot Hn ω a false k
    have hev : ((E.observed.nativeSchedule Hn ω a false).search k).event =
        (E.observed.nativeSearch Hn ω a false k).event := rfl
    cases he : (E.observed.nativeSearch Hn ω a false k).event with
    | none =>
      rw [he] at hslot
      exact absurd (show SlotFull ((E.observed.records Hn ω a false).val.val k) from hfull)
        (by rw [hslot]; exact slotFull_empty)
    | some p =>
      rw [he] at hslot hev
      have hnext := (E.observed.nativeSchedule Hn ω a false).next_release k p.1 p.2 hev
      have hnn : 0 ≤ p.1 := by
        have hc := (E.observed.records Hn ω a false).property.1 k p.2
          (by rw [hslot])
        rwa [hslot] at hc
      have hτp : (startAt E a (k + 1) ω : ℝ) = p.1 := by
        have : horizonSlot E.observed Hn a false k ω = (p.1, Sum.inl p.2) := hslot
        rw [this] at htime
        have ht := WithTop.coe_injective htime
        rw [ht, Real.coe_toNNReal _ hnn]
      unfold ObservedContinuation.nativeRelease
      rw [hnext, ← hτp]
      simp only [Nat.add_one_ne_zero, ↓reduceIte]
      exact ⟨le_max_left _ _, by trivial⟩

/-- The certified window derives the correct `k`-th act. -/
theorem ChoiceCertificate.act (Z : ChoiceCertificate E a answer k) {ω : Ω}
    (he : ω ∈ Z.enclosure) (hact : trialStart E.observed a k ω < ⊤)
    (hquiet : ∀ c, ω ∉ excursion Z c) (hrep : ∀ H : ℕ, NativeRep E a (H : ℝ≥0) ω) :
    ω ∈ correct E.observed a answer k := by
  set τ₀ := startAt E a k ω with hτ₀
  let Hn : ℕ := ⌈(τ₀ : ℝ) + Z.h⌉₊
  have hHn : (τ₀ : ℝ) + Z.h ≤ Hn := Nat.le_ceil _
  have htube := Z.tube he hact hquiet Hn hHn (hrep Hn)
  have hHnR : ((Hn : ℝ≥0) : ℝ) = (Hn : ℝ) := NNReal.coe_natCast Hn
  have hτH : τ₀ ≤ (Hn : ℝ≥0) := by
    rw [← NNReal.coe_le_coe, hHnR]; linarith [Z.h.coe_nonneg]
  obtain ⟨hrel, hreleq⟩ := release_window (E := E) (a := a) hact hτH
  have hErr : corridorError Z.h Z.d0 ‖Z.budget‖ Z.L Z.Δ = Z.error := rfl
  have herr : 0 ≤ Z.error := by
    unfold ChoiceCertificate.error corridorError
    have := Z.d0_nonneg; have := Z.Δ_nonneg
    positivity
  -- reads at actual times inside the window
  have hwin (t : ℝ) (ht0 : (τ₀ : ℝ) ≤ t) (ht1 : t ≤ τ₀ + Z.h) :
      ∃ s : HorizonTime Z.h, (s : ℝ) = t - τ₀ ∧
        (∀ i, |E.observed.nativeGuard (Hn : ℝ≥0) ω a false t i -
          (E.observed.member a).reads.guards false
            (physicalRetract (Z.path ω ⟨s, s.property.1⟩)) i| ≤ Z.guardL i * Z.error) ∧
        (∀ i, |E.observed.nativeScore (Hn : ℝ≥0) ω a false t i -
          (E.observed.member a).reads.scores false
            (physicalRetract (Z.path ω ⟨s, s.property.1⟩)) i| ≤ Z.scoreL i * Z.error) := by
    have hs0 : 0 ≤ t - τ₀ := by linarith
    have hs1 : t - τ₀ ≤ Z.h := by linarith
    refine ⟨⟨t - τ₀, hs0, hs1⟩, rfl, ?_, ?_⟩
    all_goals
      have htH : t ∈ Icc 0 ((Hn : ℝ≥0) : ℝ) :=
        ⟨le_trans τ₀.coe_nonneg ht0, by rw [hHnR]; linarith⟩
      have hpt : t.toNNReal = τ₀ + ⟨t - τ₀, hs0⟩ := by
        ext
        rw [Real.coe_toNNReal _ htH.1]
        change t = τ₀ + (t - τ₀)
        ring
      have hcl := htube ⟨t - τ₀, hs0, hs1⟩
      intro i
    · rw [CorridorControl.native_guard_at (E := E) (a := a) (H := (Hn : ℝ≥0)) false htH, hpt]
      exact (Z.readGuard ω he ⟨t - τ₀, hs0, hs1⟩ _ hcl i).trans
        (mul_le_mul_of_nonneg_left hcl (Z.guardL_nonneg i))
    · rw [CorridorControl.native_score_at (E := E) (a := a) (H := (Hn : ℝ≥0)) false htH, hpt]
      exact (Z.readScore ω he ⟨t - τ₀, hs0, hs1⟩ _ hcl i).trans
        (mul_le_mul_of_nonneg_left hcl (Z.scoreL_nonneg i))
  have hrace : E.observed.RaceMargin (Hn : ℝ≥0) ω a false k (answer ω k)
      (τ₀ + Z.lower) (τ₀ + Z.upper) := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [hreleq]
      refine max_le ?_ (Z.entering ω he)
      by_cases hk : k = 0
      · simp only [hk, ↓reduceIte, add_zero]
        have : startAt E a 0 ω = τ₀ := by rw [hτ₀, hk]
        rw [this]
        linarith [Z.lower_nonneg, Z.lower_upper, Z.entering ω he]
      · simp only [hk, ↓reduceIte]
        linarith [Z.pause_le hk]
    · rw [hHnR]; linarith [Z.upper_le]
    · intro t hrt htl j
      have ht0 : (τ₀ : ℝ) ≤ t := by
        have : (τ₀ : ℝ) ≤ τ₀ + (if k = 0 then 0 else (E.observed.member a).pause false) := by
          split_ifs
          · simp
          · linarith [(E.observed.pause_positive a false).le]
        linarith
      obtain ⟨s, hs, hg, -⟩ := hwin t ht0 (by linarith [Z.lower_upper, Z.upper_le])
      have hq := Z.quiet ω he s (by rw [hs]; linarith) (by rw [hs]; linarith) j
      rw [hErr] at hq
      have hgj := (abs_le.mp (hg j)).2
      linarith
    · obtain ⟨s, hs, hg, -⟩ := hwin (τ₀ + Z.upper) (by linarith [Z.lower_nonneg, Z.lower_upper])
        (by linarith [Z.upper_le])
      have hq := Z.qualifies ω he s (by rw [hs]; ring)
      rw [hErr] at hq
      have hgw := (abs_le.mp (hg (answer ω k))).1
      linarith
    · intro t ht j hj hgt
      obtain ⟨s, hs, hg, hsc⟩ := hwin t (by linarith [ht.1, Z.lower_nonneg])
        (by linarith [ht.2, Z.upper_le])
      have hgj := abs_le.mp (hg j)
      have hgw := abs_le.mp (hg (answer ω k))
      have hsj := abs_le.mp (hsc j)
      have hsw := abs_le.mp (hsc (answer ω k))
      obtain ⟨h1, h2⟩ := Z.rivals ω he s (by rw [hs]; linarith [ht.1])
        (by rw [hs]; linarith [ht.2]) j hj (by rw [hErr]; linarith [hgj.2])
      rw [hErr] at h1 h2
      constructor
      · linarith [hgw.1]
      · nlinarith [hsj.1, hsj.2, hsw.1, hsw.2]
  obtain ⟨t, -, hslot⟩ := hrace.native_mark
  refine mem_iUnion.mpr ⟨Hn, ?_⟩
  change (horizonSlot E.observed (Hn : ℝ≥0) a false k ω).2 = Sum.inl (answer ω k)
  unfold horizonSlot
  rw [hslot]

/-- **The one-step conditional chance at every unresolved history of the
`k`-th choice.** The conditional enclosure allowance and the conditional
innovation prices are the whole bill; the native act and its chance are
derived. -/
theorem ChoiceCertificate.step (Z : ChoiceCertificate E a answer k) {S : Set Ω}
    (hS : MeasurableSet[trialFiltration E.observed a k] S)
    (hsub : S ⊆ (criterionFinished (correct E.observed a answer) 32 k)ᶜ ∩
      {ω | trialStart E.observed a k ω < ⊤}) :
    (1 - Z.failure) * μ.real S ≤ μ.real (S ∩ correct E.observed a answer k) := by
  have hmass := Z.enclosure_mass S hS hsub
  have hact : S ⊆ {ω | trialStart E.observed a k ω < ⊤} := hsub.trans inter_subset_right
  let G : Set Ω := {ω | ∀ H : ℕ, NativeRep E a (H : ℝ≥0) ω}
  have hG : μ Gᶜ = 0 := ae_iff.mp (nativeRep_ae E a)
  have hcover : S ∩ Z.enclosure ⊆ (S ∩ correct E.observed a answer k ∪
      ⋃ c, S ∩ Z.enclosure ∩ excursion Z c) ∪ Gᶜ := by
    intro ω hω
    by_cases hg : ω ∈ G
    · by_cases hq : ∀ c, ω ∉ excursion Z c
      · exact Or.inl (Or.inl ⟨hω.1, Z.act hω.2 (hact hω.1) hq hg⟩)
      · push Not at hq
        obtain ⟨c, hc⟩ := hq
        exact Or.inl (Or.inr (mem_iUnion.mpr ⟨c, hω, hc⟩))
    · exact Or.inr hg
  have h1 : μ.real (S ∩ Z.enclosure) ≤ μ.real (S ∩ correct E.observed a answer k) +
      ∑ c, μ.real (S ∩ Z.enclosure ∩ excursion Z c) := by
    refine (measureReal_mono hcover).trans ?_
    refine (measureReal_union_le _ _).trans ?_
    have hz : μ.real Gᶜ = 0 := by rw [measureReal_def, hG, ENNReal.toReal_zero]
    rw [hz, add_zero]
    exact (measureReal_union_le _ _).trans (add_le_add le_rfl (measureReal_iUnion_fintype_le _))
  have h2 : ∑ c, μ.real (S ∩ Z.enclosure ∩ excursion Z c) ≤
      windowPrice Z.budget Z.rowBound Z.h * μ.real S := by
    unfold windowPrice
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun c _ ↦ excursion_price Z c hS hact
  have hS0 : 0 ≤ μ.real S := measureReal_nonneg
  unfold ChoiceCertificate.failure
  rcases le_total 1 (Z.ε + windowPrice Z.budget Z.rowBound Z.h) with hm | hm
  · rw [min_eq_left hm, sub_self, zero_mul]
    exact measureReal_nonneg
  · rw [min_eq_right hm]
    nlinarith

end
end MindFormal.A909EvocationLaws
