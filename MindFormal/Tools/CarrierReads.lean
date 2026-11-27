import MindFormal.Tools.ContinuousLevelHit
import MindFormal.Tools.AwareSets
set_option linter.style.header false

namespace MindFormal
noncomputable section
open Set MeasureTheory
open scoped NNReal

/-- A finite carrier maximum; the empty maximum is a failed test, not
an activity assigned to an imaginary content. -/
def carrierMargin {C : Type*} (carriers : Finset C) (m : C → ℝ) : WithBot ℝ :=
  carriers.sup (fun i ↦ (m i : WithBot ℝ))

theorem carrierMargin_nonneg {C : Type*} (carriers : Finset C) (m : C → ℝ) :
    (0 : WithBot ℝ) ≤ carrierMargin carriers m ↔ ∃ i ∈ carriers, 0 ≤ m i := by
  change ((0 : ℝ) : WithBot ℝ) ≤ carriers.sup _ ↔ _
  rw [Finset.le_sup_iff (WithBot.bot_lt_coe (0 : ℝ))]
  simp only [WithBot.coe_le_coe]

theorem carrierMargin_neg {C : Type*} (carriers : Finset C) (m : C → ℝ) :
    carrierMargin carriers m < (0 : WithBot ℝ) ↔ ∀ i ∈ carriers, m i < 0 := by
  change carriers.sup _ < ((0 : ℝ) : WithBot ℝ) ↔ _
  rw [Finset.sup_lt_iff (WithBot.bot_lt_coe (0 : ℝ))]
  simp only [WithBot.coe_lt_coe]

theorem carrierMargin_empty {C : Type*} (m : C → ℝ) :
    carrierMargin ∅ m = ⊥ := Finset.sup_empty

/-- A finite first entry is attained, including entry at time zero. -/
theorem nativeTime_attained {Ω I : Type*} [Finite I]
    {G : ℝ≥0 → Ω → I → ℝ} {ω : Ω} {t : ℝ≥0}
    (hc : ∀ i, Continuous fun s ↦ G s ω i)
    (ht : nativeTime G (fun _ ↦ 0) ω = t) : ∃ i, 0 ≤ G t ω i := by
  obtain ⟨s, hst, _, i, hi⟩ := (nativeTime_le_iff hc t).mp ht.le
  have hts : t ≤ s := WithTop.coe_le_coe.mp
    (ht ▸ (nativeTime_le_iff hc s).mpr ⟨s, le_rfl, zero_le, i, hi⟩)
  exact ⟨i, (le_antisymm hst hts) ▸ hi⟩

/-- A first hit of one of finitely many continuous guards is the minimum
of their first hits. The empty family has minimum infinity. -/
theorem nativeTime_eq_inf_hits {Ω I : Type*} [Fintype I]
    {G : ℝ≥0 → Ω → I → ℝ} {ω : Ω}
    (hc : ∀ i, Continuous fun t ↦ G t ω i) :
    nativeTime G (fun _ ↦ 0) ω =
      Finset.univ.inf (fun i ↦ levelHit (fun t ω ↦ G t ω i) 0 ω) := by
  apply eq_of_le_coe_iff
  intro s
  rw [nativeTime_le_iff hc s, Finset.inf_le_iff (WithTop.coe_lt_top s)]
  simp only [zero_le, true_and, Finset.mem_univ]
  constructor
  · rintro ⟨t, ht, i, hi⟩
    exact ⟨i, (levelHit_le_iff (hc i) 0 s).mpr ⟨t,ht,hi⟩⟩
  · rintro ⟨i, hi⟩
    obtain ⟨t,ht,hit⟩ := (levelHit_le_iff (hc i) 0 s).mp hi
    exact ⟨t,ht,i,hit⟩

/-- A higher continuous guard has an earlier first hit, with both times
capped at the interval on which the comparison holds. -/
theorem nativeTime_mono_capped {Ω I : Type*} [Finite I]
    {G G' : ℝ≥0 → Ω → I → ℝ} {ω : Ω} {H : ℝ≥0}
    (hc : ∀ i, Continuous fun s ↦ G s ω i)
    (hc' : ∀ i, Continuous fun s ↦ G' s ω i)
    (hle : ∀ s ≤ H, ∀ i, G s ω i ≤ G' s ω i) :
    min (nativeTime G' (fun _ ↦ 0) ω) (H : WithTop ℝ≥0) ≤
      min (nativeTime G (fun _ ↦ 0) ω) (H : WithTop ℝ≥0) := by
  apply le_min _ (min_le_right _ _)
  by_cases h : nativeTime G (fun _ ↦ 0) ω ≤ H
  · obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.mp
      (ne_top_of_le_ne_top WithTop.coe_ne_top h)
    obtain ⟨i, hi⟩ := nativeTime_attained hc ht.symm
    have htH : t ≤ H := WithTop.coe_le_coe.mp (ht.symm ▸ h)
    exact (min_le_left _ _).trans (ht ▸
      (nativeTime_le_iff hc' t).mpr ⟨t, le_rfl, zero_le, i, hi.trans (hle t htH i)⟩)
  · exact (min_le_right _ _).trans (le_of_not_ge h)

/-- The uncapped comparison when the smaller guard hits within the
certified window. A hit at its right endpoint is included. -/
theorem nativeTime_mono_on_hit {Ω I : Type*} [Finite I]
    {G G' : ℝ≥0 → Ω → I → ℝ} {ω : Ω} {H : ℝ≥0}
    (hc : ∀ i, Continuous fun s ↦ G s ω i)
    (hc' : ∀ i, Continuous fun s ↦ G' s ω i)
    (hle : ∀ s ≤ H, ∀ i, G s ω i ≤ G' s ω i)
    (hhit : nativeTime G (fun _ ↦ 0) ω ≤ H) :
    nativeTime G' (fun _ ↦ 0) ω ≤ nativeTime G (fun _ ↦ 0) ω := by
  obtain ⟨t,ht⟩ := WithTop.ne_top_iff_exists.mp
    (ne_top_of_le_ne_top WithTop.coe_ne_top hhit)
  obtain ⟨i,hi⟩ := nativeTime_attained hc ht.symm
  have htH : t ≤ H := WithTop.coe_le_coe.mp (ht.symm ▸ hhit)
  exact ht ▸ (nativeTime_le_iff hc' t).mpr
    ⟨t,le_rfl,zero_le,i,hi.trans (hle t htH i)⟩

/-- All members have entered individually by a deadline exactly when
the maximum of their individual first times is at most that deadline.
This does not assert simultaneous presence at that time. -/
theorem everyone_entered_iff {A Ω : Type*} [Fintype A]
    (X : A → ℝ≥0 → Ω → ℝ) (ω : Ω) (hc : ∀ a, Continuous fun t ↦ X a t ω)
    (H : ℝ≥0) :
    Finset.univ.sup (fun a ↦ levelHit (X a) 0 ω) ≤ H ↔
      ∀ a, ∃ t ≤ H, 0 ≤ X a t ω := by
  simp only [Finset.sup_le_iff, Finset.mem_univ, forall_const,
    levelHit_le_iff (hc _) 0 H]

/-- Group current margins, including empty-carrier bottom margins. -/
theorem aligned_carrier_awareness {A : Type*} [Fintype A] [Nonempty A]
    (m : A → WithBot ℝ) :
    ((0 : WithBot ℝ) ≤ Finset.univ.inf' Finset.univ_nonempty m ↔ ∀ a, 0 ≤ m a) ∧
    (Finset.univ.sup' Finset.univ_nonempty m < 0 ↔ ∀ a, m a < 0) ∧
    ((0 : WithBot ℝ) ≤ Finset.univ.sup' Finset.univ_nonempty m ↔ ∃ a, 0 ≤ m a) := by
  constructor
  · simp
  constructor
  · simp
  · simp

end
end MindFormal
