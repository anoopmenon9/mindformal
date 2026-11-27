import MindFormal.Tools.ContinuousLevelHit
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A699Shared
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal
attribute [local instance] Classical.decEq Classical.propDecidable

variable {I : Type*} [Fintype I]

def quorumCount (b z : I → ℝ) : ℕ := (Finset.univ.filter fun i ↦ b i ≤ z i).card

theorem quorumCount_iff (b z : I → ℝ) (m : ℕ) :
    m ≤ quorumCount b z ↔ ∃ s : Finset I, s.card = m ∧ ∀ i ∈ s, b i ≤ z i := by
  constructor
  · intro h
    obtain ⟨s, hs, hc⟩ := Finset.exists_subset_card_eq h
    exact ⟨s, hc, fun i hi ↦ (Finset.mem_filter.mp (hs hi)).2⟩
  · rintro ⟨s, rfl, hs⟩
    apply Finset.card_le_card
    intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, hs i hi⟩

def quorumGuard (s : Finset I) (b z : I → ℝ) : ℝ :=
  if hs : s.Nonempty then s.inf' hs (fun i ↦ z i - b i) else 0

omit [Fintype I] in
theorem quorumGuard_continuous (s : Finset I) (b : I → ℝ) :
    Continuous (quorumGuard s b) := by
  unfold quorumGuard
  split_ifs with hs
  · exact Continuous.finset_inf'_apply hs
      (fun i _ ↦ (continuous_apply i).sub continuous_const)
  · exact continuous_const

omit [Fintype I] in
theorem quorumGuard_nonneg (s : Finset I) (b z : I → ℝ) :
    0 ≤ quorumGuard s b z ↔ ∀ i ∈ s, b i ≤ z i := by
  unfold quorumGuard
  split_ifs with hs
  · simp only [Finset.le_inf'_iff, sub_nonneg]
  · simp only [Finset.not_nonempty_iff_eq_empty.mp hs, Finset.notMem_empty,
      IsEmpty.forall_iff, implies_true, le_refl]

def quorumHit {Ω : Type*} (X : ℝ≥0 → Ω → I → ℝ) (b : I → ℝ) (m : ℕ) :
    Ω → WithTop ℝ≥0 :=
  nativeTime (fun t ω (s : {s : Finset I // s.card = m}) ↦ quorumGuard s.val b (X t ω))
    (fun _ ↦ 0)

theorem quorumHit_le_iff {Ω : Type*} (X : ℝ≥0 → Ω → I → ℝ)
    (b : I → ℝ) (m : ℕ) (ω : Ω) (hc : Continuous fun t ↦ X t ω) (H : ℝ≥0) :
    quorumHit X b m ω ≤ H ↔ ∃ t ≤ H, m ≤ quorumCount b (X t ω) := by
  rw [quorumHit, nativeTime_le_iff (fun s ↦ (quorumGuard_continuous s.val b).comp hc) H]
  simp only [zero_le, true_and, quorumGuard_nonneg, quorumCount_iff]
  constructor
  · rintro ⟨t, ht, s, hs⟩
    exact ⟨t, ht, s.val, s.property, hs⟩
  · rintro ⟨t, ht, s, hsm, hs⟩
    exact ⟨t, ht, ⟨s, hsm⟩, hs⟩

omit [Fintype I] in
/-- The closed simultaneous quorum is a stopping time. It is built from
the finitely many subset guards, so neither a hitting-time measurability
hypothesis nor a replacement by unrelated individual arrivals is needed.
The construction includes required count zero and counts above population. -/
theorem isStoppingTime_quorumHit [Finite I] {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {ℱ : Filtration ℝ≥0 mΩ} (X : ℝ≥0 → Ω → I → ℝ)
    (hXa : ∀ i, StronglyAdapted ℱ (fun t ω ↦ X t ω i))
    (hXc : ∀ ω, Continuous fun t ↦ X t ω) (b : I → ℝ) (m : ℕ) :
    IsStoppingTime ℱ (quorumHit X b m) := by
  let := Fintype.ofFinite I
  unfold quorumHit
  apply isStoppingTime_nativeTime
    (G := fun t ω (s : {s : Finset I // s.card = m}) ↦ quorumGuard s.val b (X t ω))
    (σ := fun _ ↦ (0 : WithTop ℝ≥0)) ?_
    (fun ω s ↦ (quorumGuard_continuous s.val b).comp (hXc ω))
    (isStoppingTime_const ℱ 0)
  intro s t
  let : MeasurableSpace Ω := ℱ t
  exact ((quorumGuard_continuous s.val b).measurable.comp
    (Measurable.of_eval fun i ↦ (hXa i t).measurable)).stronglyMeasurable

omit [Fintype I] in
theorem quorumHit_zero [Finite I] {Ω : Type*} (X : ℝ≥0 → Ω → I → ℝ)
    (b : I → ℝ) (ω : Ω) (hc : Continuous fun t ↦ X t ω) : quorumHit X b 0 ω = 0 := by
  let := Fintype.ofFinite I
  apply le_antisymm _ bot_le
  exact (quorumHit_le_iff X b 0 ω hc 0).mpr ⟨0, le_rfl, Nat.zero_le _⟩

theorem quorumHit_above_population {Ω : Type*} (X : ℝ≥0 → Ω → I → ℝ)
    (b : I → ℝ) (m : ℕ) (hm : Fintype.card I < m) (ω : Ω) : quorumHit X b m ω = ⊤ := by
  have he : ¬∃ s : Finset I, s.card = m := by
    rintro ⟨s, rfl⟩
    exact (not_lt_of_ge (Finset.card_le_univ s)) hm
  simp only [quorumHit, nativeTime]
  split_ifs with hh
  · obtain ⟨_, _, s, _⟩ := hh
    exact False.elim (he ⟨s.val, s.property⟩)
  · rfl

theorem quorumCount_mono {b z z' : I → ℝ} (hz : ∀ i, z i ≤ z' i) :
    quorumCount b z ≤ quorumCount b z' := by
  apply Finset.card_le_card
  intro i hi
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ i,
    (Finset.mem_filter.mp hi).2.trans (hz i)⟩

def cappedQuorumHit {Ω : Type*} (X : ℝ≥0 → Ω → I → ℝ)
    (b : I → ℝ) (m : ℕ) (H : ℝ≥0) (ω : Ω) : ℝ≥0 :=
  (min (quorumHit X b m ω) (H : WithTop ℝ≥0)).untopD 0

omit [Fintype I] in
theorem coe_cappedQuorumHit {Ω : Type*} (X : ℝ≥0 → Ω → I → ℝ)
    (b : I → ℝ) (m : ℕ) (H : ℝ≥0) (ω : Ω) :
    (cappedQuorumHit X b m H ω : WithTop ℝ≥0) = min (quorumHit X b m ω) H := by
  unfold cappedQuorumHit
  induction quorumHit X b m ω using WithTop.recTopCoe with
  | top => rw [min_eq_right le_top]; rfl
  | coe t => rw [← WithTop.coe_min]; rfl

omit [Fintype I] in
theorem cappedQuorumHit_le {Ω : Type*} (X : ℝ≥0 → Ω → I → ℝ)
    (b : I → ℝ) (m : ℕ) (H : ℝ≥0) (ω : Ω) : cappedQuorumHit X b m H ω ≤ H := by
  apply WithTop.coe_le_coe.mp
  rw [coe_cappedQuorumHit]
  exact min_le_right _ _

omit [Fintype I] in
theorem isStoppingTime_cappedQuorumHit [Finite I] {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {ℱ : Filtration ℝ≥0 mΩ} (X : ℝ≥0 → Ω → I → ℝ)
    (hXa : ∀ i, StronglyAdapted ℱ (fun t ω ↦ X t ω i))
    (hXc : ∀ ω, Continuous fun t ↦ X t ω) (b : I → ℝ) (m : ℕ) (H : ℝ≥0) :
    IsStoppingTime ℱ (fun ω ↦ (cappedQuorumHit X b m H ω : WithTop ℝ≥0)) := by
  simp only [coe_cappedQuorumHit]
  exact (isStoppingTime_quorumHit X hXa hXc b m).min_const H

theorem quorumHit_contact {Ω : Type*} (X : ℝ≥0 → Ω → I → ℝ)
    (b : I → ℝ) (m : ℕ) (ω : Ω) (hc : Continuous fun t ↦ X t ω)
    (t : ℝ≥0) (ht : quorumHit X b m ω = t) : m ≤ quorumCount b (X t ω) := by
  obtain ⟨s, hst, hs⟩ := (quorumHit_le_iff X b m ω hc t).mp ht.le
  have hts : t ≤ s := WithTop.coe_le_coe.mp (ht ▸
    (quorumHit_le_iff X b m ω hc s).mpr ⟨s, le_rfl, hs⟩)
  exact (le_antisymm hst hts) ▸ hs

theorem cappedQuorumHit_contact {Ω : Type*} (X : ℝ≥0 → Ω → I → ℝ)
    (b : I → ℝ) (m : ℕ) (H : ℝ≥0) (ω : Ω) (hc : Continuous fun t ↦ X t ω)
    (hh : quorumHit X b m ω ≤ H) : m ≤ quorumCount b (X (cappedQuorumHit X b m H ω) ω) := by
  apply quorumHit_contact X b m ω hc
  exact ((coe_cappedQuorumHit X b m H ω).trans (min_eq_left hh)).symm

end
end MindFormal.A699Shared
