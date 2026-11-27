/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/
import MindFormal.Run.A1648OwnNoiseOmission.Activity
import MindFormal.Run.GroupsWorld.NativeMargins
import MindFormal.Run.A1043LongRunAttention.Gaps
import MindFormal.Run.A699Shared.CutWorld

set_option linter.style.header false
set_option linter.style.longLine false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A1648OwnNoiseOmission
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld A1029AttentionTiming
open scoped NNReal
attribute [local instance] Classical.propDecidable

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : NativeRun (N := N) (n := n) (T := T) (Λ := Λ) hB)

def focusGuard (ω : Ω) (t : ℝ) : Fin N → ℝ :=
  (member E).reads.guards true (physicalRetract (E.observed.path () t.toNNReal ω))

def focusScore (ω : Ω) (t : ℝ) : Fin N → ℝ :=
  (member E).reads.scores true (physicalRetract (E.observed.path () t.toNNReal ω))

theorem score_eq (ω : Ω) (t : ℝ) (i : Fin N)
    (hphys : PhysicalMindState (E.observed.path () t.toNNReal ω))
    (F : (Fin n → T → ℝ) → ℝ)
    (hY : ∀ z, (member E).reads.attention z = z.val.1 + F z.val.2) :
    focusScore E ω t i = act E i t.toNNReal ω + F (mindValue (E.observed.path () t.toNNReal ω) i) := by
  change (member E).reads.attention (physicalReadState i
    (physicalRetract (E.observed.path () t.toNNReal ω))) = _
  rw [hY]
  change mindActivity (physicalRetract _).val i + F (mindValue (physicalRetract _).val i) = _
  rw [physicalRetract_of_physical hphys]
  rfl

theorem dominant_wins (ω : Ω) (t : ℝ) (j : Fin N)
    (hphys : PhysicalMindState (E.observed.path () t.toNNReal ω))
    (ha : (member E).reads.awarenessBar ≤ act E j t.toNNReal ω)
    (hi : (member E).reads.attentionBar ≤ focusScore E ω t j)
    (hgap : ∀ k : Fin N, k ≠ j → focusScore E ω t k < focusScore E ω t j) :
    NativeWinner (focusGuard E ω t) (focusScore E ω t) j := by
  refine ⟨?_, fun k _ ↦ ?_, fun k _ he ↦ ?_⟩
  · change 0 ≤ min (mindActivity (physicalRetract _).val j - (member E).reads.awarenessBar)
      (focusScore E ω t j - (member E).reads.attentionBar)
    rw [physicalRetract_of_physical hphys]
    exact le_min (sub_nonneg.mpr ha) (sub_nonneg.mpr hi)
  · rcases eq_or_ne k j with rfl | h
    · exact le_rfl
    · exact (hgap k h).le
  · rcases eq_or_ne k j with rfl | h
    · exact le_rfl
    · exact ((hgap k h).ne he).elim

private theorem guard_at (ω : Ω) (H : ℝ≥0) {t : ℝ} (ht : t ∈ Icc 0 (H : ℝ)) :
    E.observed.nativeGuard H ω () true t = focusGuard E ω t := by
  unfold ObservedContinuation.nativeGuard focusGuard
  rw [ContinuousMap.coe_IccExtend, Set.IccExtend_of_mem _ _ ht]
  rfl

private theorem score_at (ω : Ω) (H : ℝ≥0) {t : ℝ} (ht : t ∈ Icc 0 (H : ℝ)) :
    E.observed.nativeScore H ω () true t = focusScore E ω t := by
  unfold ObservedContinuation.nativeScore focusScore
  rw [ContinuousMap.coe_IccExtend, Set.IccExtend_of_mem _ _ ht]
  rfl

private def Slot (ω : Ω) (c : Bool) (k : ℕ) (p : ℝ × Fin N) : Prop :=
  ∃ H : ℝ≥0, (E.observed.records H ω () c).val.val k = (p.1, Sum.inl p.2)

private theorem slot_grow (ω : Ω) (c : Bool) (k : ℕ) {S H : ℝ≥0} (hSH : S ≤ H)
    {p : ℝ × Fin N} (hp : (E.observed.records S ω () c).val.val k = (p.1, Sum.inl p.2)) :
    (E.observed.records H ω () c).val.val k = (p.1, Sum.inl p.2) := by
  rw [E.records_restrict hSH ω ()] at hp
  change (censorHistory S (E.observed.records H ω () c).val).val k = _ at hp
  rw [censorHistory_val] at hp
  split at hp
  · exact hp
  · simp [emptyActionSlot] at hp

private theorem slot_unique (ω : Ω) (c : Bool) (k : ℕ) {p q : ℝ × Fin N}
    (hp : Slot E ω c k p) (hq : Slot E ω c k q) : p = q := by
  obtain ⟨S, hS⟩ := hp
  obtain ⟨T, hT⟩ := hq
  have he := (slot_grow E ω c k (le_max_left S T) hS).symm.trans
    (slot_grow E ω c k (le_max_right S T) hT)
  exact Prod.ext (congrArg (fun a ↦ a.1) he) (Sum.inl.inj (congrArg Prod.snd he))

/-- A native event is the full slot of the actual carried record. Prefix
restriction gives the same timestamp and label at every enclosing horizon. -/
def event (ω : Ω) (c : Bool) (k : ℕ) : Option (ℝ × Fin N) :=
  if h : ∃ p, Slot E ω c k p then some (Classical.choose h) else none

theorem event_iff (ω : Ω) (c : Bool) (k : ℕ) (t : ℝ) (i : Fin N) :
    event E ω c k = some (t, i) ↔
      ∃ H : ℝ≥0, (E.observed.records H ω () c).val.val k = (t, Sum.inl i) := by
  unfold event
  split
  · rename_i h
    constructor
    · intro he
      have hp := Classical.choose_spec h
      rwa [Option.some.inj he] at hp
    · intro hp
      exact congrArg some (slot_unique E ω c k (Classical.choose_spec h) hp)
  · rename_i h
    constructor
    · intro he
      cases he
    · intro hp
      exact (h ⟨(t, i), hp⟩).elim

private theorem native_slot_iff (ω : Ω) (H : ℝ≥0)
    (c : Bool) (k : ℕ) (t : ℝ) (i : Fin N) :
    (E.observed.records H ω () c).val.val k = (t, Sum.inl i) ↔
      (E.observed.nativeSearch H ω () c k).event = some (t, i) := by
  rw [E.observed.native_record_slot]
  cases (E.observed.nativeSearch H ω () c k).event with
  | none => simp [emptyActionSlot]
  | some p => rcases p with ⟨u, l⟩; simp

private theorem event_has_search (ω : Ω) (c : Bool) {k : ℕ} {t : ℝ} {i : Fin N}
    (he : event E ω c k = some (t, i)) :
    ∃ H : ℝ≥0, (E.observed.nativeSearch H ω () c k).event = some (t, i) := by
  obtain ⟨H, hH⟩ := (event_iff E ω c k t i).mp he
  exact ⟨H, (native_slot_iff E ω H c k t i).mp hH⟩

private theorem event_of_search (ω : Ω) (H : ℝ≥0) (c : Bool) {k : ℕ} {t : ℝ} {i : Fin N}
    (he : (E.observed.nativeSearch H ω () c k).event = some (t, i)) :
    event E ω c k = some (t, i) :=
  (event_iff E ω c k t i).mpr ⟨H, (native_slot_iff E ω H c k t i).mpr he⟩

private theorem event_slot_le (ω : Ω) {k : ℕ} {t : ℝ} {i : Fin N}
    (he : event E ω true k = some (t, i)) : (k : ℝ) * (member E).pause true ≤ t := by
  obtain ⟨H, hH⟩ := event_has_search E ω true he
  exact native_event_time_lower (E.observed.nativeSchedule H ω () true) k t i hH

theorem events_select (ω : Ω) {I : Set ℝ} {j : Fin N}
    (hw : ∀ t ∈ I, NativeWinner (focusGuard E ω t) (focusScore E ω t) j)
    {k : ℕ} {t : ℝ} {l : Fin N} (he : event E ω true k = some (t, l)) (ht : t ∈ I) :
    l = j := by
  obtain ⟨H, hH⟩ := event_has_search E ω true he
  let s := E.observed.nativeSearch H ω () true k
  have ha := s.attained t l hH
  have htH : t ∈ Icc 0 (H : ℝ) :=
    ⟨(E.observed.release () ω true).coe_nonneg.trans ((le_max_right _ _).trans ha.1), ha.2.1⟩
  have hm : NativeWinner (E.observed.nativeGuard H ω () true t)
      (E.observed.nativeScore H ω () true t) l :=
    ⟨ha.2.2, s.maximal t l hH, s.priority t l hH⟩
  rw [guard_at E ω H htH, score_at E ω H htH] at hm
  exact nativeWinner_unique hm (hw t ht)

/-- The native residual is measured from the actual strict record at the
cut. Every release generated by a prior selection fits within one pause. -/
theorem cut_release_le_pause_iff (τ : Ω → ℝ≥0) (ω : Ω) (c : Bool) :
    (A699Shared.cutRelease E.observed τ () ω c : ℝ) ≤ (member E).pause c ↔
      (E.observed.release () ω c : ℝ) ≤ (τ ω : ℝ) + (member E).pause c := by
  let P := (E.observed.records (τ ω) ω () c).val
  let p := actionPast (τ ω) P
  let ρ := (member E).pause c
  have hρ : 0 < ρ := E.observed.pause_positive () c
  have hp (k : ℕ) : (p.val k).1 ≤ (τ ω : ℝ) := by
    change (if (P.val k).1 < (τ ω : ℝ) then P.val k else emptyActionSlot (Fin N)).1 ≤ _
    split
    · exact le_of_lt ‹_›
    · exact (τ ω).coe_nonneg
  have hr : RetainedClock.release ρ p ≤ (τ ω : ℝ) + ρ := by
    unfold RetainedClock.release
    split
    · positivity
    · exact add_le_add (hp _) le_rfl
  change ((RetainedClock.remainingRelease (τ ω) ρ (E.observed.release () ω c) p : ℝ≥0) : ℝ) ≤ ρ ↔ _
  simp only [RetainedClock.remainingRelease, Real.coe_toNNReal', max_le_iff, sub_le_iff_le_add]
  rw [add_comm ρ (τ ω : ℝ)]
  exact ⟨fun h ↦ h.1.1, fun h ↦ ⟨⟨h, hr⟩, hρ.le⟩⟩

/-- A closed qualifying plateau contains a native choice if the inherited
release is reached by its first-pause deadline. If there was already a
selection before the plateau, its next release is computed from that slot. -/
theorem plateau_select (ω : Ω) {a : ℝ} (ha : 0 ≤ a) {j : Fin N}
    (havingRelease : (E.observed.release () ω true : ℝ) ≤ a + (member E).pause true)
    (hw : ∀ t ∈ Icc a (a + (member E).pause true),
      NativeWinner (focusGuard E ω t) (focusScore E ω t) j) :
    ∃ k t, event E ω true k = some (t, j) ∧ t ∈ Icc a (a + (member E).pause true) := by
  let ρ := (member E).pause true
  have hρ : 0 < ρ := E.observed.pause_positive () true
  let H : ℝ≥0 := ⟨a + ρ, by linarith⟩
  let r := E.observed
  let S := r.nativeSchedule H ω () true
  have hex : ∃ m, ¬ ∃ t i, (S.search m).event = some (t, i) ∧ t < a := by
    refine ⟨⌊a / ρ⌋₊ + 1, fun ⟨t, i, he, hta⟩ ↦ ?_⟩
    have hlow : ((⌊a / ρ⌋₊ + 1 : ℕ) : ℝ) * ρ ≤ t := native_event_time_lower S _ t i he
    have h1 : a / ρ < (⌊a / ρ⌋₊ + 1 : ℕ) := by
      exact_mod_cast Nat.lt_floor_add_one (a / ρ)
    exact (not_le_of_gt ((div_lt_iff₀ hρ).mp h1)) (hlow.trans hta.le)
  let m := Nat.find hex
  have hm := Nat.find_spec hex
  let s := r.nativeSearch H ω () true m
  have hr : r.nativeRelease H ω () true m ≤ (H : ℝ) := by
    change max (S.release m) (r.release () ω true : ℝ) ≤ a + ρ
    refine max_le ?_ havingRelease
    rcases Nat.eq_zero_or_pos m with h0 | hmpos
    · rw [h0, S.initial_release]
      linarith
    · obtain ⟨k, hk⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
      obtain ⟨t, i, he, ht⟩ := not_not.mp (Nat.find_min hex (show k < m by omega))
      rw [hk, S.next_release k t i he]
      linarith
  have hq : 0 ≤ r.nativeGuard H ω () true H j := by
    rw [guard_at E ω H ⟨H.coe_nonneg, le_rfl⟩]
    exact (hw H ⟨by change a ≤ a + ρ; linarith, le_rfl⟩).1
  cases he : s.event with
  | none =>
    exact ((s.deferred he H ⟨hr, le_rfl⟩ j).not_ge hq).elim
  | some p =>
    obtain ⟨t, i⟩ := p
    have ht := (s.attained t i he).2.1
    have hat : a ≤ t := le_of_not_gt fun h ↦ hm ⟨t, i, he, h⟩
    have hti := event_of_search E ω H true he
    have hmem : t ∈ Icc a (a + ρ) := ⟨hat, ht⟩
    have hij := events_select E ω hw hti hmem
    exact ⟨m, t, hij ▸ hti, hmem⟩

/-- The time of slot `k` (zero when absent). -/
def slotAt (ω : Ω) (k : ℕ) : ℝ := ((event E ω true k).map Prod.fst).getD 0

theorem slotAt_eq (ω : Ω) {k : ℕ} {u : ℝ} {l : Fin N}
    (he : event E ω true k = some (u, l)) : slotAt E ω k = u := by simp [slotAt, he]

/-- **Pathwise gap.** If `i` is selected before `t`, again after `t + H`, and never in
`[t, t + H]`, then two consecutive selections of `i` are more than `H` apart. -/
theorem gap_of_stretch (ω : Ω) {i : Fin N} {t H : ℝ} (hH : 0 ≤ H)
    {k₀ k₃ : ℕ} {u₀ u₃ : ℝ} (h₀ : event E ω true k₀ = some (u₀, i)) (hu₀ : u₀ ≤ t)
    (h₃ : event E ω true k₃ = some (u₃, i)) (hu₃ : t + H ≤ u₃)
    (hno : ∀ k u, event E ω true k = some (u, i) → u ∉ Icc t (t + H)) :
    ∃ k₁ k₂ t₁ t₂, event E ω true k₁ = some (t₁, i) ∧ event E ω true k₂ = some (t₂, i) ∧ t₁ < t₂ ∧
      H < t₂ - t₁ ∧ ∀ k u, event E ω true k = some (u, i) → u ∉ Ioo t₁ t₂ := by
  classical
  have hρ := E.observed.pause_positive () true
  have hk_le : ∀ {k u}, event E ω true k = some (u, i) → k ≤ ⌊u / (member E).pause true⌋₊ := by
    intro k u he
    apply Nat.le_floor
    rw [le_div_iff₀ hρ]
    exact event_slot_le E ω he
  set P := (Finset.range (⌊t / (member E).pause true⌋₊ + 1)).filter
    (fun k ↦ ∃ u, event E ω true k = some (u, i) ∧ u ≤ t)
  have hPmem : ∀ {k u}, event E ω true k = some (u, i) → u ≤ t → k ∈ P := by
    intro k u he hu
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le ?_), u, he, hu⟩
    exact (hk_le he).trans (Nat.floor_le_floor (div_le_div_of_nonneg_right hu hρ.le))
  obtain ⟨k₁, hk₁P, hk₁max⟩ := P.exists_max_image (slotAt E ω) ⟨k₀, hPmem h₀ hu₀⟩
  obtain ⟨-, t₁, he₁, ht₁⟩ := Finset.mem_filter.mp hk₁P
  set Q := (Finset.range (⌊u₃ / (member E).pause true⌋₊ + 1)).filter
    (fun k ↦ ∃ u, event E ω true k = some (u, i) ∧ t < u ∧ u ≤ u₃)
  have hQmem : ∀ {k u}, event E ω true k = some (u, i) → t < u → u ≤ u₃ → k ∈ Q := by
    intro k u he hu hu'
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le ?_), u, he, hu, hu'⟩
    exact (hk_le he).trans (Nat.floor_le_floor (div_le_div_of_nonneg_right hu' hρ.le))
  have ht3 : t < u₃ := by
    by_contra h
    exact hno k₃ u₃ h₃ ⟨by linarith, by linarith [not_lt.mp h]⟩
  obtain ⟨k₂, hk₂Q, hk₂min⟩ := Q.exists_min_image (slotAt E ω) ⟨k₃, hQmem h₃ ht3 le_rfl⟩
  obtain ⟨-, t₂, he₂, ht₂, ht₂'⟩ := Finset.mem_filter.mp hk₂Q
  have ht₁' : t₁ < t := by
    by_contra h
    exact hno k₁ t₁ he₁ ⟨not_lt.mp h, by linarith⟩
  have ht₂'' : t + H < t₂ := by
    by_contra h
    exact hno k₂ t₂ he₂ ⟨ht₂.le, not_lt.mp h⟩
  refine ⟨k₁, k₂, t₁, t₂, he₁, he₂, by linarith, by linarith, fun k u he hu ↦ ?_⟩
  by_cases hut : u ≤ t
  · have := hk₁max k (hPmem he hut)
    rw [slotAt_eq E ω he, slotAt_eq E ω he₁] at this
    linarith [hu.1]
  · have := hk₂min k (hQmem he (not_le.mp hut) (by linarith [hu.2]))
    rw [slotAt_eq E ω he, slotAt_eq E ω he₂] at this
    linarith [hu.2]

end
end MindFormal.A1648OwnNoiseOmission
