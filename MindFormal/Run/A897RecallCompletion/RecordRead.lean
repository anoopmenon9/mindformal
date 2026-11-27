import MindFormal.Run.A897RecallCompletion.PhaseRead
import MindFormal.Run.A897RecallCompletion.ListPhases

set_option linter.style.header false
set_option linter.style.longLine false
set_option backward.isDefEq.respectTransparency false

/-! Localize the entire literal [12,32] record using native eligible
windows. Refractory intervals are not falsely required to be subthreshold. -/
namespace MindFormal.A897RecallCompletion
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld CompanionAttention CompanionBounds A881NativeBudgets
open scoped NNReal

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)

theorem list_event_slot (a : A) (H : ℝ≥0) (ω : Ω) (k : ℕ) (t : ℝ) (i : Fin (N a)) :
    ((nativeClock E a H ω false).search k).event = some (t, i) ↔
      (E.observed.records H ω a false).val.val k = (t, Sum.inl i) := by
  rw [native_clock_record]
  cases he : ((nativeClock E a H ω false).search k).event with
  | none => simp [emptyActionSlot]
  | some p => rcases p with ⟨u, j⟩; simp

/-- Both clocks are restricted by E's prefix theorem. This event lemma
reads its actual V component, without discarding the inherited history. -/
theorem list_event_horizon {S T : ℝ≥0} (hST : S ≤ T) (a : A) (ω : Ω)
    (k : ℕ) (t : ℝ) (i : Fin (N a)) (ht : t ≤ S) :
    ((nativeClock E a S ω false).search k).event = some (t, i) ↔
      ((nativeClock E a T ω false).search k).event = some (t, i) := by
  classical
  rw [list_event_slot, list_event_slot]
  have hr := congrArg (fun h : ClockHistories (N a) ↦ (h false).val.val k)
    (E.records_restrict hST ω a)
  change (E.observed.records S ω a false).val.val k =
    if slotTime ((E.observed.records T ω a false).val.val k) ≤ (S : WithTop ℝ≥0)
      then (E.observed.records T ω a false).val.val k else emptyActionSlot (Fin (N a)) at hr
  constructor
  · intro he
    rw [he] at hr
    split_ifs at hr
    · exact hr.symm
    · have hh := congrArg Prod.snd hr
      simp only [emptyActionSlot] at hh
      contradiction
  · intro he
    rw [he] at hr
    have hk : slotTime (t, Sum.inl i) ≤ (S : WithTop ℝ≥0) :=
      WithTop.coe_le_coe.mpr (Real.toNNReal_le_iff_le_coe.mpr ht)
    simpa only [ite_eq_left hk] using hr

theorem literalRecall_event (a : A) (word : Fin 12 → Fin (N a)) (j : Fin 12) (ω : Ω) :
    ω ∈ literalRecall E a word j ↔ ∃ k t, 12 ≤ t ∧
      ((nativeClock E a 32 ω false).search k).event = some (t, word j) := by
  constructor
  · rintro ⟨k, ht, hl⟩
    refine ⟨k, ((E.observed.records 32 ω a false).val.val k).1, ht, ?_⟩
    apply (list_event_slot E a 32 ω k _ _).mpr
    exact Prod.ext rfl hl
  · rintro ⟨k, t, ht, he⟩
    have hr := (list_event_slot E a 32 ω k t (word j)).mp he
    exact ⟨k, by rw [hr]; exact ht, by rw [hr]⟩

def eligibleSlot (a : A) (ω : Ω) (k : ℕ) (t : ℝ) : Prop :=
  (nativeClock E a 32 ω false).release k ≤ t ∧
    ∀ u i, ((nativeClock E a 32 ω false).search k).event = some (u, i) → t ≤ u

/-- The printed suppression conditions need only exclude a word when V
is actually eligible to test it. Earlier/later list words and alternate
routes are handled by the same condition on every actual slot. -/
theorem literalRecall_localizes (a : A) (word : Fin 12 → Fin (N a)) (j : Fin 12)
    (ω : Ω) (s : ℝ) (e : ℝ≥0) (he : e ≤ 32)
    (outside : ∀ k t, t ∈ Icc (12 : ℝ) 32 → eligibleSlot E a ω k t →
      t ∉ Icc s (e : ℝ) → nativeActionGuard E a ω (word j) t.toNNReal < 0)
    (hr : ω ∈ literalRecall E a word j) :
    ∃ k t, t ∈ Icc s (e : ℝ) ∧
      ((nativeClock E a e ω false).search k).event = some (t, word j) := by
  obtain ⟨k, t, ht, hit⟩ := (literalRecall_event E a word j ω).mp hr
  have ha := ((nativeClock E a 32 ω false).search k).attained t (word j) hit
  have heleg : eligibleSlot E a ω k t := ⟨ha.1, by
    intro u i hu
    exact (congrArg Prod.fst (Option.some.inj (hit.symm.trans hu))).le⟩
  have hphase : t ∈ Icc s (e : ℝ) := by
    by_contra hn
    have hg := ha.2.2
    rw [native_action_clock_guard E a 32 ω t ⟨by linarith, ha.2.1⟩] at hg
    exact (not_lt_of_ge (le_min_iff.mp hg).1) (outside k t ⟨ht, ha.2.1⟩ heleg hn)
  exact ⟨k, t, hphase, (list_event_horizon E he a ω k t (word j) hphase.2).mpr hit⟩

theorem literalRecall_of_phase_event (a : A) (word : Fin 12 → Fin (N a)) (j : Fin 12)
    (ω : Ω) (s : ℝ) (e : ℝ≥0) (hs : 12 ≤ s) (he : e ≤ 32)
    (k : ℕ) (t : ℝ) (ht : t ∈ Icc s e)
    (hit : ((nativeClock E a e ω false).search k).event = some (t, word j)) :
    ω ∈ literalRecall E a word j := by
  apply (literalRecall_event E a word j ω).mpr
  exact ⟨k, t, hs.trans ht.1, (list_event_horizon E he a ω k t (word j) ht.2).mp hit⟩

/-- Whole-record recall forces the first slot of the word's own phase
to have supplied it. Repeats do not create additional correct words. -/
theorem literalRecall_first_phase (a : A) (word : Fin 12 → Fin (N a)) (j : Fin 12)
    (ω : Ω) (s : ℝ) (e : ℝ≥0) (hs : 12 ≤ s) (he : e ≤ 32)
    (outside : ∀ k t, t ∈ Icc (12 : ℝ) 32 → eligibleSlot E a ω k t →
      t ∉ Icc s (e : ℝ) → nativeActionGuard E a ω (word j) t.toNNReal < 0)
    (rivals : ∀ t ∈ Icc s (phaseStop (nativeClock E a e ω false) s),
      ∀ i, i ≠ word j → nativeActionGuard E a ω i t.toNNReal < 0)
    (hr : ω ∈ literalRecall E a word j) :
    ∃ t, ((nativeClock E a e ω false).search
      (phaseSlot (nativeClock E a e ω false) s)).event = some (t, word j) := by
  obtain ⟨k, t, ht, hit⟩ := literalRecall_localizes E a word j ω s e he outside hr
  let S := nativeClock E a e ω false
  obtain ⟨u, _, i, hu⟩ := phaseSlot_before_event S ht.1 hit
  have ha := (S.search (phaseSlot S s)).attained u i hu
  have hus := phaseSlot_after S s u i hu
  have hue : u ≤ phaseStop S s := by simp only [phaseStop, hu, le_refl]
  have hi : i = word j := by
    by_contra hn
    have hg := ha.2.2
    rw [native_action_clock_guard E a e ω u ⟨by linarith, ha.2.1⟩] at hg
    exact (not_lt_of_ge (le_min_iff.mp hg).1) (rivals u ⟨hus, hue⟩ i hn)
  exact ⟨u, by simpa only [hi] using hu⟩

end
end MindFormal.A897RecallCompletion
