import MindFormal.Run.A881RecallReports.FirstDeadline
import MindFormal.Run.A881RecallReports.NumeralCredit

set_option linter.style.header false

/-! The twelve-display calendar, preanswer stops and literal distinct-word
prefix score on one complete native run. These are list-specific consumers;
they do not replace the separately owned acquisition/branch-event bank. -/
set_option linter.style.longLine false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A897RecallCompletion
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld CompanionAttention A881RecallReports
open scoped NNReal

def displayStart (j : Fin 12) : ℝ≥0 := j.val
def displayEnd (j : Fin 12) : ℝ≥0 := j.val + 1

theorem display_one_second (j : Fin 12) : displayEnd j = displayStart j + 1 := rfl

theorem display_before_recall (j : Fin 12) : displayEnd j ≤ 12 := by
  change (j.val : ℝ≥0) + 1 ≤ 12
  exact_mod_cast (show j.val + 1 ≤ 12 by omega)

/-- Internal recall phases lie in the literal twenty-second free prompt
after the twelve unpaused one-second displays. The phases use absolute
times of the SAME experiment; both clocks retain their earlier history. -/
structure TwelvePhases where
  boundary : Fin 13 → ℝ≥0
  first : boundary 0 = 12
  last : boundary 12 ≤ 32
  ordered : StrictMono boundary

def uniformTwelvePhases : TwelvePhases where
  boundary j := 12 + (5 / 3 : ℝ≥0) * j.val
  first := by norm_num
  last := by norm_num
  ordered i j h := by
    simpa only [add_comm] using add_lt_add_left
      (mul_lt_mul_of_pos_left (by exact_mod_cast h : (i.val : ℝ≥0) < j.val)
        (by norm_num : (0 : ℝ≥0) < 5 / 3)) 12

def TwelvePhases.start (C : TwelvePhases) (j : Fin 12) : ℝ≥0 := C.boundary j.castSucc
def TwelvePhases.finish (C : TwelvePhases) (j : Fin 12) : ℝ≥0 := C.boundary j.succ

theorem TwelvePhases.positive (C : TwelvePhases) (j : Fin 12) : C.start j < C.finish j :=
  C.ordered (by simp)

theorem TwelvePhases.within_prompt (C : TwelvePhases) (j : Fin 12) :
    12 ≤ C.start j ∧ C.finish j ≤ 32 := by
  constructor
  · rw [← C.first]
    exact C.ordered.monotone (Fin.zero_le _)
  · exact (C.ordered.monotone (show j.succ ≤ (12 : Fin 13) from Fin.le_last _)).trans C.last

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)

theorem same_run_phase_records (C : TwelvePhases) (j : Fin 12) (ω : Ω) (a : A) :
    E.observed.records (C.finish j) ω a =
      cutClocks (C.finish j) (E.observed.records 32 ω a) :=
  E.records_restrict (C.within_prompt j).2 ω a

/-- The continued comparison ends at the candidate's first literal spoken
answer or phase end. Rival exclusion in the event consumer identifies this
with the first spoken word; no bound on the post-answer path is requested. -/
def preanswerStop (a : A) (i : Fin (N a)) (C : TwelvePhases) (j : Fin 12) (ω : Ω) : ℝ :=
  C.start j + nativeFirstDeadline E a i (C.finish j) (C.start j) ω

theorem preanswerStop_measurable (a : A) (i : Fin (N a)) (C : TwelvePhases) (j : Fin 12) :
    Measurable (preanswerStop E a i C j) :=
  measurable_const.add (nativeFirstDeadline_measurable E a i (C.finish j) (C.start j))

theorem preanswerStop_bounds (a : A) (i : Fin (N a)) (C : TwelvePhases) (j : Fin 12) (ω : Ω) :
    preanswerStop E a i C j ω ∈ Icc (C.start j : ℝ) (C.finish j : ℝ) := by
  have h := nativeFirstDeadline_bounds E a i (C.finish j) (C.start j)
    (show (C.start j : ℝ) ≤ C.finish j from (C.positive j).le) ω
  dsimp only [preanswerStop]
  exact ⟨by linarith [h.1], by linarith [h.2]⟩

theorem preanswerStop_le_word (a : A) (i : Fin (N a)) (C : TwelvePhases) (j : Fin 12)
    (ω : Ω) (k : ℕ) (t : ℝ) (hs : (C.start j : ℝ) ≤ t) (ht : t ≤ C.finish j)
    (he : ((nativeClock E a (C.finish j) ω false).search k).event = some (t, i)) :
    preanswerStop E a i C j ω ≤ t := by
  have hb (k : ℕ) := appropriateSlot_bounds i
    (show (C.start j : ℝ) ≤ C.finish j from (C.positive j).le)
    ((E.observed.records (C.finish j) ω a false).val.val k)
  have hbd : BddBelow (range fun k : ℕ ↦ appropriateSlot i (C.start j) (C.finish j)
      ((E.observed.records (C.finish j) ω a false).val.val k)) :=
    ⟨0, by rintro _ ⟨k, rfl⟩; exact (hb k).1⟩
  have hi := ciInf_le hbd k
  rw [native_clock_record, he, appropriateSlot_event i hs ht] at hi
  change nativeFirstDeadline E a i (C.finish j) (C.start j) ω ≤ t - C.start j at hi
  change (C.start j : ℝ) + _ ≤ t
  linarith

theorem preanswerStop_first_word (a : A) (i : Fin (N a)) (C : TwelvePhases) (j : Fin 12)
    (ω : Ω) (k : ℕ) (t : ℝ) (hs : (C.start j : ℝ) ≤ t) (ht : t ≤ C.finish j)
    (prior : ∀ l < k, ∀ u q,
      ((nativeClock E a (C.finish j) ω false).search l).event = some (u, q) → u < C.start j)
    (he : ((nativeClock E a (C.finish j) ω false).search k).event = some (t, i)) :
    preanswerStop E a i C j ω = t := by
  unfold preanswerStop
  rw [nativeFirstDeadline_event E a i (C.finish j) k (C.start j) t ω hs ht prior he]
  ring

/-- Stop at the first actual V output of ANY label, including a repeat or
an intrusion, or at phase end when there is none. The `none` coordinate
keeps the definition correct even for an empty output population. -/
def firstSpokenStop (a : A) (C : TwelvePhases) (j : Fin 12) (ω : Ω) : ℝ :=
  ⨅ i : Option (Fin (N a)), match i with
    | none => (C.finish j : ℝ)
    | some i => preanswerStop E a i C j ω

theorem firstSpokenStop_measurable (a : A) (C : TwelvePhases) (j : Fin 12) :
    Measurable (firstSpokenStop E a C j) := by
  apply Measurable.iInf
  rintro (_ | i)
  · exact measurable_const
  · exact preanswerStop_measurable E a i C j

theorem firstSpokenStop_bounds (a : A) (C : TwelvePhases) (j : Fin 12) (ω : Ω) :
    firstSpokenStop E a C j ω ∈ Icc (C.start j : ℝ) (C.finish j : ℝ) := by
  have hb : ∀ i : Option (Fin (N a)), (C.start j : ℝ) ≤
      match i with
      | none => (C.finish j : ℝ)
      | some i => preanswerStop E a i C j ω := by
    rintro (_ | i)
    · exact_mod_cast (C.positive j).le
    · exact (preanswerStop_bounds E a i C j ω).1
  exact ⟨le_ciInf hb, ciInf_le ⟨(C.start j : ℝ), by rintro _ ⟨i, rfl⟩; exact hb i⟩ none⟩

theorem firstSpokenStop_le_word (a : A) (C : TwelvePhases) (j : Fin 12)
    (ω : Ω) (k : ℕ) (t : ℝ) (i : Fin (N a))
    (hs : (C.start j : ℝ) ≤ t) (ht : t ≤ C.finish j)
    (he : ((nativeClock E a (C.finish j) ω false).search k).event = some (t, i)) :
    firstSpokenStop E a C j ω ≤ t := by
  have hb : BddBelow (range fun q : Option (Fin (N a)) ↦ match q with
      | none => (C.finish j : ℝ)
      | some q => preanswerStop E a q C j ω) := by
    refine ⟨C.start j, ?_⟩
    rintro _ ⟨(_ | q), rfl⟩
    · exact_mod_cast (C.positive j).le
    · exact (preanswerStop_bounds E a q C j ω).1
  exact (ciInf_le hb (some i)).trans (preanswerStop_le_word E a i C j ω k t hs ht he)

/-- The first native slot after the phase begins ends EVERY candidate
comparison, regardless of its label. Earlier history is retained, and all
later slots are ordered by the actual positive V pause. -/
theorem firstSpokenStop_first_word (a : A) (C : TwelvePhases) (j : Fin 12)
    (ω : Ω) (k : ℕ) (t : ℝ) (i : Fin (N a))
    (hs : (C.start j : ℝ) ≤ t) (ht : t ≤ C.finish j)
    (prior : ∀ l < k, ∀ u q,
      ((nativeClock E a (C.finish j) ω false).search l).event = some (u, q) → u < C.start j)
    (he : ((nativeClock E a (C.finish j) ω false).search k).event = some (t, i)) :
    firstSpokenStop E a C j ω = t := by
  apply le_antisymm (firstSpokenStop_le_word E a C j ω k t i hs ht he)
  apply le_ciInf
  rintro (_ | q)
  · exact ht
  · change t ≤ (C.start j : ℝ) + nativeFirstDeadline E a q (C.finish j) (C.start j) ω
    suffices h : t - C.start j ≤ nativeFirstDeadline E a q (C.finish j) (C.start j) ω by
      linarith
    apply le_ciInf
    intro l
    rw [native_clock_record]
    cases hl : ((nativeClock E a (C.finish j) ω false).search l).event with
    | none =>
      simp only [appropriateSlot, emptyActionSlot, Sum.inr_ne_inl, false_and, ↓reduceIte]
      linarith
    | some p =>
      change t - C.start j ≤ appropriateSlot q (C.start j) (C.finish j) (p.1, Sum.inl p.2)
      by_cases hlk : l < k
      · have hp := prior l hlk p.1 p.2 hl
        simp only [appropriateSlot, not_le.mpr hp, and_false, ↓reduceIte]
        linarith
      · have htime : t ≤ p.1 := by
          by_cases hlk' : l = k
          · subst l
            exact (congrArg Prod.fst (Option.some.inj (he.symm.trans hl))).le
          · have hsep := native_event_separated (nativeClock E a (C.finish j) ω false)
              (by omega : k < l) he hl
            linarith [(nativeClock E a (C.finish j) ω false).positive_pause]
        have ha := ((nativeClock E a (C.finish j) ω false).search l).attained p.1 p.2 hl
        unfold appropriateSlot
        split
        · rw [slotDeadline_event p.2 (hs.trans htime) ha.2.1]
          linarith
        · linarith

/-- A terminal failed-candidate branch continues to phase end, with all
earlier spoken words left in the same record. -/
theorem firstSpokenStop_none (a : A) (C : TwelvePhases) (j : Fin 12)
    (ω : Ω) (k : ℕ)
    (prior : ∀ l < k, ∀ u q,
      ((nativeClock E a (C.finish j) ω false).search l).event = some (u, q) → u < C.start j)
    (he : ((nativeClock E a (C.finish j) ω false).search k).event = none) :
    firstSpokenStop E a C j ω = C.finish j := by
  apply le_antisymm (firstSpokenStop_bounds E a C j ω).2
  apply le_ciInf
  rintro (_ | q)
  · exact le_rfl
  · change (C.finish j : ℝ) ≤ (C.start j : ℝ) +
      nativeFirstDeadline E a q (C.finish j) (C.start j) ω
    rw [nativeFirstDeadline_none E a q (C.finish j) k (C.start j) ω prior he]
    linarith

/-- The literal laboratory score on ANY finite V prefix at the chosen
horizon. Only answers from time 12 onward contribute; at horizon 32 this
is the twenty-second test. Distinct correct words count once, and the
complete earlier history is retained. -/
def literalWords (a : A) (word : Fin 12 → Fin (N a)) (H : ℝ≥0) (m : ℕ) (ω : Ω) : Finset (Fin 12) :=
  Finset.univ.filter fun j ↦ ∃ k < m,
    12 ≤ ((E.observed.records H ω a false).val.val k).1 ∧
      ((E.observed.records H ω a false).val.val k).2 = Sum.inl (word j)

theorem literalWords_mem (a : A) (word : Fin 12 → Fin (N a)) (H : ℝ≥0)
    (m : ℕ) (ω : Ω) (j : Fin 12) :
    j ∈ literalWords E a word H m ω ↔
      ∃ k < m, 12 ≤ ((E.observed.records H ω a false).val.val k).1 ∧
        ((E.observed.records H ω a false).val.val k).2 = Sum.inl (word j) := by
  classical
  simp only [literalWords, Finset.mem_filter, Finset.mem_univ, true_and]

theorem literalWords_zero (a : A) (word : Fin 12 → Fin (N a)) (H : ℝ≥0) (ω : Ω) :
    literalWords E a word H 0 ω = ∅ := by
  classical
  ext j
  simp [literalWords]

/-- Exact prefix update, for every earlier success, repeat, intrusion or
failed candidate history. No successful itinerary is a premise. -/
theorem literalWords_succ (a : A) (word : Fin 12 → Fin (N a)) (H : ℝ≥0) (m : ℕ) (ω : Ω) :
    literalWords E a word H (m + 1) ω = literalWords E a word H m ω ∪
      Finset.univ.filter (fun j ↦ 12 ≤ ((E.observed.records H ω a false).val.val m).1 ∧
        ((E.observed.records H ω a false).val.val m).2 = Sum.inl (word j)) := by
  classical
  ext j
  simp only [literalWords_mem, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨k, hk, he⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with h | rfl
    · exact Or.inl ⟨k, h, he⟩
    · exact Or.inr he
  · rintro (⟨k, hk, he⟩ | he)
    · exact ⟨k, Nat.lt_succ_of_lt hk, he⟩
    · exact ⟨m, Nat.lt_succ_self m, he⟩

theorem literalWords_correct_branch (a : A) (word : Fin 12 → Fin (N a))
    (hw : Function.Injective word) (H : ℝ≥0) (m : ℕ) (ω : Ω) (j : Fin 12)
    (ht : 12 ≤ ((E.observed.records H ω a false).val.val m).1)
    (he : ((E.observed.records H ω a false).val.val m).2 = Sum.inl (word j)) :
    literalWords E a word H (m + 1) ω = insert j (literalWords E a word H m ω) := by
  classical
  rw [literalWords_succ]
  ext l
  simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
    ht, true_and, he, Sum.inl.injEq, hw.eq_iff, Finset.mem_insert]
  tauto

theorem literalWords_intrusion_branch (a : A) (word : Fin 12 → Fin (N a))
    (H : ℝ≥0) (m : ℕ) (ω : Ω)
    (he : ∀ j, ((E.observed.records H ω a false).val.val m).2 ≠ Sum.inl (word j)) :
    literalWords E a word H (m + 1) ω = literalWords E a word H m ω := by
  classical
  rw [literalWords_succ]
  simp only [he, and_false, Finset.filter_false, Finset.union_empty]

theorem literalWords_before_prompt (a : A) (word : Fin 12 → Fin (N a))
    (H : ℝ≥0) (m : ℕ) (ω : Ω)
    (ht : ((E.observed.records H ω a false).val.val m).1 < 12) :
    literalWords E a word H (m + 1) ω = literalWords E a word H m ω := by
  classical
  rw [literalWords_succ]
  simp only [not_le.mpr ht, false_and, Finset.filter_false, Finset.union_empty]

theorem literalWords_missing_branch (a : A) (word : Fin 12 → Fin (N a))
    (H : ℝ≥0) (m : ℕ) (ω : Ω)
    (he : ((E.observed.records H ω a false).val.val m).2 = Sum.inr ()) :
    literalWords E a word H (m + 1) ω = literalWords E a word H m ω :=
  literalWords_intrusion_branch E a word H m ω (fun _ ↦ by rw [he]; exact Sum.inr_ne_inl)

theorem literalWords_repeat_branch (a : A) (word : Fin 12 → Fin (N a))
    (hw : Function.Injective word) (H : ℝ≥0) (m : ℕ) (ω : Ω) (j : Fin 12)
    (prior : j ∈ literalWords E a word H m ω)
    (ht : 12 ≤ ((E.observed.records H ω a false).val.val m).1)
    (he : ((E.observed.records H ω a false).val.val m).2 = Sum.inl (word j)) :
    literalWords E a word H (m + 1) ω = literalWords E a word H m ω := by
  rw [literalWords_correct_branch E a word hw H m ω j ht he, Finset.insert_eq_of_mem prior]

/-- The complete literal test recall event, including every native slot
in [12,32]. Display-period answers remain recorded and are not scored. -/
def literalRecall (a : A) (word : Fin 12 → Fin (N a)) (j : Fin 12) : Set Ω :=
  {ω | ∃ k, 12 ≤ ((E.observed.records 32 ω a false).val.val k).1 ∧
    ((E.observed.records 32 ω a false).val.val k).2 = Sum.inl (word j)}

theorem literalRecall_measurable (a : A) (word : Fin 12 → Fin (N a)) (j : Fin 12) :
    MeasurableSet (literalRecall E a word j) := by
  have hm (k : ℕ) : Measurable fun ω ↦ (E.observed.records 32 ω a false).val.val k :=
    (measurable_pi_apply k).comp (measurable_subtype_coe.comp
      (measurable_subtype_coe.comp ((measurable_pi_apply false).comp
        ((measurable_pi_apply a).comp ((E.observed.measurable_records 32).mono (ℱ.le 32) le_rfl)))))
  change MeasurableSet {ω | ∃ k, _}
  convert MeasurableSet.iUnion (fun k ↦
    (measurableSet_le (measurable_const : Measurable (fun _ : Ω ↦ (12 : ℝ)))
      (measurable_fst.comp (hm k))).inter
      ((measurable_snd.comp (hm k)) (measurableSet_singleton (Sum.inl (word j))))) using 1
  ext ω
  simp

/-- After the actual refractory index bound the prefix score equals the
entire literal record, rather than only bounding its number of events. -/
theorem literalWords_complete (a : A) (word : Fin 12 → Fin (N a)) (m : ℕ)
    (hm : ⌊(32 : ℝ) / (E.observed.member a).pause false⌋₊ + 1 ≤ m) (ω : Ω) (j : Fin 12) :
    j ∈ literalWords E a word 32 m ω ↔ ω ∈ literalRecall E a word j := by
  rw [literalWords_mem]
  constructor
  · rintro ⟨k, _, hk⟩
    exact ⟨k, hk⟩
  · rintro ⟨k, hk⟩
    have hk' := hk.2
    rw [native_clock_record] at hk'
    cases he : ((nativeClock E a 32 ω false).search k).event with
    | none => simp only [he, emptyActionSlot, Sum.inr_ne_inl] at hk'
    | some q =>
      have hi := native_event_index_cap (nativeClock E a 32 ω false) he
      exact ⟨k, (Nat.lt_succ_of_le hi).trans_le hm, hk⟩

end
end MindFormal.A897RecallCompletion
