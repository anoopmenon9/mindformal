import MindFormal.Run.FiniteClockUniqueness
import MindFormal.Run.CoupledMeasurability
set_option linter.style.header false

/-! Measurability of finite-clock assembly. The prescribed-response record
map is the named input. Coupled histories and the stopping index are proved
measurable, rather than supplied as hypotheses. -/
namespace MindFormal.FiniteClocks
noncomputable section
open Set MeasureTheory
attribute [local instance] Classical.propDecidable
variable {K : Type*} [Fintype K] [Nonempty K]

/-- A count advances exactly at its native hit, including the no-hit case. -/
theorem finite_stepCount_hit {H : ℝ} {N : K → ℕ} {E : Type*} [TopologicalSpace E]
    {F : Flow K H N E} (P : Prefix F) (c : K) :
    P.stepCount c = if nativeHitTime ((F.schedule P.history c).search (P.count c)) =
      P.nextValue then P.count c + 1 else P.count c := by
  unfold Prefix.stepCount nativeAdvance
  cases he : ((F.schedule P.history c).search (P.count c)).event with
  | none =>
    have hne : H+1 ≠ P.nextValue := by linarith [(finite_next_bounds P).2]
    simp [he, nativeHitTime, hne]
  | some p =>
    have hi : (∃ i, p = (P.nextValue, i)) ↔ p.1 = P.nextValue := by
      constructor
      · rintro ⟨i, hi⟩; exact congrArg Prod.fst hi
      · intro ht; exact ⟨p.2, Prod.ext ht rfl⟩
    simp only [he, Option.some.injEq, hi, nativeHitTime, Option.elim_some]

def PrefixMeasurable {Ω : Type*} [MeasurableSpace Ω]
    {H : ℝ} {N : K → ℕ} {E : Type*} [TopologicalSpace E]
    (F : Ω → Flow K H N E) (P : ∀ z, Prefix (F z)) : Prop :=
  Measurable (fun z ↦ (P z).history) ∧
    (∀ c, Measurable (fun z ↦ (P z).count c)) ∧ Measurable (fun z ↦ ((P z).time : ℝ))

variable {Ω : Type*} [MeasurableSpace Ω]
    {H : ℝ} {N : K → ℕ} {E : Type*} [TopologicalSpace E]

theorem finite_next_measurable (F : Ω → Flow K H N E)
    (hrecords : ∀ c, Measurable (fun p : Ω × Histories K N ↦
      nativeActionHistory ((F p.1).schedule p.2 c)))
    (P : ∀ z, Prefix (F z)) (hP : PrefixMeasurable F P) :
    Measurable (fun z ↦ (P z).nextValue) := by
  classical
  have hh (c : K) : Measurable (fun z ↦
      nativeHitTime (((F z).schedule (P z).history c).search ((P z).count c))) := by
    have hs := history_slot_measurable.comp
      (((hrecords c).comp (measurable_id.prodMk hP.1)).prodMk (hP.2.1 c))
    simpa only [Function.comp_def, id_eq, native_history_slot_time] using
      (historySlotTime_measurable H).comp hs
  have hc : Continuous (fun v : K → ℝ ↦
      Finset.univ.inf' Finset.univ_nonempty v) :=
    Continuous.finset_inf'_apply _ (fun c _ ↦ continuous_apply c)
  exact measurable_const.min (hc.measurable.comp (Measurable.of_eval hh))

theorem finite_step_measurable (F : Ω → Flow K H N E)
    (hrecords : ∀ c, Measurable (fun p : Ω × Histories K N ↦
      nativeActionHistory ((F p.1).schedule p.2 c)))
    (P : ∀ z, Prefix (F z)) (hP : PrefixMeasurable F P) :
    PrefixMeasurable F (fun z ↦ (P z).step) := by
  classical
  have hn := finite_next_measurable F hrecords P hP
  have hfull (c : K) := (hrecords c).comp (measurable_id.prodMk hP.1)
  have hcount (c : K) : Measurable (fun z ↦ (P z).stepCount c) := by
    have hhit := (historySlotTime_measurable H).comp
      (history_slot_measurable.comp ((hfull c).prodMk (hP.2.1 c)))
    simp only [Function.comp_def, id_eq, native_history_slot_time] at hhit
    have hm : Measurable (fun z ↦ if
        nativeHitTime (((F z).schedule (P z).history c).search ((P z).count c)) =
          (P z).nextValue then (P z).count c + 1 else (P z).count c) :=
      ((hP.2.1 c).add (measurable_const (a := 1))).ite
      (measurableSet_eq_fun hhit hn) (hP.2.1 c)
    simpa only [← finite_stepCount_hit] using hm
  refine ⟨?_, hcount, hn⟩
  apply Measurable.of_eval
  intro c
  apply Measurable.subtype_mk
  exact historyTake_measurable.comp ((hcount c).prodMk (hfull c))

omit [Fintype K] [Nonempty K] in
theorem finite_initial_measurable (F : Ω → Flow K H N E) :
    PrefixMeasurable F (fun z ↦ (F z).initial) := by
  exact ⟨measurable_const, fun _ ↦ measurable_const, measurable_const⟩

/-- Every finite iteration depends measurably on the parameters. -/
def Flow.iterate (F : Flow K H N E) (j : ℕ) : Prefix F :=
  (Prefix.step^[j]) F.initial

theorem finite_iterate_measurable (F : Ω → Flow K H N E)
    (hrecords : ∀ c, Measurable (fun p : Ω × Histories K N ↦
      nativeActionHistory ((F p.1).schedule p.2 c))) :
    ∀ j, PrefixMeasurable F (fun z ↦ (F z).iterate j) := by
  intro j
  induction j with
  | zero => exact finite_initial_measurable F
  | succ j ih =>
    simpa only [Flow.iterate, Function.iterate_succ_apply'] using
      finite_step_measurable F hrecords _ ih

theorem finite_horizon_exists (F : Flow K H N E) :
    ∃ j, ((F.iterate j).time : ℝ) = H := by
  obtain ⟨j, _, _, ht, _⟩ := finite_termination F.initial
  exact ⟨j, ht⟩

theorem finite_horizon_step_complete {F : Flow K H N E}
    (P : Prefix F) (ht : (P.time : ℝ) = H) :
    ∀ c, (P.step.history c).val = nativeActionHistory (F.schedule P.step.history c) := by
  have hn : P.nextValue = H := by linarith [(finite_next_bounds P).1,
    (finite_next_bounds P).2]
  intro c
  rw [P.step.records_eq c]
  apply nativePrefixHistory_complete
  cases he : ((F.schedule P.step.history c).search (P.step.count c)).event with
  | none => rfl
  | some p =>
    have hs := finite_step_next_strict P c p.1 p.2 he
    have hb := ((F.schedule P.step.history c).search (P.step.count c)).attained p.1 p.2 he
    linarith [hb.2.1]

omit [Fintype K] in
theorem finite_chosen_history_measurable [Finite K] (F : Ω → Flow K H N E)
    (hrecords : ∀ c, Measurable (fun p : Ω × Histories K N ↦
      nativeActionHistory ((F p.1).schedule p.2 c))) :
    Measurable (fun z ↦ (F z).history) := by
  let : Fintype K := Fintype.ofFinite K
  have hit := finite_iterate_measurable F hrecords
  have hm := Measurable.find
    (fun j ↦ (finite_step_measurable F hrecords _ (hit j)).1)
    (fun j ↦ measurableSet_eq_fun (hit j).2.2 (measurable_const (a := H)))
    (fun z ↦ finite_horizon_exists (F z))
  convert hm using 1
  funext z
  symm
  exact finite_history_unique (F z) _ _
    (finite_horizon_step_complete _ (Nat.find_spec (finite_horizon_exists (F z))))
    (finite_history_spec (F z))

omit [Fintype K] in
theorem finite_chosen_path_measurable [Finite K] (F : Ω → Flow K H N E)
    (hrecords : ∀ c, Measurable (fun p : Ω × Histories K N ↦
      nativeActionHistory ((F p.1).schedule p.2 c)))
    (hresponse : Measurable (fun p : Ω × Histories K N ↦ (F p.1).path p.2)) :
    Measurable (fun z ↦ (F z).path (F z).history) := by
  exact hresponse.comp (measurable_id.prodMk
    (finite_chosen_history_measurable F hrecords))

end
end MindFormal.FiniteClocks
