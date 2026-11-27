import MindFormal.Example.ChanceControls.Qualification
import MindFormal.Run.SupportRecords
set_option linter.style.header false

/-! The 400 endogenous acts share one native release sequence. The
already-qualified release test is applied at its actual time, including
all rivals; quiet bounds rule it out before each following query. -/
namespace MindFormal.ChanceControls.Native
noncomputable section
open Set MeasureTheory Protocol
open scoped NNReal

theorem output_command (i : Fin 2) : mind.reads.outputs (command i) = true := by
  fin_cases i <;> rfl

theorem outputs_iff (i : Content) : mind.reads.outputs i = true ↔ i ∈ Set.range command := by
  constructor
  · intro hi
    have h : i.val < 2 := of_decide_eq_true hi
    exact ⟨⟨i.val, h⟩, Fin.ext rfl⟩
  · rintro ⟨j,rfl⟩
    exact output_command j

theorem action_bar : mind.reads.actionBar = 1/20 := by
  norm_num [mind, data, RationalMind.toInstance]

variable {Ω : Type*} [MeasurableSpace Ω]
  (G : EquationGround Ω Coord) (hG : CompletedEquationGround G)
  (z : Preparation) (p : Plan) (ω : Ω)
local notation "R" => StateExperiment.supportHistory (experiment G hG z p) ω
local notation "S" => PhysicalGlobalData.native R horizon false

theorem binary_query (hω : GoodRun G hG z p ω) (j : Trial)
    (hr : (S).release j.val ≤ queryStart j)
    (before : ∀ t, (S).release j.val ≤ t → t < queryStart j → ∀ i : Fin 2,
      (R).reads.scores false ((R).realPath t) (command i) < 1/20) :
    ∃ t ∈ Icc (queryStart j) (queryStart j+1), ∃ i : Fin 2,
      ((S).search j.val).event = some (t,command i) := by
  have hq : 0 ≤ (R).reads.guards false ((R).realPath (queryStart j+1))
      (command (position (side p j) 0)) := by
    change 0 ≤ if mind.reads.outputs (command (position (side p j) 0)) then
      (R).reads.scores false ((R).realPath (queryStart j+1))
        (command (position (side p j) 0))-mind.reads.actionBar else -1
    rw [output_command, ite_eq_left rfl, action_bar]
    linarith [qualified_deadline G hG z p ω hω j]
  obtain ⟨t,i,he,ht⟩ := native_qualified_by ((S).search j.val)
    ⟨by linarith, (by change queryStart j+1 ≤ (5000001 : ℝ); exact (query_horizon j).2.le)⟩
    (command (position (side p j) 0)) hq
  obtain ⟨hrt,_,hi⟩ := ((S).search j.val).attained t i he
  change 0 ≤ if mind.reads.outputs i then
    (R).reads.scores false ((R).realPath t) i-mind.reads.actionBar else -1 at hi
  have hm : mind.reads.outputs i = true := by
    cases h : mind.reads.outputs i
    · simp only [h, Bool.false_eq_true, ite_false] at hi
      norm_num at hi
    · rfl
  rw [hm, ite_eq_left rfl, action_bar] at hi
  obtain ⟨k,rfl⟩ := (outputs_iff i).mp hm
  have hat : queryStart j ≤ t := by
    by_contra h
    linarith [before t hrt (lt_of_not_ge h) k]
  exact ⟨t,⟨hat,ht⟩,k,he⟩

theorem native_clock (hω : GoodRun G hG z p ω) :
    ∀ j : Trial, (S).release j.val ≤ queryStart j ∧
      (∀ t, (S).release j.val ≤ t → t < queryStart j → ∀ i : Fin 2,
        (R).reads.scores false ((R).realPath t) (command i) < 1/20) ∧
      ∃ t ∈ Icc (queryStart j) (queryStart j+1), ∃ i : Fin 2,
        ((S).search j.val).event = some (t,command i) := by
  have hpause : (R).pause false = 10 := by
    change mind.pause false = 10
    norm_num [mind, data, RationalMind.toInstance]
  let P (j : Trial) : Prop :=
    (S).release j.val ≤ queryStart j ∧
      (∀ t, (S).release j.val ≤ t → t < queryStart j → ∀ i : Fin 2,
        (R).reads.scores false ((R).realPath t) (command i) < 1/20) ∧
      ∃ t ∈ Icc (queryStart j) (queryStart j+1), ∃ i : Fin 2,
        ((S).search j.val).event = some (t,command i)
  have hrec (n : ℕ) : ∀ hn : n < 400, P ⟨n,hn⟩ := by
    induction n with
    | zero =>
      intro hn
      have hr : (S).release 0 ≤ queryStart 0 := by
        rw [(S).initial_release]
        norm_num [queryStart, washStart, session]
      have hb : ∀ t, (S).release 0 ≤ t → t < queryStart 0 → ∀ i : Fin 2,
          (R).reads.scores false ((R).realPath t) (command i) < 1/20 := by
        intro t ht hta i
        rw [(S).initial_release] at ht
        exact first_quiet_score G hG z p ω hω ⟨ht,hta⟩ i
      exact ⟨hr,hb,binary_query G hG z p ω hω 0 hr hb⟩
    | succ n ih =>
      intro hn
      let j : Trial := ⟨n,by omega⟩
      let k : Trial := ⟨n+1,hn⟩
      obtain ⟨_,_,t,ht,i,he⟩ := ih (by omega)
      have hrk : (S).release (n+1) = t+10 := by
        rw [(S).next_release n t (command i) he, hpause]
      have hg := query_gap (j := j) (k := k) (by dsimp [j,k]; omega)
      have htk : (S).release (n+1) ≤ queryStart k := by
        rw [hrk]
        have htu : t ≤ queryStart j+1 := ht.2
        linarith
      have hb : ∀ u, (S).release (n+1) ≤ u → u < queryStart k → ∀ i : Fin 2,
          (R).reads.scores false ((R).realPath u) (command i) < 1/20 := by
        intro u hu huk v
        rw [hrk] at hu
        have htl : queryStart j ≤ t := ht.1
        apply between_quiet_score G hG z p ω hω (j := j) (k := k) rfl
          ⟨by linarith, huk⟩ v
      exact ⟨htk,hb,binary_query G hG z p ω hω k htk hb⟩
  intro j
  exact hrec j.val j.isLt

theorem native_records (hω : GoodRun G hG z p ω) (j : Trial) :
    ∃ t ∈ Icc (queryStart j) (queryStart j+1), ∃ i : Fin 2,
      (experiment G hG z p).supportRecord horizon false j.val ω =
        (t, Sum.inl (command i)) := by
  obtain ⟨_,_,t,ht,i,he⟩ := native_clock G hG z p ω hω j
  exact ⟨t,ht,i,((experiment G hG z p).support_record_event_iff
    horizon false j.val ω t _).mpr he⟩

end
end MindFormal.ChanceControls.Native
