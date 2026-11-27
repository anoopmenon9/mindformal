import MindFormal.Example.Overlap.HeldReference
set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false

/-! The actual 201-unit cue, positive blank retention, and endpoint of the
source experiment. Every test continues the same blank-start learner. -/
namespace MindFormal.OverlapSource
noncomputable section
open Set MeasureTheory
open scoped NNReal

def blankDuration : ℝ := Real.log (19/18)
def readDelay : ℝ := 201+blankDuration

theorem blank_duration_bounds : 0 < blankDuration ∧ blankDuration < 1 := by
  constructor
  · exact Real.log_pos (by norm_num)
  · have hh := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 19/18)
    dsimp [blankDuration]
    linarith

theorem blank_decay : Real.exp (-blankDuration) = 18/19 := by
  rw [blankDuration,Real.exp_neg,Real.exp_log (by norm_num : (0 : ℝ) < 19/18)]
  norm_num

theorem read_delay_bounds : 201 < readDelay ∧ readDelay < H := by
  have hh := blank_duration_bounds
  dsimp [readDelay,H]
  constructor <;> linarith

/-- Condition zero is alone; conditions 1,2,3 use D0,D1,D2 respectively. -/
def testCue (d : Fin 4) (A : ℝ) (i : Fin 18) : ℝ :=
  if name i = 0 then A/2 else
  if 0 < d.val ∧ name i = d.castLE (by decide : 4 ≤ 9) then 11/20 else 0

theorem test_cue_bounds (d : Fin 4) {A : ℝ} (hA : A ∈ Icc (19/20 : ℝ) (107/100))
    (i : Fin 18) : testCue d A i ∈ Icc (0 : ℝ) 1 := by
  dsimp [testCue]
  split_ifs <;> constructor <;> linarith [hA.1,hA.2]

def testTail (d : Fin 4) (A : ℝ) : List Stage := [⟨201,testCue d A⟩,⟨blankDuration,0⟩]
def testInput (d : Fin 4) (A t : ℝ) : Fin 18 → ℝ :=
  if t ≤ 0 then 0 else calendarInput (testTail d A) t

theorem test_input_measurable (d : Fin 4) (A : ℝ) : Measurable (testInput d A) :=
  Measurable.ite (measurableSet_le measurable_id measurable_const) measurable_const (calendar_measurable _)

theorem test_tail_nonnegative (d : Fin 4) {A : ℝ} (hA : A ∈ Icc (19/20 : ℝ) (107/100)) :
    ∀ s ∈ testTail d A, ∀ i, 0 ≤ s.input i := by
  intro s hs i
  simp only [testTail,List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl
  · exact (test_cue_bounds d hA i).1
  · exact le_rfl

theorem calendar_unit (ss : List Stage) (hs : ∀ s ∈ ss, ∀ i, s.input i ∈ Icc (0 : ℝ) 1)
    (t : ℝ) (i : Fin 18) : calendarInput ss t i ∈ Icc (0 : ℝ) 1 := by
  induction ss generalizing t with
  | nil => exact ⟨le_rfl,zero_le_one⟩
  | cons s ss ih =>
    dsimp only [calendarInput]
    split_ifs
    · exact hs s List.mem_cons_self i
    · exact ih (fun s hs' ↦ hs s (List.mem_cons_of_mem _ hs')) _

theorem test_input_bounds (d : Fin 4) {A : ℝ} (hA : A ∈ Icc (19/20 : ℝ) (107/100))
    (t : ℝ) (i : Fin 18) : testInput d A t i ∈ Icc (0 : ℝ) 1 := by
  dsimp only [testInput]
  split_ifs
  · exact ⟨le_rfl,zero_le_one⟩
  · apply calendar_unit
    intro s hs j
    simp only [testTail,List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl
    · exact test_cue_bounds d hA j
    · exact ⟨le_rfl,zero_le_one⟩

theorem calendar_tail (pre post : List Stage) (hp : ∀ s ∈ pre, 0 ≤ s.duration)
    {t : ℝ} (ht : 0 < t) :
    calendarInput (pre++post) (elapsed pre+t) = calendarInput post t := by
  induction pre with
  | nil => simp [elapsed]
  | cons s pre ih =>
    have hh : elapsed (s::pre) = s.duration+elapsed pre := by simp [elapsed]
    have hn := elapsed_nonnegative pre (fun s hs ↦ hp s (List.mem_cons_of_mem _ hs))
    simp only [List.cons_append,calendarInput,hh,ite_eq_right (by linarith : ¬s.duration+elapsed pre+t ≤ s.duration)]
    rw [show s.duration+elapsed pre+t-s.duration = elapsed pre+t by ring]
    exact ih (fun s hs ↦ hp s (List.mem_cons_of_mem _ hs))

variable {Ω : Type*} [MeasurableSpace Ω]

theorem run_test_input (B : Bank) (d : Fin 4) {A : ℝ}
    (hA : A ∈ Icc (19/20 : ℝ) (107/100))
    (G : EquationGround Ω Sources) (hG : CompletedEquationGround G) (ω : Ω)
    (hg : (experiment (completeProgram B (testTail d A))
      (complete_program_nonnegative B _ (test_tail_nonnegative d hA)) G hG).own.data.toPhysicalNoiseData.Good ω)
    (t : HorizonTime H) :
    (run (completeProgram B (testTail d A))
      (complete_program_nonnegative B _ (test_tail_nonnegative d hA)) G hG ω).input (trainEnd B+t) = testInput d A t := by
  have ha := (training_duration_bounds B).1
  rw [run_input _ _ G hG ω hg _ (by linarith [t.property.1])]
  change calendarInput (training B++testTail d A) (trainEnd B+t) = _
  by_cases ht : (t : ℝ) = 0
  · rw [ht,add_zero]
    have he : elapsed (training B) = trainEnd B := rfl
    rw [calendar_prefix (training B) (testTail d A) ⟨ha,by rw [he]⟩]
    rw [final_blank_input B _ ⟨by rw [training_end_split]; linarith [L_pos],le_rfl⟩]
    simp [testInput]
  · have htpos : 0 < (t : ℝ) := lt_of_le_of_ne t.property.1 (Ne.symm ht)
    rw [show trainEnd B = elapsed (training B) from rfl,
      calendar_tail (training B) (testTail d A) (fun s hs ↦ (training_stage_positive B s hs).1.le) htpos]
    simp only [testInput,ite_eq_right (not_le_of_gt htpos)]

end
end MindFormal.OverlapSource
