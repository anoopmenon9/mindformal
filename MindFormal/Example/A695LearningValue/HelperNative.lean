import MindFormal.Example.A695LearningValue.HelperMargins

set_option linter.style.header false
set_option linter.style.longLine false

namespace MindFormal.A695LearningValue
noncomputable section
open Set MeasureTheory OverlapSource
open scoped NNReal BigOperators

variable {Ω : Type*} [MeasurableSpace Ω]

def helperRun (dual : Bool) (G : EquationGround Ω Sources) (hG : CompletedEquationGround G) (ω : Ω) :=
  run (completeProgram helperBank (helperTail dual))
    (complete_program_nonnegative helperBank _ (helper_tail_nonnegative dual)) G hG ω

theorem run_helper_input (dual : Bool) (G : EquationGround Ω Sources)
    (hG : CompletedEquationGround G) (ω : Ω)
    (hg : (experiment (completeProgram helperBank (helperTail dual))
      (complete_program_nonnegative helperBank _ (helper_tail_nonnegative dual)) G hG).own.data.toPhysicalNoiseData.Good ω)
    (t : HorizonTime H) :
    (helperRun dual G hG ω).input (trainEnd helperBank + t) = helperInput dual t := by
  have ha := (training_duration_bounds helperBank).1
  unfold helperRun
  rw [run_input _ _ G hG ω hg _ (by linarith [t.property.1])]
  change calendarInput (training helperBank ++ helperTail dual) (trainEnd helperBank + t) = _
  by_cases ht : (t : ℝ) = 0
  · rw [ht, add_zero]
    have he : elapsed (training helperBank) = trainEnd helperBank := rfl
    rw [calendar_prefix (training helperBank) (helperTail dual) ⟨ha, by rw [he]⟩]
    rw [final_blank_input helperBank _ ⟨by rw [training_end_split]; linarith [L_pos], le_rfl⟩]
    simp [helperInput]
  · have htpos : 0 < (t : ℝ) := lt_of_le_of_ne t.property.1 (Ne.symm ht)
    rw [show trainEnd helperBank = elapsed (training helperBank) from rfl,
      calendar_tail (training helperBank) (helperTail dual)
        (fun s hs ↦ (training_stage_positive helperBank s hs).1.le) htpos]
    simp only [helperInput, ite_eq_right (not_le_of_gt htpos)]

structure HelperRealization (dual : Bool) (G : EquationGround Ω Sources)
    (hG : CompletedEquationGround G) (ω : Ω) : Prop where
  original : OriginalOwnRun (completeProgram helperBank (helperTail dual))
    (complete_program_nonnegative helperBank _ (helper_tail_nonnegative dual)) G hG ω
  taught : Taught helperBank (helperRun dual G hG ω)
  driver : DriverBound (helperRun dual G hG ω) Htot
  input : ∀ t : HorizonTime H,
    (helperRun dual G hG ω).input (trainEnd helperBank + t) = helperInput dual t
  writer : ∀ t ∈ Icc (trainEnd helperBank) (trainEnd helperBank + H), ∀ l,
    |mindRelation ((helperRun dual G hG ω).state t) (receiver l) (sender l) - helperBank.weight l| < gamma
  activity : ∀ t : HorizonTime H,
    ‖mindActivity ((helperRun dual G hG ω).state (trainEnd helperBank + t)) -
      (helperReference dual).path t‖ < epsX

theorem helper_event (dual : Bool) (G : EquationGround Ω Sources) (hG : CompletedEquationGround G) :
    ∃ good : Set Ω, MeasurableSet good ∧ 1 - zeta ≤ G.μ.real good ∧
      ∀ ω ∈ good, HelperRealization dual G hG ω := by
  obtain ⟨good, hm, hp, hgood⟩ := teaching_event helperBank (helperTail dual)
    (helper_tail_nonnegative dual) G hG
  refine ⟨good, hm, by linarith [show 0 ≤ zeta by norm_num [zeta]], ?_⟩
  intro ω hω
  obtain ⟨ho, ht, hξ, hg⟩ := hgood ω hω
  let X := helperRun dual G hG ω
  have hd : X.data = (mind noise).drift := rfl
  have hT : trainEnd helperBank + H ≤ Htot := by
    have hh := (training_duration_bounds helperBank).2
    dsimp [Htot]
    linarith
  have hin (t : HorizonTime H) : X.input (trainEnd helperBank + t) = helperInput dual t :=
    run_helper_input dual G hG ω hg t
  have hunit (t : ℝ) (ht' : t ∈ Ioo (trainEnd helperBank) (trainEnd helperBank + H)) (j : Fin 18) :
      X.input t j ∈ Icc (0 : ℝ) 1 := by
    let τ : HorizonTime H := ⟨t - trainEnd helperBank, by constructor <;> linarith [ht'.1, ht'.2]⟩
    have he : trainEnd helperBank + (τ : ℝ) = t := by dsimp [τ]; ring
    rw [← he, hin τ]
    exact helper_input_bounds dual τ j
  have hrows := test_rows_control X hd helperBank ht hξ hT hunit
  have hactivity := test_activity_control X hd helperBank ht hξ hT
    (helperInput dual) (helperReference dual) hunit hin
  exact ⟨ho, ht, hξ, hin, hrows, fun t ↦ (hactivity t).2⟩

def helperRead : HorizonTime H := ⟨7, by norm_num [H]⟩

theorem helper_read_reference (dual : Bool) (i : Fin 18) :
    (helperReference dual).path helperRead i = helperPostFlow dual 5 i := by
  rw [show helperPostFlow dual 5 = helperPost dual ⟨5, by norm_num [helperCut, H]⟩ from
    Set.IccExtend_val (by norm_num [helperCut, H]) (helperPost dual) ⟨5, by norm_num [helperCut, H]⟩]
  have he : shiftTime helperCut ⟨5, by norm_num [helperCut, H]⟩ = helperRead := by
    apply Subtype.ext
    norm_num [shiftTime, helperCut, helperRead]
  change (helperReference dual).path helperRead i =
    (helperReference dual).path (shiftTime helperCut ⟨5, by norm_num [helperCut, H]⟩) i
  rw [he]

def helperHolding (dual : Bool) (G : EquationGround Ω Sources)
    (hG : CompletedEquationGround G) (j : Fin 9) : Set Ω :=
  {ω | ∀ b : Fin 2, 9 / 100 ≤ mindActivity
    ((helperRun dual G hG ω).state (trainEnd helperBank + 7)) (named j b)}

theorem helper_holding_measurable (dual : Bool) (G : EquationGround Ω Sources)
    (hG : CompletedEquationGround G) (j : Fin 9) : MeasurableSet (helperHolding dual G hG j) := by
  let E := experiment (completeProgram helperBank (helperTail dual))
    (complete_program_nonnegative helperBank _ (helper_tail_nonnegative dual)) G hG
  let t : ℝ≥0 := ⟨trainEnd helperBank + 7, by linarith [(training_duration_bounds helperBank).1]⟩
  have hm (b : Fin 2) : Measurable (fun ω ↦ mindActivity
      ((helperRun dual G hG ω).state (trainEnd helperBank + 7)) (named j b)) := by
    exact ((Readiness.activity_adapted E (named j b)) t).measurable.mono
      (G.filtration.le _) le_rfl
  convert MeasurableSet.iInter (fun b ↦ measurableSet_le
    (measurable_const : Measurable (fun _ : Ω ↦ (9 / 100 : ℝ))) (hm b)) using 1
  ext ω
  simp [helperHolding]

theorem helper_actual_error (dual : Bool) (G : EquationGround Ω Sources)
    (hG : CompletedEquationGround G) {ω : Ω} (hr : HelperRealization dual G hG ω)
    (t : HorizonTime H) (i : Fin 18) :
    |mindActivity ((helperRun dual G hG ω).state (trainEnd helperBank + t)) i -
      (helperReference dual).path t i| < 1 / 5000 := by
  have hc := norm_le_pi_norm (mindActivity ((helperRun dual G hG ω).state
    (trainEnd helperBank + t)) - (helperReference dual).path t) i
  have hc' : |mindActivity ((helperRun dual G hG ω).state (trainEnd helperBank + t)) i -
      (helperReference dual).path t i| ≤
      ‖mindActivity ((helperRun dual G hG ω).state (trainEnd helperBank + t)) -
        (helperReference dual).path t‖ := by
    simpa only [Real.norm_eq_abs, Pi.sub_apply] using hc
  exact hc'.trans_lt (hr.activity t)

theorem helper_actual_verdict (dual : Bool) (G : EquationGround Ω Sources)
    (hG : CompletedEquationGround G) {ω : Ω} (hr : HelperRealization dual G hG ω) :
    (∀ b : Fin 2, 9 / 100 < mindActivity
      ((helperRun dual G hG ω).state (trainEnd helperBank + 2)) (named 0 b)) ∧
    (ω ∈ helperHolding dual G hG 0 ↔ dual = true) ∧
    (dual = true → ω ∈ helperHolding dual G hG 1) := by
  have hnamed0 (b : Fin 2) : (named 0 b).val < 2 := by have hb := b.isLt; dsimp [named]; omega
  constructor
  · intro b
    have he := (abs_lt.mp (helper_actual_error dual G hG hr helperCut (named 0 b))).1
    rw [helper_at_two, helper_cue_active helperCut (named 0 b) (hnamed0 b)] at he
    change -(1 / 5000 : ℝ) < mindActivity _ _ - (91 / 300) * (1 - Real.exp (-2)) at he
    simp only [helperCut] at he
    linarith [helper_exp_two]
  constructor
  · cases dual
    · constructor
      · intro hh
        have he := (abs_lt.mp (helper_actual_error false G hG hr helperRead (named 0 0))).2
        rw [helper_read_reference] at he
        simp only [helperRead] at he
        have hb := helper_alone_read (named 0 0) (hnamed0 0)
        have hh0 := hh 0
        change 9 / 100 ≤ mindActivity ((helperRun false G hG ω).state (trainEnd helperBank + 7)) (named 0 0) at hh0
        linarith
      · intro hf
        contradiction
    · constructor
      · intro _
        rfl
      · intro _ b
        have he := (abs_lt.mp (helper_actual_error true G hG hr helperRead (named 0 b))).1
        rw [helper_read_reference] at he
        simp only [helperRead] at he
        have hb := helper_dual_read (named 0 b) (hnamed0 b)
        change -(1 / 5000 : ℝ) < mindActivity _ _ - helperPostFlow true 5 (named 0 b) at he
        linarith
  · intro hdual
    subst dual
    intro b
    have hn : named 1 b = 2 ∨ named 1 b = 3 := by fin_cases b <;> decide
    have hb : 1 / 10 < helperPostFlow true 5 (named 1 b) := by
      rcases hn with h | h
      · rw [h]
        exact helper_D_after_two (by norm_num [helperCut, H])
      · rw [h, ← helper_post_flow_D_equal true 5]
        exact helper_D_after_two (by norm_num [helperCut, H])
    have he := (abs_lt.mp (helper_actual_error true G hG hr helperRead (named 1 b))).1
    rw [helper_read_reference] at he
    simp only [helperRead] at he
    change -(1 / 5000 : ℝ) < mindActivity _ _ - helperPostFlow true 5 (named 1 b) at he
    linarith

end
end MindFormal.A695LearningValue
