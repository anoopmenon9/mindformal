import MindFormal.Example.CashDirect.Box
import MindFormal.Equations.TargetLipschitz

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.CashDirect
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators

theorem inputs_eq (s : MindState Content 2 Unit Unit) (u q : Content → ℝ) (i : Content) :
    assembledInputs mind.drift u q s i = max
      (u i+small*q i+small*mindTrace s i ()+∑ j, mindRelation s i j*mindActivity s j) 0 := by
  norm_num [assembledInputs,rawInput,mind,data,RationalMind.toInstance,
    EquationInstance.drift,positivePartTransform,oneContentDriftData,small]

theorem received_error (changed : Bool) (t : ℝ) (h : FiniteActionHistory Content)
    (i : Content) :
    |feedbackInput (presentation changed) horizon
      small 0 1 2 (t,h) i-presentation changed t i| ≤ 3*small := by
  unfold feedbackInput
  simp only [add_sub_cancel_left]
  split_ifs
  · have hb := ConditionalRoutes.answerObservation_bounds 0 horizon 0 1 h
    rw [abs_mul,abs_of_nonneg (by norm_num [small]),abs_of_nonneg hb.1]
    exact (mul_le_mul_of_nonneg_left hb.2 (by norm_num [small])).trans_eq (by ring)
  · norm_num [small]

variable {Ω : Type*} [MeasurableSpace Ω]
  (G : EquationGround Ω Coord) (hG : CompletedEquationGround G)
  (changed : Bool) (ω : Ω)
local notation "R" => StateExperiment.supportHistory (experiment G hG changed) ω

theorem run_input_error (hω : GoodRun G hG changed ω) {t : ℝ}
    (ht : 0 ≤ t) (i : Content) :
    |(R).input t i-presentation changed t i| ≤ 3*small := by
  have he := constructed_input_formula (experiment G hG changed).own.data.toPhysicalNoiseData
    t.toNNReal ω
  rw [ite_eq_left hω.1] at he
  have hb := received_error changed (t.toNNReal:ℝ)
    (actionPast t.toNNReal (((R).toFinite t.toNNReal).coupledHistory false).val) i
  change (R).input t.toNNReal =
    feedbackInput (presentation changed) horizon
      small 0 1 2 ((t.toNNReal:ℝ),
        actionPast t.toNNReal (((R).toFinite t.toNNReal).coupledHistory false).val) at he
  rw [← he] at hb
  simpa only [Real.coe_toNNReal t ht] using hb

/-- The learned columns, residue, native focus and returned inputs are all
included before applying the complete-pool Lipschitz bound. -/
theorem run_support_error (hω : GoodRun G hG changed ω) {t : ℝ}
    (ht : t ∈ Icc (0:ℝ) horizon) (i : Content) :
    |(R).J t i-presentation changed t i| ≤ 1/200000000000 := by
  obtain ⟨_,hx,hr,_,_⟩ := box_arrays (hω.2 t ht).1
  have hw (i j : Content) : |mindRelation ((R).state t) i j| ≤ 1/1000000000000 := by
    have h := (hω.2 t ht).1.2.2.1 i j
    simpa only [start_arrays.2.1,sub_zero] using h
  have hq : |(R).pulse t i| ≤ 1 := by
    rcases (R).pulse_mem t i with h | h <;> simp_all
  have hp : |∑ j, mindRelation ((R).state t) i j*mindActivity ((R).state t) j| ≤
      4/1000000000000 := by
    calc
      _ ≤ ∑ j, |mindRelation ((R).state t) i j*mindActivity ((R).state t) j| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ : Content, (1/1000000000000:ℝ)*1 := Finset.sum_le_sum fun j _ ↦ by
        rw [abs_mul]
        exact mul_le_mul (hw i j) (hx j) (abs_nonneg _) (by norm_num)
      _ = _ := by norm_num [Content]
  have hraw : |(R).input t i+small*(R).pulse t i+
      small*mindTrace ((R).state t) i ()+
      (∑ j, mindRelation ((R).state t) i j*mindActivity ((R).state t) j)-
      presentation changed t i| ≤ 1/200000000000 := by
    have heq : (R).input t i+small*(R).pulse t i+
        small*mindTrace ((R).state t) i ()+
        (∑ j, mindRelation ((R).state t) i j*mindActivity ((R).state t) j)-
        presentation changed t i =
        (((R).input t i-presentation changed t i)+small*(R).pulse t i)+
          small*mindTrace ((R).state t) i ()+
          ∑ j, mindRelation ((R).state t) i j*mindActivity ((R).state t) j := by ring
    rw [heq]
    calc
      _ ≤ (|(R).input t i-presentation changed t i|+|small*(R).pulse t i|)+
          |small*mindTrace ((R).state t) i ()|+
          |∑ j, mindRelation ((R).state t) i j*mindActivity ((R).state t) j| := by
        exact (abs_add_le _ _).trans (add_le_add
          ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)) le_rfl)
      _ ≤ (3*small+small*1)+small*3+4/1000000000000 := by
        simp only [abs_mul,abs_of_nonneg (by norm_num [small] : 0 ≤ small)]
        exact add_le_add (add_le_add (add_le_add
          (run_input_error G hG changed ω hω ht.1 i)
          (mul_le_mul_of_nonneg_left hq (by norm_num [small])))
          (mul_le_mul_of_nonneg_left (hr i) (by norm_num [small]))) hp
      _ ≤ _ := by norm_num [small]
  change |assembledInputs mind.drift ((R).input t) ((R).pulse t) ((R).state t) i-
    presentation changed t i| ≤ _
  rw [inputs_eq,← max_eq_left (presentation_bounds changed t i).1]
  exact (abs_max_sub_max_le_abs _ _ 0).trans hraw

theorem run_target_error (hω : GoodRun G hG changed ω) {t : ℝ}
    (ht : t ∈ Icc (0:ℝ) horizon) (i : Content) :
    |(R).target i t-normalizedTarget (1/5) (1/10) (presentation changed t) i| ≤
      1/10000000000 := by
  have h := normalizedTarget_lipschitz (g := 1/10) (by norm_num : (0:ℝ) < 1/5)
    ((R).J t) (presentation changed t)
    (fun j ↦ (R).data.transform.nonneg _) (fun j ↦ (presentation_bounds changed t j).1) i
  have hs : (∑ j, |(R).J t j-presentation changed t j|) ≤ 4/200000000000 := by
    calc
      _ ≤ ∑ _ : Content, (1/200000000000:ℝ) :=
        Finset.sum_le_sum fun j _ ↦ run_support_error G hG changed ω hω ht j
      _ = _ := by norm_num [Content]
  have hσ : (R).data.activity.σ = 1/5 := by
    change mind.activity.σ = 1/5
    norm_num [mind,data,RationalMind.toInstance]
  have hg : (R).data.activity.g = 1/10 := by
    change mind.activity.g = 1/10
    norm_num [mind,data,RationalMind.toInstance]
  change |normalizedTarget (R).data.activity.σ (R).data.activity.g ((R).J t) i-
    normalizedTarget (1/5) (1/10) (presentation changed t) i| ≤ _
  rw [hσ,hg]
  exact h.trans ((mul_le_mul_of_nonneg_left hs (by norm_num)).trans (by norm_num))

end
end MindFormal.CashDirect
