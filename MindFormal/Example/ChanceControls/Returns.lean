import MindFormal.Example.ChanceControls.Display
import MindFormal.Run.ChanceControls.World
import MindFormal.Run.ConditionalRoutes.World
set_option linter.style.header false

/-! One selected gamble per session is paid by its actual recorded
position and the declared spinner outcome. A separate primary cost records
the act. Payments occur after the session's queries, in the same run. -/
namespace MindFormal.ChanceControls.Native
noncomputable section
open Set MeasureTheory Protocol ConditionalRoutes
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

def chosen (p : Plan) (s : Session) (i : Fin 2) (h : FiniteActionHistory Content) : Prop :=
  windowLabel (queryStart (selected p s)) (queryStart (selected p s)+1) (command i) h

def prizeReturn (p : Plan) (s : Session) (h : FiniteActionHistory Content) : ℝ :=
  ∑ i : Fin 2, if chosen p s i h ∧
      (spinner p s).val < 7+(gamble p (selected p s) i).val then
    prize (gamble p (selected p s) i) else 0

def costReturn (p : Plan) (s : Session) (h : FiniteActionHistory Content) : ℝ :=
  ∑ i : Fin 2, if chosen p s i h then 1 else 0

def returned (p : Plan) (v : ℝ × FiniteActionHistory Content) (i : Content) : ℝ :=
  ∑ s : Session, if v.1 ∈ Ioc (paymentTime s) (paymentTime s+1) then
    if i=5 then small*prizeReturn p s v.2
    else if i=6 then small*costReturn p s v.2 else 0
  else 0

def inputRead (z : Preparation) (p : Plan) (v : ℝ × FiniteActionHistory Content) :
    Content → ℝ := presentation z p v.1 + returned p v

theorem prize_return_bounds (p : Plan) (s : Session) (h : FiniteActionHistory Content) :
    0 ≤ prizeReturn p s h ∧ prizeReturn p s h ≤ 10 := by
  have hb (i : Fin 2) :
      0 ≤ (if chosen p s i h ∧ (spinner p s).val < 7+(gamble p (selected p s) i).val then
        prize (gamble p (selected p s) i) else 0) ∧
      (if chosen p s i h ∧ (spinner p s).val < 7+(gamble p (selected p s) i).val then
        prize (gamble p (selected p s) i) else 0) ≤ 5 := by
    have hh := prize_bounds (gamble p (selected p s) i)
    split_ifs <;> constructor <;> linarith
  constructor
  · exact Finset.sum_nonneg fun i _ ↦ (hb i).1
  · calc
      _ ≤ ∑ _ : Fin 2, (5 : ℝ) := Finset.sum_le_sum fun i _ ↦ (hb i).2
      _ = 10 := by norm_num

theorem cost_return_bounds (p : Plan) (s : Session) (h : FiniteActionHistory Content) :
    0 ≤ costReturn p s h ∧ costReturn p s h ≤ 2 := by
  unfold costReturn
  constructor
  · exact Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num
  · calc
      _ ≤ ∑ _ : Fin 2, (1 : ℝ) := Finset.sum_le_sum fun _ _ ↦ by split_ifs <;> norm_num
      _ = 2 := by norm_num

theorem returned_bounds (p : Plan) (v : ℝ × FiniteActionHistory Content) (i : Content) :
    0 ≤ returned p v i ∧ returned p v i ≤ 50*small := by
  have hb (s : Session) :
      0 ≤ (if v.1 ∈ Ioc (paymentTime s) (paymentTime s+1) then
        if i=5 then small*prizeReturn p s v.2
        else if i=6 then small*costReturn p s v.2 else 0 else 0) ∧
      (if v.1 ∈ Ioc (paymentTime s) (paymentTime s+1) then
        if i=5 then small*prizeReturn p s v.2
        else if i=6 then small*costReturn p s v.2 else 0 else 0) ≤ 10*small := by
    have hp := prize_return_bounds p s v.2
    have hc := cost_return_bounds p s v.2
    split_ifs <;> constructor <;> nlinarith [small_pos]
  constructor
  · exact Finset.sum_nonneg fun s _ ↦ (hb s).1
  · calc
      _ ≤ ∑ _ : Session, 10*small := Finset.sum_le_sum fun s _ ↦ (hb s).2
      _ = 50*small := by norm_num [Session]; ring

theorem input_bounds (z : Preparation) (p : Plan) (v : ℝ × FiniteActionHistory Content)
    (i : Content) : 0 ≤ inputRead z p v i ∧ inputRead z p v i ≤ 1 := by
  have hp := presentation_bounds z p v.1 i
  have hr := returned_bounds p v i
  change 0 ≤ presentation z p v.1 i + returned p v i ∧
    presentation z p v.1 i + returned p v i ≤ 1
  constructor
  · linarith
  · have he := small_lt
    linarith

theorem input_error (z : Preparation) (p : Plan) (v : ℝ × FiniteActionHistory Content)
    (i : Content) : |inputRead z p v i - displayed p v.1 i| ≤ 53*small := by
  have hr := returned_bounds p v i
  calc
    _ ≤ |presentation z p v.1 i - displayed p v.1 i| + |returned p v i| := by
      convert abs_add_le (presentation z p v.1 i - displayed p v.1 i) (returned p v i)
        using 1
      dsimp only [inputRead, Pi.add_apply]
      congr 1
      ring
    _ ≤ 3*small+50*small := add_le_add (presentation_error z p v.1 i)
      (by rw [abs_of_nonneg hr.1]; exact hr.2)
    _ = 53*small := by ring

theorem chosen_measurable (p : Plan) (s : Session) (i : Fin 2) :
    MeasurableSet {h : FiniteActionHistory Content | chosen p s i h} :=
  windowLabel_measurable _ _ _

theorem prize_return_measurable (p : Plan) (s : Session) : Measurable (prizeReturn p s) := by
  apply Finset.measurable_sum
  intro i _
  by_cases h : (spinner p s).val < 7+(gamble p (selected p s) i).val
  · simpa only [h, and_true] using
      (measurable_const.ite (chosen_measurable p s i) measurable_const :
        Measurable (fun h' : FiniteActionHistory Content ↦
          if chosen p s i h' then prize (gamble p (selected p s) i) else 0))
  · simp only [h, and_false, ite_false]
    exact measurable_const

theorem cost_return_measurable (p : Plan) (s : Session) : Measurable (costReturn p s) := by
  apply Finset.measurable_sum
  intro i _
  exact measurable_const.ite (chosen_measurable p s i) measurable_const

theorem returned_measurable (p : Plan) : Measurable (returned p) := by
  apply Measurable.of_eval
  intro i
  apply Finset.measurable_sum
  intro s _
  have hb : Measurable (fun v : ℝ × FiniteActionHistory Content ↦
      if i=5 then small*prizeReturn p s v.2
      else if i=6 then small*costReturn p s v.2 else 0) := by
    by_cases hi : i=5
    · simpa only [ite_eq_left hi, Function.comp_def] using
        ((prize_return_measurable p s).comp measurable_snd).const_mul small
    · by_cases hj : i=6
      · simpa only [ite_eq_right hi, ite_eq_left hj, Function.comp_def] using
          ((cost_return_measurable p s).comp measurable_snd).const_mul small
      · simpa only [ite_eq_right hi, ite_eq_right hj] using
          (measurable_const : Measurable (fun _ : ℝ × FiniteActionHistory Content ↦ (0 : ℝ)))
  exact hb.ite (measurableSet_Ioc.preimage measurable_fst) measurable_const

theorem input_measurable (z : Preparation) (p : Plan) : Measurable (inputRead z p) :=
  ((presentation_measurable z p).comp measurable_fst).add (returned_measurable p)

variable {Ω : Type*} [MeasurableSpace Ω]

def world (G : EquationGround Ω Coord) (z : Preparation) (p : Plan) : ConstructedWorld mind G :=
  boundedHistoryWorld mind G rfl (inputRead z p) (input_measurable z p)
    (by norm_num : (0 : ℝ) ≤ 1) (input_bounds z p)

end
end MindFormal.ChanceControls.Native
