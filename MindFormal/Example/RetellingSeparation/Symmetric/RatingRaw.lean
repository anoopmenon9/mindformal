import MindFormal.Example.RetellingSeparation.Symmetric.Preparation
import MindFormal.Example.RetellingSeparation.Symmetric.RatingInput
import MindFormal.Example.RetellingSeparation.Symmetric.ReadingPrediction
import MindFormal.Example.RetellingSeparation.Symmetric.HighMotors
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.RetellingSeparation.Symmetric
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

theorem rating_calendar_choice (b second : Bool) {t : ℝ}
    (ht : t ∈ Icc (ratingTime second - questionLength) (ratingTime second)) :
    calendarChoice b t = ratingPrompt second := by
  have hb := rating_phase_bounds second ht
  have h150 : ¬t < 150 := by linarith [hb.1]
  cases second with
  | false =>
    have h250 : t < 250 := by simpa only [ratingTime,Bool.false_eq_true,ite_false] using
      (ht.2.trans_lt (by norm_num [ratingTime] : ratingTime false < 250))
    simp [calendarChoice,h150,h250,ratingPrompt]
  | true =>
    have hq : questionLength < 1 := by norm_num [questionLength,epsilon]
    have h250 : ¬t < 250 := by
      have hh : 300-questionLength ≤ t := ht.1
      linarith
    simp [calendarChoice,h150,h250,ratingPrompt]

theorem ratingPrompt_background (second : Bool) :
    background (ratingPrompt second) ∧ ¬ratingMotor (ratingPrompt second) := by
  cases second <;> norm_num [ratingPrompt,background,ratingMotor,promptOne,promptTwo,
    event,original,replacement,highOne,lowOne,highTwo,lowTwo]

variable {Ω : Type*} [MeasurableSpace Ω]
variable (s : ℝ) (hs : 0 < s) (G : EquationGround Ω Sources)
  (hG : CompletedEquationGround G) (use : Use) (sourceQuery high : Bool) (ω : Ω)
local notation "ℰ" => experiment s hs G hG use sourceQuery high preparation
local notation "ℛ" => StateExperiment.supportHistory ℰ ω
local notation "J" => transformed s hs G hG use sourceQuery high ω

theorem rating_motor_raw
    (hω : (ℰ).own.data.toPhysicalNoiseData.Good ω)
    (hb : ∀ t ≤ horizon, ∀ c, |(ℛ).driver t c| ≤ innovationAllowance)
    (hu : use = Use.original ∨ use = Use.replacement ∨ use = Use.none)
    (t : ℝ) (ht : t ∈ Icc (102 : ℝ) horizon) (i : Contents) (hi : ratingMotor i) :
    |actualRaw s hs G hG use sourceQuery high ω t i-
      ((ℛ).x t (motorBase i)+3*(ℛ).x t (motorPrompt i)-1)| < errorBudget/2 := by
  have hp := background_reading_prediction s hs G hG use sourceQuery high ω hω hb hu t ht i
    (ratingMotor_background hi)
  rw [initial_inactive_motor ((ℛ).x t) i hi] at hp
  have hfocus := complete_native_focus s hs G hG use sourceQuery high ω hω hb hu
  have ht0 : t ∈ Icc (0 : ℝ) horizon := ⟨by linarith [ht.1],ht.2⟩
  have hu0 := motor_input_zero s hs G hG use sourceQuery high ω hω t ht0.1 i hi
  have hq0 : (ℛ).pulse t i = 0 := by rw [hfocus t ht0 i,ite_eq_right (ratingMotor_background hi).1]
  unfold actualRaw
  rw [hu0,hq0]
  simp only [drive,zero_add,zero_mul,zero_sub]
  convert hp using 1 ; congr 1 ; ring

theorem rating_prompt_value
    (hω : (ℰ).own.data.toPhysicalNoiseData.Good ω)
    (hb : ∀ t ≤ horizon, ∀ c, |(ℛ).driver t c| ≤ innovationAllowance)
    (second : Bool) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) horizon) :
    |(ℛ).v t (ratingPrompt second) 0 ()| ≤ innovationAllowance := by
  have hp : preparedPresence (ratingPrompt second) = 0 := by
    cases second <;> norm_num
      [ratingPrompt,preparedPresence,promptOne,promptTwo,cue,original,replacement]
  have hi : initialValue (ratingPrompt second) = 0 := by
    cases second <;> norm_num [ratingPrompt,initialValue,promptOne,promptTwo,event]
  rw [zero_presence_values s hs G hG use sourceQuery high ω hω hb t ht (ratingPrompt second)
    hp,hi,zero_add]
  exact hb t.toNNReal (Real.toNNReal_le_iff_le_coe.mpr ht.2) _

theorem rating_prompt_J
    (hω : (ℰ).own.data.toPhysicalNoiseData.Good ω)
    (hb : ∀ t ≤ horizon, ∀ c, |(ℛ).driver t c| ≤ innovationAllowance)
    (hu : use = Use.original ∨ use = Use.replacement ∨ use = Use.none)
    (second : Bool) {a : Contents}
    (he : (((ℛ).native horizon false).search (ratingIndex second - 1)).event =
      some (ratingTime second - 100, a))
    (t : ℝ) (ht : t ∈ Icc (ratingTime second - questionLength) (ratingTime second)) :
    9-errorBudget ≤ J t (ratingPrompt second) ∧ J t (ratingPrompt second) ≤ 9+errorBudget := by
  have hphase := rating_phase_bounds second ht
  have ht0 : t ∈ Icc (0 : ℝ) horizon := ⟨by linarith [hphase.1],hphase.2.1⟩
  have ht102 : t ∈ Icc (102 : ℝ) horizon := ⟨by linarith [hphase.1],hphase.2.1⟩
  have hbg := ratingPrompt_background second
  have hp := background_reading_prediction s hs G hG use sourceQuery high ω hω hb hu t ht102
    (ratingPrompt second) hbg.1
  rw [initial_inactive_nonmotor ((ℛ).x t) (ratingPrompt second) hbg.1 hbg.2,sub_zero] at hp
  have hinput := actual_rating_input s hs G hG use sourceQuery high ω hω second he t ht
  have hprE : ratingPrompt second ≠ event := hbg.1.1
  have hprP : ratingPrompt second ≠ primary := by
    cases second <;> norm_num [ratingPrompt,promptOne,promptTwo,primary]
  have hu10 : (ℛ).input t (ratingPrompt second) = 10 := by
    rw [hinput]
    simp [ratingInput,blankInput,hprE,hprP]
  have hfocus := complete_native_focus s hs G hG use sourceQuery high ω hω hb hu
  have hq0 : (ℛ).pulse t (ratingPrompt second) = 0 := by rw [hfocus t ht0 _,ite_eq_right hprE]
  have hv := rating_prompt_value s hs G hG use sourceQuery high ω hω hb second t ht0
  have hm0 : 0 ≤ Saturation.magnitude ((ℛ).v t (ratingPrompt second) 0 ()) :=
    (Saturation.ratio_bounds (abs_nonneg _)).1
  have hm : Saturation.magnitude ((ℛ).v t (ratingPrompt second) 0 ()) ≤ innovationAllowance := by
    apply le_trans _ hv
    unfold Saturation.magnitude Saturation.ratio
    exact div_le_self (abs_nonneg _) (by linarith [abs_nonneg ((ℛ).v t (ratingPrompt second) 0 ())])
  have hd : 10 ≤ drive ((ℛ).input t (ratingPrompt second)) ((ℛ).pulse t (ratingPrompt second))
      (mindValue ((ℛ).state t) (ratingPrompt second)) ∧
      drive ((ℛ).input t (ratingPrompt second)) ((ℛ).pulse t (ratingPrompt second))
        (mindValue ((ℛ).state t) (ratingPrompt second)) ≤ 10+innovationAllowance := by
    rw [hu10,hq0]
    change 10 ≤ (10+0)*(1+Saturation.magnitude ((ℛ).v t (ratingPrompt second) 0 ())/10) ∧
      (10+0)*(1+Saturation.magnitude ((ℛ).v t (ratingPrompt second) 0 ())/10) ≤ _
    constructor <;> linarith
  have hn : innovationAllowance < errorBudget/2 := by norm_num
    [innovationAllowance,errorBudget,epsilon]
  have hr : 9-errorBudget ≤ actualRaw s hs G hG use sourceQuery high ω t (ratingPrompt second) ∧
      actualRaw s hs G hG use sourceQuery high ω t (ratingPrompt second) ≤ 9+errorBudget := by
    unfold actualRaw
    exact ⟨by linarith [(abs_lt.mp hp).1],by linarith [(abs_lt.mp hp).2]⟩
  exact ⟨hr.1.trans (le_max_left _ _),max_le hr.2 (by norm_num [errorBudget,epsilon])⟩

theorem rating_event_J
    (hω : (ℰ).own.data.toPhysicalNoiseData.Good ω)
    (hb : ∀ t ≤ horizon, ∀ c, |(ℛ).driver t c| ≤ innovationAllowance)
    (hu : use = Use.original ∨ use = Use.replacement ∨ use = Use.none)
    (t : ℝ) (ht : t ∈ Icc (102 : ℝ) horizon) :
    21 ≤ J t event ∧ J t event ≤ 211/10 := by
  have ht0 : t ∈ Icc (0 : ℝ) horizon := ⟨by linarith [ht.1],ht.2⟩
  have hfocus := complete_native_focus s hs G hG use sourceQuery high ω hω hb hu
  have hd := event_drive_at_focus s hs G hG use sourceQuery high ω hω hb t ht0 (hfocus t ht0)
  change 22049/1000 ≤ drive ((ℛ).input t event) ((ℛ).pulse t event) (mindValue ((ℛ).state t)
    event) ∧
    drive ((ℛ).input t event) ((ℛ).pulse t event) (mindValue ((ℛ).state t) event) ≤ 22051/1000 at hd
  have hp := abs_lt.mp (core_reading_prediction s hs G hG use sourceQuery high ω hω hb hu t ht
    event (Or.inl rfl))
  have hn : errorBudget/100 < (1/1000 : ℝ) := by norm_num [errorBudget,epsilon]
  have hr : 21 ≤ actualRaw s hs G hG use sourceQuery high ω t event ∧
      actualRaw s hs G hG use sourceQuery high ω t event ≤ 211/10 := by
    unfold actualRaw
    exact ⟨by linarith,by linarith⟩
  exact ⟨hr.1.trans (le_max_left _ _),max_le hr.2 (by norm_num)⟩

end
end MindFormal.RetellingSeparation.Symmetric
