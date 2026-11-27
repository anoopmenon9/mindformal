import MindFormal.Example.RetellingSeparation.Symmetric.Preparation
import MindFormal.Example.RetellingSeparation.Symmetric.DelayClocks
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.RetellingSeparation.Symmetric
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

def delayNuisance : ℝ := 100000*epsilon+200000*innovationAllowance

variable {Ω : Type*} [MeasurableSpace Ω]
variable (s : ℝ) (hs : 0 < s) (G : EquationGround Ω Sources)
  (hG : CompletedEquationGround G) (use : Use) (sourceQuery high : Bool) (ω : Ω)
local notation "ℰ" => experiment s hs G hG use sourceQuery high preparation
local notation "ℛ" => StateExperiment.supportHistory ℰ ω
local notation "Q" => rowRemainder s hs G hG use sourceQuery high ω

def cueForcing (i : Contents) (t : ℝ) : ℝ :=
  (1/2)*(ℛ).data.drive ((ℛ).input t i) ((ℛ).pulse t i) (mindValue ((ℛ).state t) i)+
    (1/2)*(ℛ).x t i-(1/2)*Q t i

def cueLoss (i : Contents) (t : ℝ) : ℝ :=
  (1/2)*((ℛ).x t i+(ℛ).x t cue+epsilon*((ℛ).x t original+(ℛ).x t replacement))

theorem cueLoss_nonnegative (i : Contents) (t : ℝ) :
    0 ≤ cueLoss s hs G hG use sourceQuery high ω i t := by
  have hx (k : Contents) : 0 ≤ (ℛ).x t k := ((ℛ).realPath t).property.1 k
  unfold cueLoss
  exact mul_nonneg (by norm_num) (add_nonneg (add_nonneg (hx i) (hx cue))
    (mul_nonneg epsilon_pos.le (add_nonneg (hx original) (hx replacement))))

theorem cue_parts
    (hb : ∀ t ≤ horizon, ∀ c, |(ℛ).driver t c| ≤ innovationAllowance)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) horizon) (i : Contents) :
    assembledDrift (ℛ).data ((ℛ).input t) ((ℛ).pulse t) ((ℛ).state t) (.inl (i,cue)) =
      actualGain (ℛ) t*(cueForcing s hs G hG use sourceQuery high ω i t-
        cueLoss s hs G hG use sourceQuery high ω i t*(ℛ).W t i cue) := by
  exact cue_writer s hs G hG use sourceQuery high ω hb t ht i

theorem delay_rowRemainder
    (hω : (ℰ).own.data.toPhysicalNoiseData.Good ω)
    (hb : ∀ t ≤ horizon, ∀ c, |(ℛ).driver t c| ≤ innovationAllowance)
    (t : ℝ) (ht : t ∈ Ico (0 : ℝ) delay) (i : Contents)
    (hi : i = event ∨ i = original ∨ i = replacement) : |Q t i| ≤ delayNuisance := by
  have htH : t ∈ Icc (0 : ℝ) horizon :=
    ⟨ht.1,ht.2.le.trans (by norm_num [delay,questionLength,epsilon,horizon])⟩
  have hp := delay_prediction_bill s hs G hG use sourceQuery high ω hω hb ht.1 ht.2
    (fun v hv j ↦ delay_native_focus s hs G hG use sourceQuery high ω hω hb v
      ⟨hv.1,hv.2.trans ht.2.le⟩ j) t ⟨ht.1,le_rfl⟩ i hi
  have hx := activity_cap s hs G hG use sourceQuery high ω hb t htH
  have hcue : (ℛ).x t cue ≤ 8*innovationAllowance := by
    have h := delay_background_bound s hs G hG use sourceQuery high ω hω hb t ⟨ht.1,ht.2.le⟩ cue
      (by norm_num [background,cue,event,original,replacement])
    have hz : initialActivity cue=0 := by
      norm_num [initialActivity,cue,event,original,replacement,acknowledgement]
    simpa only [hz,zero_mul,zero_add] using h
  let X := (ℛ).x t cue+epsilon*((ℛ).x t original+(ℛ).x t replacement)
  have hX0 : 0 ≤ X := add_nonneg (hx cue).1
    (mul_nonneg epsilon_pos.le (add_nonneg (hx original).1 (hx replacement).1))
  have hX : X ≤ 8*innovationAllowance+epsilon*(202/100) := by
    dsimp only [X]
    nlinarith [(hx original).2,(hx replacement).2,epsilon_pos]
  have hw := cue_relation_bound s hs G hG use sourceQuery high ω hb t htH i
  have hprod : |(ℛ).W t i cue*X| ≤ 11000*(8*innovationAllowance+epsilon*(202/100)) := by
    rw [abs_mul,abs_of_nonneg hX0]
    exact mul_le_mul hw.le hX hX0 (by norm_num)
  have heq : Q t i=(∑ k,(ℛ).W t i k*(ℛ).x t k)-(ℛ).W t i cue*X := by
    have h := prediction_reduction s hs G hG use sourceQuery high ω t i
    change _=(ℛ).W t i cue*X+Q t i at h
    linarith
  rw [heq]
  exact (abs_sub _ _).trans ((add_le_add hp hprod).trans (by
    unfold delayNuisance
    nlinarith [epsilon_pos,allowance_pos]))

theorem delay_detail_drive
    (hω : (ℰ).own.data.toPhysicalNoiseData.Good ω)
    (hb : ∀ t ≤ horizon, ∀ c, |(ℛ).driver t c| ≤ innovationAllowance)
    (t : ℝ) (ht : t ∈ Ico (0 : ℝ) delay) (i : Contents)
    (hi : i = original ∨ i = replacement) (hu : ordinaryInput use t i = 5) :
    5 ≤ (ℛ).data.drive ((ℛ).input t i) ((ℛ).pulse t i) (mindValue ((ℛ).state t) i) ∧
      (ℛ).data.drive ((ℛ).input t i) ((ℛ).pulse t i) (mindValue ((ℛ).state t) i) ≤ 5001/1000 := by
  have htH : t ∈ Icc (0 : ℝ) horizon :=
    ⟨ht.1,ht.2.le.trans (by norm_num [delay,questionLength,epsilon,horizon])⟩
  have hv := receiver_value_bound s hs G hG use sourceQuery high ω hω hb t htH i hi
  have hsat := magnitude_le_abs ((ℛ).v t i 0 ())
  have hs0 := (Saturation.ratio_bounds (abs_nonneg ((ℛ).v t i 0 ()))).1
  change 0 ≤ Saturation.magnitude ((ℛ).v t i 0 ()) at hs0
  have hp : (ℛ).pulse t i=0 := by
    rw [delay_native_focus s hs G hG use sourceQuery high ω hω hb t ⟨ht.1,ht.2.le⟩ i]
    rcases hi with rfl | rfl <;> norm_num [original,replacement,event]
  rw [delay_detail_input s hs G hG use sourceQuery high ω hω ht.2 t ⟨ht.1,le_rfl⟩ i hi,hu,hp]
  change 5 ≤ drive 5 0 (mindValue ((ℛ).state t) i) ∧
    drive 5 0 (mindValue ((ℛ).state t) i) ≤ 5001/1000
  norm_num only [drive]
  change 5 ≤ 5*(1+Saturation.magnitude ((ℛ).v t i 0 ())/10) ∧
    5*(1+Saturation.magnitude ((ℛ).v t i 0 ())/10) ≤ 5001/1000
  have hnum : 6*epsilon+innovationAllowance < (1/1000 : ℝ) := by
    norm_num [epsilon,innovationAllowance]
  constructor <;> linarith

theorem delay_used_parts
    (hω : (ℰ).own.data.toPhysicalNoiseData.Good ω)
    (hb : ∀ t ≤ horizon, ∀ c, |(ℛ).driver t c| ≤ innovationAllowance)
    (t : ℝ) (ht : t ∈ Ico (0 : ℝ) delay) (i : Contents)
    (hi : (use = Use.original ∧ i = original) ∨ (use = Use.replacement ∧ i = replacement)) :
    2499/1000 ≤ cueForcing s hs G hG use sourceQuery high ω i t ∧
      cueForcing s hs G hG use sourceQuery high ω i t ≤ 1293/500 ∧
      7/100 ≤ cueLoss s hs G hG use sourceQuery high ω i t ∧
      cueLoss s hs G hG use sourceQuery high ω i t ≤ 43/500 := by
  have hid : i=original ∨ i=replacement := hi.imp And.right And.right
  have hu : ordinaryInput use t i=5 := by
    rcases hi with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp [ordinaryInput]
  have hd := delay_detail_drive s hs G hG use sourceQuery high ω hω hb t ht i hid hu
  have hx := delay_used_activity s hs G hG use sourceQuery high ω hω hb t ⟨ht.1,ht.2.le⟩ i hi
  have hQ := abs_le.mp (delay_rowRemainder s hs G hG use sourceQuery high ω hω hb t ht i (Or.inr
    hid))
  have hxall := activity_cap s hs G hG use sourceQuery high ω hb t
    ⟨ht.1,ht.2.le.trans (by norm_num [delay,questionLength,epsilon,horizon])⟩
  have hcue : (ℛ).x t cue ≤ 8*innovationAllowance := by
    have h := delay_background_bound s hs G hG use sourceQuery high ω hω hb t ⟨ht.1,ht.2.le⟩ cue
      (by norm_num [background,cue,event,original,replacement])
    have hz : initialActivity cue=0 := by
      norm_num [initialActivity,cue,event,original,replacement,acknowledgement]
    simpa only [hz,zero_mul,zero_add] using h
  have hnum : delayNuisance+10*innovationAllowance+3*epsilon < (1/10000 : ℝ) := by
    norm_num [delayNuisance,epsilon,innovationAllowance]
  have hb0 := allowance_pos
  have heps := epsilon_pos
  have hN0 : 0 ≤ delayNuisance := by
    unfold delayNuisance
    positivity
  dsimp only [cueForcing,cueLoss]
  refine ⟨by linarith,by linarith,?_,?_⟩
  · have hp := mul_nonneg epsilon_pos.le (add_nonneg (hxall original).1 (hxall replacement).1)
    linarith [(hxall cue).1]
  · nlinarith [(hxall original).2,(hxall replacement).2,epsilon_pos]

end
end MindFormal.RetellingSeparation.Symmetric
