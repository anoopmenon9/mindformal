import MindFormal.Example.RetellingSeparation.Symmetric.Preparation
import MindFormal.Example.RetellingSeparation.Symmetric.DelayWriting
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.RetellingSeparation.Symmetric
noncomputable section
open Set MeasureTheory
open scoped NNReal
attribute [local instance] Classical.decEq Classical.propDecidable

variable {Ω : Type*} [MeasurableSpace Ω]
variable (s : ℝ) (hs : 0 < s) (G : EquationGround Ω Sources)
  (hG : CompletedEquationGround G) (use : Use) (sourceQuery high : Bool) (ω : Ω)
local notation "ℰ" => experiment s hs G hG use sourceQuery high preparation
local notation "ℛ" => StateExperiment.supportHistory ℰ ω
local notation "Q" => rowRemainder s hs G hG use sourceQuery high ω

theorem delay_event_drive
    (hω : (ℰ).own.data.toPhysicalNoiseData.Good ω)
    (hb : ∀ t ≤ horizon, ∀ c, |(ℛ).driver t c| ≤ innovationAllowance)
    (t : ℝ) (ht : t ∈ Ico (0 : ℝ) delay) :
    22049/1000 ≤ (ℛ).data.drive ((ℛ).input t event) ((ℛ).pulse t event)
      (mindValue ((ℛ).state t) event) ∧
      (ℛ).data.drive ((ℛ).input t event) ((ℛ).pulse t event)
        (mindValue ((ℛ).state t) event) ≤ 22051/1000 := by
  have htH : t ∈ Icc (0 : ℝ) horizon :=
    ⟨ht.1,ht.2.le.trans (by norm_num [delay,questionLength,epsilon,horizon])⟩
  have hv := event_value_retention s hs G hG use sourceQuery high ω hω hb t htH
  have hs' := Saturation.magnitude_lipschitz.dist_le_mul ((ℛ).v t event 0 ()) 1
  norm_num [Real.dist_eq,Saturation.magnitude,Saturation.ratio] at hs'
  change |Saturation.magnitude ((ℛ).v t event 0 ())-1/2| ≤ |(ℛ).v t event 0 ()-1| at hs'
  have hm := abs_le.mp (hs'.trans hv)
  have hu := (ongoing_input s hs G hG use sourceQuery high ω hω t htH).1
  have hp := delay_native_focus s hs G hG use sourceQuery high ω hω hb t ⟨ht.1,ht.2.le⟩ event
  simp only [ite_true] at hp
  rw [hu,hp]
  change 22049/1000 ≤ drive 20 1 (mindValue ((ℛ).state t) event) ∧
    drive 20 1 (mindValue ((ℛ).state t) event) ≤ 22051/1000
  norm_num only [drive]
  change 22049/1000 ≤ 21*(1+Saturation.magnitude ((ℛ).v t event 0 ())/10) ∧
    21*(1+Saturation.magnitude ((ℛ).v t event 0 ())/10) ≤ 22051/1000
  have hbnum : innovationAllowance < (1/10000 : ℝ) := by norm_num [innovationAllowance,epsilon]
  constructor <;> linarith

theorem delay_event_parts
    (hω : (ℰ).own.data.toPhysicalNoiseData.Good ω)
    (hb : ∀ t ≤ horizon, ∀ c, |(ℛ).driver t c| ≤ innovationAllowance)
    (t : ℝ) (ht : t ∈ Ico (0 : ℝ) delay) :
    5697/500 ≤ cueForcing s hs G hG use sourceQuery high ω event t ∧
      cueForcing s hs G hG use sourceQuery high ω event t ≤ 11531/1000 ∧
      37/100 ≤ cueLoss s hs G hG use sourceQuery high ω event t ∧
      cueLoss s hs G hG use sourceQuery high ω event t ≤ 253/500 := by
  have hd := delay_event_drive s hs G hG use sourceQuery high ω hω hb t ht
  have hx := (delay_activity_bounds s hs G hG use sourceQuery high ω hω hb t ⟨ht.1,ht.2.le⟩).1
  have htH : t ∈ Icc (0 : ℝ) horizon :=
    ⟨ht.1,ht.2.le.trans (by norm_num [delay,questionLength,epsilon,horizon])⟩
  have hxhi := activity_sharp_cap s hs G hG use sourceQuery high ω hb t htH event
  have hQ := abs_le.mp (delay_rowRemainder s hs G hG use sourceQuery high ω hω hb t ht event
    (Or.inl rfl))
  have hxall := activity_cap s hs G hG use sourceQuery high ω hb t htH
  have hcue : (ℛ).x t cue ≤ 8*innovationAllowance := by
    have h := delay_background_bound s hs G hG use sourceQuery high ω hω hb t ⟨ht.1,ht.2.le⟩ cue
      (by norm_num [background,cue,event,original,replacement])
    have hz : initialActivity cue=0 := by
      norm_num [initialActivity,cue,event,original,replacement,acknowledgement]
    simpa only [hz,zero_mul,zero_add] using h
  have hnum : delayNuisance+50*innovationAllowance+3*epsilon < (1/10000 : ℝ) := by
    norm_num [delayNuisance,epsilon,innovationAllowance]
  have hb0 := allowance_pos
  have heps := epsilon_pos
  have hN0 : 0 ≤ delayNuisance := by unfold delayNuisance; positivity
  dsimp only [cueForcing,cueLoss]
  refine ⟨by linarith,by linarith,?_,?_⟩
  · have hp := mul_nonneg epsilon_pos.le (add_nonneg (hxall original).1 (hxall replacement).1)
    linarith [(hxall cue).1]
  · nlinarith [(hxall original).2,(hxall replacement).2,epsilon_pos]

end
end MindFormal.RetellingSeparation.Symmetric
