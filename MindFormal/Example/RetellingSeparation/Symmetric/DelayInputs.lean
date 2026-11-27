import MindFormal.Example.RetellingSeparation.Symmetric.Preparation
import MindFormal.Example.RetellingSeparation.Symmetric.DelayPrediction
import MindFormal.Example.RetellingSeparation.Symmetric.ValueBounds
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.RetellingSeparation.Symmetric
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

theorem magnitude_le_abs (v : ℝ) : Saturation.magnitude v ≤ |v| := by
  have h := Saturation.magnitude_lipschitz.dist_le_mul v 0
  simp only [Real.dist_eq,NNReal.coe_one,one_mul,Saturation.magnitude,Saturation.ratio,
    abs_zero,zero_div,sub_zero] at h
  exact (le_abs_self _).trans h

variable {Ω : Type*} [MeasurableSpace Ω]
variable (s : ℝ) (hs : 0 < s) (G : EquationGround Ω Sources)
  (hG : CompletedEquationGround G) (use : Use) (sourceQuery high : Bool) (ω : Ω)
local notation "ℰ" => experiment s hs G hG use sourceQuery high preparation
local notation "ℛ" => StateExperiment.supportHistory ℰ ω
def transformed (t : ℝ) : Contents → ℝ :=
  assembledInputs (ℛ).data ((ℛ).input t) ((ℛ).pulse t) ((ℛ).state t)
local notation "J" => transformed s hs G hG use sourceQuery high ω

theorem delay_background_J
    (hω : (ℰ).own.data.toPhysicalNoiseData.Good ω)
    (hb : ∀ t ≤ horizon, ∀ c, |(ℛ).driver t c| ≤ innovationAllowance)
    {H : ℝ} (hH : 0 ≤ H) (hD : H < delay)
    (hq : ∀ t ∈ Icc (0 : ℝ) H, ∀ i, (ℛ).pulse t i = if i = event then 1 else 0)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) H)
    (i : Contents) (hi : background i) : J t i=0 := by
  rw [transformed,inputs_read]
  have hr := delay_background_raw_negative s hs G hG use sourceQuery high ω hω hb hH hD hq t ht i hi
  rw [backgroundRaw_eq_actual s hs G hG use sourceQuery high ω hω t
    ⟨ht.1,ht.2.trans_lt hD⟩ (hq t ht) i hi] at hr
  exact max_eq_right hr.le

theorem delay_event_J
    (hω : (ℰ).own.data.toPhysicalNoiseData.Good ω)
    (hb : ∀ t ≤ horizon, ∀ c, |(ℛ).driver t c| ≤ innovationAllowance)
    {H : ℝ} (hH : 0 ≤ H) (hD : H < delay)
    (hq : ∀ t ∈ Icc (0 : ℝ) H, ∀ i, (ℛ).pulse t i = if i = event then 1 else 0)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) H) :
    |J t event-421/20| < errorBudget := by
  have hDH : delay < (horizon:ℝ) := by norm_num [delay,questionLength,epsilon,horizon]
  have htH : t ∈ Icc (0:ℝ) horizon := ⟨ht.1,ht.2.trans (hD.trans hDH).le⟩
  have hv := event_value_retention s hs G hG use sourceQuery high ω hω hb t htH
  have hs' := Saturation.magnitude_lipschitz.dist_le_mul ((ℛ).v t event 0 ()) 1
  norm_num [Real.dist_eq,Saturation.magnitude,Saturation.ratio] at hs'
  have hu := (ongoing_input s hs G hG use sourceQuery high ω hω t htH).1
  have hp := hq t ht event
  simp only [ite_true] at hp
  have hpred := delay_prediction_small s hs G hG use sourceQuery high ω hω hb hH hD hq t ht event
    (Or.inl rfl)
  have hdr : |drive 20 1 (mindValue ((ℛ).state t) event)-441/20| ≤
      (21/10)*innovationAllowance := by
    norm_num only [drive]
    change |21*(1+Saturation.magnitude ((ℛ).v t event 0 ())/10)-441/20| ≤ _
    change |Saturation.magnitude ((ℛ).v t event 0 ())-1/2| ≤
      |(ℛ).v t event 0 ()-1| at hs'
    have hm := abs_le.mp (hs'.trans hv)
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  have hraw : |actualRaw s hs G hG use sourceQuery high ω t event-421/20| < errorBudget := by
    unfold actualRaw
    rw [hu,hp]
    have hnum : (21/10)*innovationAllowance+errorBudget/100 < errorBudget := by
      norm_num [epsilon,innovationAllowance,errorBudget]
    have h1 := abs_le.mp hdr
    have h2 := abs_lt.mp hpred
    exact abs_lt.mpr ⟨by linarith,by linarith⟩
  have hpos : 0 ≤ actualRaw s hs G hG use sourceQuery high ω t event := by
    have hsmall : errorBudget < (1:ℝ) := by norm_num [errorBudget,epsilon]
    linarith [(abs_lt.mp hraw).1]
  rw [transformed,inputs_read,max_eq_left hpos]
  exact hraw

theorem delay_detail_input
    (hω : (ℰ).own.data.toPhysicalNoiseData.Good ω)
    {H : ℝ} (hD : H < delay)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) H) (i : Contents)
    (hi : i = original ∨ i = replacement) : (ℛ).input t i=ordinaryInput use t i := by
  rw [actual_delay_input s hs G hG use sourceQuery high ω hω t ⟨ht.1,ht.2.trans_lt hD⟩]
  rcases hi with rfl | rfl <;> norm_num [delayInput,original,replacement,event,primary]

theorem delay_unused_J
    (hω : (ℰ).own.data.toPhysicalNoiseData.Good ω)
    (hb : ∀ t ≤ horizon, ∀ c, |(ℛ).driver t c| ≤ innovationAllowance)
    {H : ℝ} (hH : 0 ≤ H) (hD : H < delay)
    (hq : ∀ t ∈ Icc (0 : ℝ) H, ∀ i, (ℛ).pulse t i = if i = event then 1 else 0)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) H) (i : Contents)
    (hi : i = original ∨ i = replacement) (hu : ordinaryInput use t i = 0) : J t i=0 := by
  have hp : (ℛ).pulse t i=0 := by
    rw [hq t ht i]
    rcases hi with rfl | rfl <;> norm_num [original,replacement,event]
  have hpred := delay_prediction_small s hs G hG use sourceQuery high ω hω hb hH hD hq
    t ht i (Or.inr hi)
  have hr : actualRaw s hs G hG use sourceQuery high ω t i ≤ 0 := by
    unfold actualRaw
    rw [delay_detail_input s hs G hG use sourceQuery high ω hω hD t ht i hi,hu,hp]
    simp only [drive,zero_add,zero_mul,zero_sub]
    have hsmall : errorBudget/100 < (1:ℝ) := by norm_num [errorBudget,epsilon]
    linarith [(abs_lt.mp hpred).2]
  rw [transformed,inputs_read,max_eq_right hr]

theorem delay_used_J
    (hω : (ℰ).own.data.toPhysicalNoiseData.Good ω)
    (hb : ∀ t ≤ horizon, ∀ c, |(ℛ).driver t c| ≤ innovationAllowance)
    {H : ℝ} (hH : 0 ≤ H) (hD : H < delay)
    (hq : ∀ t ∈ Icc (0 : ℝ) H, ∀ i, (ℛ).pulse t i = if i = event then 1 else 0)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) H) (i : Contents)
    (hi : i = original ∨ i = replacement) (hu : ordinaryInput use t i = 5) :
    |J t i-4| < errorBudget := by
  have hDH : delay < (horizon:ℝ) := by norm_num [delay,questionLength,epsilon,horizon]
  have htH : t ∈ Icc (0:ℝ) horizon := ⟨ht.1,ht.2.trans (hD.trans hDH).le⟩
  have hp : (ℛ).pulse t i=0 := by
    rw [hq t ht i]
    rcases hi with rfl | rfl <;> norm_num [original,replacement,event]
  have hv := receiver_value_bound s hs G hG use sourceQuery high ω hω hb t htH i hi
  have hsat := magnitude_le_abs ((ℛ).v t i 0 ())
  have hs0 := (Saturation.ratio_bounds (abs_nonneg ((ℛ).v t i 0 ()))).1
  change 0 ≤ Saturation.magnitude ((ℛ).v t i 0 ()) at hs0
  have hdr : |drive 5 0 (mindValue ((ℛ).state t) i)-5| < errorBudget/100 := by
    norm_num only [drive]
    change |5*(1+Saturation.magnitude ((ℛ).v t i 0 ())/10)-5| < _
    have hnum : (1/2)*(6*epsilon+innovationAllowance) < errorBudget/100 := by
      norm_num [epsilon,innovationAllowance,errorBudget]
    have hE0 : 0 < errorBudget/100 := by norm_num [errorBudget,epsilon]
    exact abs_lt.mpr ⟨by linarith,by linarith⟩
  have hpred := delay_prediction_small s hs G hG use sourceQuery high ω hω hb hH hD hq
    t ht i (Or.inr hi)
  have hraw : |actualRaw s hs G hG use sourceQuery high ω t i-4| < errorBudget := by
    unfold actualRaw
    rw [delay_detail_input s hs G hG use sourceQuery high ω hω hD t ht i hi,hu,hp]
    have hnum : errorBudget/100+errorBudget/100 < errorBudget := by
      norm_num [errorBudget,epsilon]
    have h1 := abs_lt.mp hdr
    have h2 := abs_lt.mp hpred
    exact abs_lt.mpr ⟨by linarith,by linarith⟩
  have hpos : 0 ≤ actualRaw s hs G hG use sourceQuery high ω t i := by
    have hsmall : errorBudget < (1:ℝ) := by norm_num [errorBudget,epsilon]
    linarith [(abs_lt.mp hraw).1]
  rw [transformed,inputs_read,max_eq_left hpos]
  exact hraw

end
end MindFormal.RetellingSeparation.Symmetric
