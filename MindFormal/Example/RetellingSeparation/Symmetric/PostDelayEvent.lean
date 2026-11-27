import MindFormal.Example.RetellingSeparation.Symmetric.Preparation
import MindFormal.Example.RetellingSeparation.Symmetric.PostDelayRelations
import MindFormal.Example.RetellingSeparation.Symmetric.DelayEvent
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

theorem event_drive_at_focus
    (hω : (ℰ).own.data.toPhysicalNoiseData.Good ω)
    (hb : ∀ t ≤ horizon, ∀ c, |(ℛ).driver t c| ≤ innovationAllowance)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) horizon)
    (hq : ∀ i, (ℛ).pulse t i = if i = event then 1 else 0) :
    22049/1000 ≤ (ℛ).data.drive ((ℛ).input t event) ((ℛ).pulse t event)
      (mindValue ((ℛ).state t) event) ∧
      (ℛ).data.drive ((ℛ).input t event) ((ℛ).pulse t event)
        (mindValue ((ℛ).state t) event) ≤ 22051/1000 := by
  have htH := ht
  have hv := event_value_retention s hs G hG use sourceQuery high ω hω hb t htH
  have hs' := Saturation.magnitude_lipschitz.dist_le_mul ((ℛ).v t event 0 ()) 1
  norm_num [Real.dist_eq,Saturation.magnitude,Saturation.ratio] at hs'
  change |Saturation.magnitude ((ℛ).v t event 0 ())-1/2| ≤ |(ℛ).v t event 0 ()-1| at hs'
  have hm := abs_le.mp (hs'.trans hv)
  have hu := (ongoing_input s hs G hG use sourceQuery high ω hω t htH).1
  have hp := hq event
  simp only [ite_true] at hp
  rw [hu,hp]
  change 22049/1000 ≤ drive 20 1 (mindValue ((ℛ).state t) event) ∧
    drive 20 1 (mindValue ((ℛ).state t) event) ≤ 22051/1000
  norm_num only [drive]
  change 22049/1000 ≤ 21*(1+Saturation.magnitude ((ℛ).v t event 0 ())/10) ∧
    21*(1+Saturation.magnitude ((ℛ).v t event 0 ())/10) ≤ 22051/1000
  have hbnum : innovationAllowance < (1/10000 : ℝ) := by norm_num [innovationAllowance,epsilon]
  constructor <;> linarith

/-- Continuing focus preserves a strict event-cue lower bound. The only
potentially negative macroscopic terms have their actual calendar integral bill. -/
theorem event_cue_after_delay
    (hω : (ℰ).own.data.toPhysicalNoiseData.Good ω)
    (hb : ∀ t ≤ horizon, ∀ c, |(ℛ).driver t c| ≤ innovationAllowance)
    {H : ℝ} (hH : H ∈ Icc delay horizon)
    (hq : ∀ u ∈ Icc (0 : ℝ) H, ∀ i, (ℛ).pulse u i = if i = event then 1 else 0) :
    2099/100 < (ℛ).W H event cue := by
  have hD0 : 0 ≤ delay := by norm_num [delay,questionLength,epsilon]
  have hH0 : H ∈ Icc (0 : ℝ) horizon := ⟨hD0.trans hH.1,hH.2⟩
  let D := fun u ↦ assembledDrift (ℛ).data ((ℛ).input u) ((ℛ).pulse u) ((ℛ).state u) (.inl
    (event,cue))
  let F := fun u ↦ 21*(ℛ).x u cue+8*(ℛ).x u source+(100*epsilon+100*innovationAllowance)
  have hc (k : Contents) : Continuous (fun u ↦ (ℛ).x u k) := by
    unfold PhysicalGlobalData.x mindActivity
    fun_prop
  have hci := (hc cue).intervalIntegrable (μ := volume) delay H
  have hsi := (hc source).intervalIntegrable (μ := volume) delay H
  have hFi : IntervalIntegrable F volume delay H :=
    ((hci.const_mul 21).add (hsi.const_mul 8)).add intervalIntegrable_const
  have hwc : Continuous (fun u ↦ 21-(ℛ).W u event cue) := by
    unfold PhysicalGlobalData.W mindRelation
    fun_prop
  have he := delay_event_cue_late s hs G hG use sourceQuery high ω hω hb delay
    ⟨by linarith [delay_gt],le_rfl⟩
  have hh := noisy_upper_bill hH.1 (start := 0) (b := innovationAllowance)
    (fun u ↦ 21-(ℛ).W u event cue) (fun u ↦ -D u)
    (fun u ↦ -(ℛ).driver u.toNNReal (.inl (event,cue))) F
    hwc.continuousOn (physicalGlobal_drift_coordinate_integrable (ℛ) _ hD0 hH.1).neg hFi
    (by
      intro u hu
      have hx := activity_cap s hs G hG use sourceQuery high ω hb u
        ⟨hD0.trans hu.1,hu.2.trans hH.2⟩
      dsimp only [F]
      positivity [epsilon_pos,allowance_pos,(hx cue).1,(hx source).1])
    (fun u hu ↦ by
      simpa only [abs_neg] using
        (hb u.toNNReal (Real.toNNReal_le_iff_le_coe.mpr (hu.2.trans hH.2)) (.inl (event,cue))))
    (by
      intro u hu
      rw [intervalIntegral.integral_neg]
      have hi := physicalGlobal_increment (ℛ) (.inl (event,cue)) rfl (hD0.trans hu.1) hu.2
      change (ℛ).W H event cue-(ℛ).W u event cue = _ at hi
      dsimp only [D]
      linarith)
    (by linarith [he.1]) le_rfl (by
      intro u hu hw
      have huH : u ∈ Icc (0 : ℝ) horizon := ⟨hD0.trans hu.1,hu.2.trans hH.2⟩
      have hd := (event_drive_at_focus s hs G hG use sourceQuery high ω hω hb u huH
        (hq u ⟨huH.1,hu.2⟩)).1
      have hx := activity_cap s hs G hG use sourceQuery high ω hb u huH
      have hQ := abs_le.mp (core_remainder_bound s hs G hG use sourceQuery high ω hb u huH event
        (Or.inl rfl))
      have hm := actual_gain_bounds s hs G hG use sourceQuery high ω u
      have hX0 : 0 ≤ (ℛ).x u event+(ℛ).x u cue+epsilon*((ℛ).x u original+(ℛ).x u replacement) := by
        positivity [epsilon_pos,(hx event).1,(hx cue).1,(hx original).1,(hx replacement).1]
      have hWX := mul_le_mul_of_nonneg_left (show (ℛ).W u event cue ≤ 21 by linarith) hX0
      have hε : epsilon < 1/1000 := by norm_num [epsilon]
      rw [show D u = actualGain (ℛ) u*((1/2)*(ℛ).data.drive ((ℛ).input u event) ((ℛ).pulse u event)
          (mindValue ((ℛ).state u) event)+(1/2)*(ℛ).x u event-
          (1/2)*rowRemainder s hs G hG use sourceQuery high ω u event-
          (1/2)*((ℛ).x u event+((ℛ).x u cue+epsilon*((ℛ).x u original+(ℛ).x u replacement)))*(ℛ).W
            u event cue) by
        dsimp only [D]
        convert cue_writer s hs G hG use sourceQuery high ω hb u huH event using 1 ; ring]
      dsimp only [F]
      have hF0 : 0 ≤ 21*(ℛ).x u cue+8*(ℛ).x u source+(100*epsilon+100*innovationAllowance) := by
        positivity [epsilon_pos,allowance_pos,(hx cue).1,(hx source).1]
      have hstrong : -(21*(ℛ).x u cue+8*(ℛ).x u source+(100*epsilon+100*innovationAllowance))/2 ≤
          (1/2)*(ℛ).data.drive ((ℛ).input u event) ((ℛ).pulse u event) (mindValue ((ℛ).state u)
            event)+
          (1/2)*(ℛ).x u event-(1/2)*rowRemainder s hs G hG use sourceQuery high ω u event-
          (1/2)*((ℛ).x u event+((ℛ).x u cue+epsilon*((ℛ).x u original+(ℛ).x u replacement)))*(ℛ).W
            u event cue := by
        nlinarith [(hx event).2,(hx original).2,(hx replacement).2,epsilon_pos,allowance_pos]
      have hmF := mul_le_mul_of_nonneg_right hm.2.le hF0
      have hmstrong := mul_le_mul_of_nonneg_left hstrong (by linarith : 0 ≤ actualGain (ℛ) u)
      nlinarith)
  dsimp only [F] at hh
  rw [intervalIntegral.integral_add ((hci.const_mul 21).add (hsi.const_mul 8))
    intervalIntegrable_const,
    intervalIntegral.integral_add (hci.const_mul 21) (hsi.const_mul 8),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const,smul_eq_mul] at hh
  have hC := nonmotor_tail_integral s hs G hG use sourceQuery high ω hω hb hH0 hD0 hq cue
    (by norm_num [background,cue,event,original,replacement])
    (by norm_num [ratingMotor,cue,highOne,lowOne,highTwo,lowTwo])
  have hS := nonmotor_tail_integral s hs G hG use sourceQuery high ω hω hb hH0 hD0 hq source
    (by norm_num [background,source,event,original,replacement])
    (by norm_num [ratingMotor,source,highOne,lowOne,highTwo,lowTwo])
  have hlen : H-delay ≤ 301 := by
    have : H ≤ 301 := hH.2
    linarith
  norm_num [epsilon,innovationAllowance] at *
  linarith

end
end MindFormal.RetellingSeparation.Symmetric
