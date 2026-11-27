import MindFormal.Example.ReceiptTiming.World
import MindFormal.Example.ReceiptTiming.Numbers
import MindFormal.Tools.ReceiptTiming.Transfers

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.ReceiptTiming
noncomputable section
open Set MeasureTheory

def twoLevel (lo hi t : ℝ) : ℝ := if t<5 then lo else hi

theorem twoLevel_packet (lo hi : ℝ) : ∀ᵐ t : ℝ,
    t ∈ Ioc (0:ℝ) 10 → twoLevel lo hi t=lo+(hi-lo)*packet 5 10 t := by
  filter_upwards [volume.ae_ne (5:ℝ)] with t ht htI
  by_cases ht5 : t<5
  · have hn : ¬t∈Ioc (5:ℝ) 10 := fun h ↦ not_lt_of_ge ht5.le h.1
    simp [twoLevel,ht5,packet,hn]
  · have ht5' : 5<t := lt_of_le_of_ne (not_lt.mp ht5) ht.symm
    simp [twoLevel,ht5,packet,show t∈Ioc (5:ℝ) 10 from ⟨ht5',htI.2⟩]

theorem weighted_twoLevel (lo hi : ℝ) (w : ℝ → ℝ)
    (hw : IntervalIntegrable w volume 0 10) :
    (∫ t in (0:ℝ)..10,w t*twoLevel lo hi t)=
      lo*(∫ t in (0:ℝ)..10,w t)+(hi-lo)*(∫ t in (5:ℝ)..10,w t) := by
  have hcong : (∫ t in (0:ℝ)..10,w t*twoLevel lo hi t)=
      ∫ t in (0:ℝ)..10,lo*w t+(hi-lo)*(w t*packet 5 10 t) := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [twoLevel_packet lo hi] with t ht htI
    rw [uIoc_of_le (by norm_num : (0:ℝ)≤10)] at htI
    rw [ht htI]
    ring
  rw [hcong,intervalIntegral.integral_add (hw.const_mul lo)
    ((weighted_packet_integrable hw).const_mul (hi-lo)),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
    weighted_packet (by norm_num : (0:ℝ)≤5) (by norm_num : (5:ℝ)≤10) le_rfl]

theorem main_total (arm : Arm) : (∫ t in (0:ℝ)..10,mainReward arm t)=5 := by
  cases arm
  · have h := weighted_twoLevel (1/5) (4/5) (fun _ ↦ 1) intervalIntegrable_const
    norm_num [twoLevel,mainReward] at h ⊢
    exact h
  · have h := weighted_twoLevel (4/5) (1/5) (fun _ ↦ 1) intervalIntegrable_const
    norm_num [twoLevel,mainReward] at h ⊢
    exact h
  · norm_num [mainReward]

theorem main_mean (arm : Arm) : (1/10:ℝ)*(∫ t in (0:ℝ)..10,mainReward arm t)=1/2 := by
  rw [main_total]
  norm_num

theorem main_variance (arm : Arm) :
    (1/10:ℝ)*(∫ t in (0:ℝ)..10,(mainReward arm t-1/2)^2)=
      if arm=.steady then 0 else 9/100 := by
  have he (t : ℝ) : (mainReward arm t-1/2)^2=
      if arm=.steady then (0:ℝ) else 9/100 := by
    cases arm <;> simp [mainReward] <;> split_ifs <;> norm_num
  simp_rw [he]
  cases arm <;> norm_num

def mainWeight (rate c t : ℝ) : ℝ := c*Real.exp (-rate*(10-t))

theorem mainWeight_integral {rate : ℝ} (hrate : rate≠0) (c l r : ℝ) :
    (∫ t in l..r,mainWeight rate c t)=
      c/rate*(Real.exp (-rate*(10-r))-Real.exp (-rate*(10-l))) := by
  have hd (t : ℝ) : HasDerivAt (fun s ↦ c/rate*Real.exp (-rate*(10-s)))
      (mainWeight rate c t) t := by
    convert ((((hasDerivAt_id t).const_sub 10).const_mul (-rate)).exp.const_mul (c/rate))
      using 1 <;> dsimp [mainWeight]
    all_goals field_simp
  have hi : IntervalIntegrable (mainWeight rate c) volume l r :=
    (by unfold mainWeight; fun_prop : Continuous (mainWeight rate c)).intervalIntegrable _ _
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hd t) hi
  rw [h]
  ring

/-- The signed reward shift is computed by integrating the III kernel. -/
theorem reward_integrals :
    (∫ t in (0:ℝ)..10,mainWeight (4/25) (2/5) t*mainReward .steady t)=
      5/4*(1-Real.exp (-8/5)) ∧
    (∫ t in (0:ℝ)..10,mainWeight (4/25) (2/5) t*mainReward .lateGood t)=
      5/4*(1-Real.exp (-8/5))+referenceShift ∧
    (∫ t in (0:ℝ)..10,mainWeight (4/25) (2/5) t*mainReward .lateBad t)=
      5/4*(1-Real.exp (-8/5))-referenceShift := by
  have hw : IntervalIntegrable (mainWeight (4/25) (2/5)) volume 0 10 :=
    (by unfold mainWeight; fun_prop : Continuous (mainWeight (4/25) (2/5))).intervalIntegrable _ _
  have h₀ := mainWeight_integral (by norm_num : (4/25:ℝ)≠0) (2/5) 0 10
  have h₅ := mainWeight_integral (by norm_num : (4/25:ℝ)≠0) (2/5) 5 10
  norm_num at h₀ h₅
  have hex : Real.exp (-8/5)=Real.exp (-4/5)^2 := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  norm_num at hex
  simp only [← neg_div] at h₀ h₅ hex ⊢
  refine ⟨?_,?_,?_⟩
  · simp only [mainReward,intervalIntegral.integral_mul_const]
    rw [h₀]
    ring
  · change (∫ t in (0:ℝ)..10,mainWeight (4/25) (2/5) t*twoLevel (1/5) (4/5) t)=_
    rw [weighted_twoLevel _ _ _ hw,h₀,h₅]
    unfold referenceShift
    rw [hex]
    ring
  · change (∫ t in (0:ℝ)..10,mainWeight (4/25) (2/5) t*twoLevel (4/5) (1/5) t)=_
    rw [weighted_twoLevel _ _ _ hw,h₀,h₅]
    unfold referenceShift
    rw [hex]
    ring

end
end MindFormal.ReceiptTiming
