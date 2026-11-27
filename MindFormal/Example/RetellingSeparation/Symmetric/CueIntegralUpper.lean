import MindFormal.Example.RetellingSeparation.Symmetric.Preparation
import MindFormal.Example.RetellingSeparation.Symmetric.IncomingLower
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.RetellingSeparation.Symmetric
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable
variable {Ω : Type*} [MeasurableSpace Ω]
variable (s : ℝ) (hs : 0 < s) (G : EquationGround Ω Sources)
  (hG : CompletedEquationGround G) (use : Use) (sourceQuery high : Bool) (ω : Ω)
local notation "ℛ" => StateExperiment.supportHistory
  (experiment s hs G hG use sourceQuery high preparation) ω

/-- Positive cue learning is bounded using the full signed row. In
particular a large negative cue weight is not charged as positive input. -/
theorem cue_upper_integral_bill
    (hb : ∀ t ≤ horizon, ∀ c, |(ℛ).driver t c| ≤ innovationAllowance)
    {t X : ℝ} (E0 : ℝ → ℝ) (ht : t ∈ Icc (0 : ℝ) horizon) (i : Contents) (hEi : IntervalIntegrable
      E0 volume 0 t)
    (hE : ∀ u ∈ Icc (0 : ℝ) t, 0 ≤ E0 u)
    (he : ∀ u ∈ Icc (0 : ℝ) t,
      (ℛ).data.drive ((ℛ).input u i) ((ℛ).pulse u i) (mindValue ((ℛ).state u) i) ≤ E0 u)
    (hx : (∫ u in (0 : ℝ)..t, (ℛ).x u i) ≤ X) :
    (ℛ).W t i cue ≤ initialRelation i cue+
      (∫ u in (0 : ℝ)..t,E0 u)+(20*epsilon+100*innovationAllowance)*t+X+2*innovationAllowance := by
  let D := fun u ↦ assembledDrift (ℛ).data ((ℛ).input u) ((ℛ).pulse u) ((ℛ).state u) (.inl (i,cue))
  let C := 20*epsilon+100*innovationAllowance
  let F := fun u ↦ (E0 u+C)+(ℛ).x u i
  have hxc : Continuous (fun u ↦ (ℛ).x u i) := by
    unfold PhysicalGlobalData.x mindActivity
    fun_prop
  have hxi : IntervalIntegrable (fun u ↦ (ℛ).x u i) volume 0 t :=
    hxc.intervalIntegrable _ _
  have hC : 0 ≤ C := by dsimp only [C]; positivity [epsilon_pos,allowance_pos]
  have hh := noisy_upper_bill ht.1 (b:=innovationAllowance) (start:=initialRelation i cue)
    (fun u ↦ (ℛ).W u i cue) D (fun u ↦ (ℛ).driver u.toNNReal (.inl (i,cue))) F
    (((continuous_apply _).comp (ℛ).state.continuous).continuousOn)
    (physicalGlobal_drift_coordinate_integrable (ℛ) _ le_rfl ht.1)
    ((hEi.add intervalIntegrable_const).add hxi)
    (fun u hu ↦ add_nonneg (add_nonneg (hE u hu) hC) (((ℛ).realPath u).property.1 i))
    (fun u hu ↦ hb u.toNNReal (Real.toNNReal_le_iff_le_coe.mpr (hu.2.trans ht.2)) _)
    (fun u hu ↦ physicalGlobal_increment (ℛ) (.inl (i,cue)) rfl hu.1 hu.2)
    (le_of_eq (relation_initial s hs G hG use sourceQuery high ω i cue))
    (initialRelation_nonnegative i cue) ?_
  · dsimp only [F] at hh
    rw [intervalIntegral.integral_add (hEi.add intervalIntegrable_const) hxi,
      intervalIntegral.integral_add hEi intervalIntegrable_const,
      intervalIntegral.integral_const,smul_eq_mul,sub_zero] at hh
    dsimp only [C] at hh
    linarith
  · intro u hu hw
    have huH : u ∈ Icc (0:ℝ) horizon := ⟨hu.1,hu.2.trans ht.2⟩
    have hm := actual_gain_bounds s hs G hG use sourceQuery high ω u
    have hq := rowRemainder_lower s hs G hG use sourceQuery high ω hb u huH i
    have hx0 (k : Contents) : 0 ≤ (ℛ).x u k := ((ℛ).realPath u).property.1 k
    have he0 := (actual_drive_bound s hs G hG use sourceQuery high ω u i).1
    let A := (1/2)*(ℛ).data.drive ((ℛ).input u i) ((ℛ).pulse u i)
      (mindValue ((ℛ).state u) i)+(1/2)*(ℛ).x u i+(1/2)*C
    have hA : 0 ≤ A := by
      exact add_nonneg (add_nonneg (mul_nonneg (by norm_num) he0)
        (mul_nonneg (by norm_num) (hx0 i))) (mul_nonneg (by norm_num) hC)
    have hl : 0 ≤ (1/2)*((ℛ).x u i+(ℛ).x u cue+
        epsilon*((ℛ).x u original+(ℛ).x u replacement))*(ℛ).W u i cue := by
      exact mul_nonneg (mul_nonneg (by norm_num)
        (add_nonneg (add_nonneg (hx0 i) (hx0 cue))
          (mul_nonneg epsilon_pos.le (add_nonneg (hx0 original) (hx0 replacement))))) hw
    have hinner : (1/2)*(ℛ).data.drive ((ℛ).input u i) ((ℛ).pulse u i)
        (mindValue ((ℛ).state u) i)+(1/2)*(ℛ).x u i-
        (1/2)*rowRemainder s hs G hG use sourceQuery high ω u i-
        (1/2)*((ℛ).x u i+(ℛ).x u cue+
          epsilon*((ℛ).x u original+(ℛ).x u replacement))*(ℛ).W u i cue ≤ A := by
      dsimp only [A,C] at *
      linarith
    have hm0 : 0 ≤ actualGain (ℛ) u := le_trans (by norm_num) hm.1
    have hmul := mul_le_mul_of_nonneg_left hinner hm0
    have htwo := mul_le_mul_of_nonneg_right hm.2.le hA
    dsimp only [D]
    rw [cue_writer s hs G hG use sourceQuery high ω hb u huH i]
    dsimp only [F,A] at *
    linarith [he u hu]

end
end MindFormal.RetellingSeparation.Symmetric
