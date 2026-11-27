import MindFormal.Example.RetellingSeparation.Symmetric.Preparation
import MindFormal.Example.RetellingSeparation.Symmetric.RowReduction
import MindFormal.Tools.RetellingSeparation.Dissipation
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.RetellingSeparation.Symmetric
noncomputable section
open Set MeasureTheory
open scoped NNReal
attribute [local instance] Classical.decEq Classical.propDecidable

theorem initialRelation_bound (i j : Contents) : |initialRelation i j| ≤ 8 := by
  unfold initialRelation
  split_ifs <;> norm_num

theorem initialRelation_receiver (i z : Contents) (hz : z = original ∨ z = replacement) :
    initialRelation i z = 0 := by
  rcases hz with rfl | rfl <;>
    simp [initialRelation,original,replacement,cue,source,event,rival,promptOne,promptTwo]

variable {Ω : Type*} [MeasurableSpace Ω]
variable (s : ℝ) (hs : 0 < s) (G : EquationGround Ω Sources)
  (hG : CompletedEquationGround G) (use : Use) (sourceQuery high : Bool) (ω : Ω)

local notation "ℛ" => StateExperiment.supportHistory
  (experiment s hs G hG use sourceQuery high preparation) ω

theorem actual_gain_bounds (u : ℝ) : 1 ≤ actualGain (ℛ) u ∧ actualGain (ℛ) u < 2 := by
  change 1 ≤ gain (fun a b ↦ |assembledResidual (ℛ).data ((ℛ).input u) ((ℛ).state u) a b|) ∧
    gain (fun a b ↦ |assembledResidual (ℛ).data ((ℛ).input u) ((ℛ).state u) a b|) < 2
  exact gain_bounds _

theorem relation_initial (i j : Contents) : (ℛ).W 0 i j=initialRelation i j := by
  unfold PhysicalGlobalData.W
  rw [experiment_initial]
  rfl

theorem inactive_bound
    (hb : ∀ t ≤ horizon, ∀ c, |(ℛ).driver t c| ≤ innovationAllowance)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) horizon) (i k : Contents)
    (hk : preparedPresence k = 0) :
    |(ℛ).W t i k| ≤ |initialRelation i k|+2*innovationAllowance := by
  let D := fun u ↦ assembledDrift (ℛ).data ((ℛ).input u) ((ℛ).pulse u) ((ℛ).state u) (.inl (i,k))
  have he := noisy_dissipation_bound ht.1 (b := innovationAllowance) (F := 0)
    (fun u ↦ (ℛ).W u i k) D (fun u ↦ (ℛ).driver u.toNNReal (.inl (i,k)))
    (fun u ↦ (1/2)*actualGain (ℛ) u*(ℛ).x u i) (fun _ ↦ 0)
    (((continuous_apply _).comp (ℛ).state.continuous).continuousOn)
    (physicalGlobal_drift_coordinate_integrable (ℛ) _ le_rfl ht.1)
    (fun u hu ↦ hb u.toNNReal (Real.toNNReal_le_iff_le_coe.mpr (hu.2.trans ht.2)) _)
    (fun u hu ↦ physicalGlobal_increment (ℛ) (.inl (i,k)) rfl hu.1 hu.2)
    (by norm_num) (by intros; norm_num)
    (fun u _ ↦ mul_nonneg (mul_nonneg (by norm_num)
      (by linarith [(actual_gain_bounds s hs G hG use sourceQuery high ω u).1]))
      (((ℛ).realPath u).property.1 i)) ?_
  · rw [relation_initial] at he
    simpa only [zero_mul,add_zero] using he
  · intro u hu
    dsimp only [D]
    rw [inactive_writer s hs G hG use sourceQuery high ω hb u ⟨hu.1,hu.2.trans ht.2⟩ i k hk]
    ring

theorem residual_bound
    (hb : ∀ t ≤ horizon, ∀ c, |(ℛ).driver t c| ≤ innovationAllowance)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) horizon) (i z : Contents)
    (hz : z = original ∨ z = replacement) :
    |(ℛ).W t i z-epsilon*(ℛ).W t i cue| ≤ 8*epsilon+3*innovationAllowance := by
  let Dz := fun u ↦ assembledDrift (ℛ).data ((ℛ).input u) ((ℛ).pulse u) ((ℛ).state u) (.inl (i,z))
  let Dc := fun u ↦ assembledDrift (ℛ).data ((ℛ).input u) ((ℛ).pulse u) ((ℛ).state u) (.inl (i,cue))
  have hzi := physicalGlobal_drift_coordinate_integrable (ℛ) (.inl (i,z)) le_rfl ht.1
  have hci := physicalGlobal_drift_coordinate_integrable (ℛ) (.inl (i,cue)) le_rfl ht.1
  have he := noisy_dissipation_bound ht.1 (b := (1+epsilon)*innovationAllowance) (F := 0)
    (fun u ↦ (ℛ).W u i z-epsilon*(ℛ).W u i cue) (fun u ↦ Dz u-epsilon*Dc u)
    (fun u ↦ (ℛ).driver u.toNNReal (.inl (i,z))-epsilon*(ℛ).driver u.toNNReal (.inl (i,cue)))
    (fun u ↦ (1/2)*actualGain (ℛ) u*(ℛ).x u i) (fun _ ↦ 0)
    ((((continuous_apply _).comp (ℛ).state.continuous).sub
      (((continuous_apply _).comp (ℛ).state.continuous).const_mul epsilon)).continuousOn)
    (hzi.sub (hci.const_mul epsilon)) ?_ ?_ (by norm_num) (by intros; norm_num) ?_ ?_
  · rw [relation_initial,relation_initial,initialRelation_receiver i z hz] at he
    have hinit : |0-epsilon*initialRelation i cue| ≤ 8*epsilon := by
      rw [zero_sub,abs_neg,abs_mul,abs_of_pos epsilon_pos]
      simpa only [mul_comm] using
        mul_le_mul_of_nonneg_left (initialRelation_bound i cue) epsilon_pos.le
    have heps : epsilon ≤ 1/2 := by norm_num [epsilon]
    have hb0 := allowance_pos
    simp only [zero_mul,add_zero] at he
    nlinarith
  · intro u hu
    have h := hb u.toNNReal (Real.toNNReal_le_iff_le_coe.mpr (hu.2.trans ht.2))
    calc
      _ ≤ |(ℛ).driver u.toNNReal (.inl (i,z))|+
        |epsilon*(ℛ).driver u.toNNReal (.inl (i,cue))| := abs_sub _ _
      _ ≤ innovationAllowance+epsilon*innovationAllowance := by
        rw [abs_mul,abs_of_pos epsilon_pos]
        exact add_le_add (h _) (mul_le_mul_of_nonneg_left (h _) epsilon_pos.le)
      _ = _ := by ring
  · intro u hu
    have h1 := physicalGlobal_increment (ℛ) (.inl (i,z)) rfl hu.1 hu.2
    have h2 := physicalGlobal_increment (ℛ) (.inl (i,cue)) rfl hu.1 hu.2
    have hzsub := hzi.mono_set (by
      rw [uIcc_of_le hu.2,uIcc_of_le ht.1]
      exact Icc_subset_Icc hu.1 le_rfl)
    have hcsub := hci.mono_set (by
      rw [uIcc_of_le hu.2,uIcc_of_le ht.1]
      exact Icc_subset_Icc hu.1 le_rfl)
    rw [intervalIntegral.integral_sub hzsub (hcsub.const_mul epsilon),
      intervalIntegral.integral_const_mul]
    change (ℛ).W t i z-(ℛ).W u i z = _ at h1
    change (ℛ).W t i cue-(ℛ).W u i cue = _ at h2
    linear_combination h1-epsilon*h2
  · intro u _
    have hm := (actual_gain_bounds s hs G hG use sourceQuery high ω u).1
    have hx := ((ℛ).realPath u).property.1 i
    change 0 ≤ (ℛ).x u i at hx
    positivity
  · intro u hu
    dsimp only [Dz,Dc]
    rw [residual_writer s hs G hG use sourceQuery high ω hb u
      ⟨hu.1,hu.2.trans ht.2⟩ i z hz]
    ring

end
end MindFormal.RetellingSeparation.Symmetric
