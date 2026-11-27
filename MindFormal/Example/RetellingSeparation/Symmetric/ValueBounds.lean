import MindFormal.Example.RetellingSeparation.Symmetric.Preparation
import MindFormal.Example.RetellingSeparation.Symmetric.ValueDynamics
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
local notation "𝓝" => valueNoise s hs G hG use sourceQuery high ω
local notation "𝓓" => residual s hs G hG use sourceQuery high ω

theorem valueNoise_bound
    (hb : ∀ t ≤ horizon, ∀ c, |(ℛ).driver t c| ≤ innovationAllowance)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) horizon) :
    |𝓝 t| ≤ (1+2*epsilon)*innovationAllowance := by
  have h := hb t.toNNReal (Real.toNNReal_le_iff_le_coe.mpr ht.2)
  unfold valueNoise
  calc
    _ ≤ (|(ℛ).driver t.toNNReal (.inr (.inr (.inl (cue,0,()))))|+
      |epsilon*(ℛ).driver t.toNNReal (.inr (.inr (.inl (original,0,()))))|)+
      |epsilon*(ℛ).driver t.toNNReal (.inr (.inr (.inl (replacement,0,()))))| :=
        (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ (innovationAllowance+epsilon*innovationAllowance)+epsilon*innovationAllowance := by
      simp only [abs_mul,abs_of_pos epsilon_pos]
      exact add_le_add (add_le_add (h _) (mul_le_mul_of_nonneg_left (h _) epsilon_pos.le))
        (mul_le_mul_of_nonneg_left (h _) epsilon_pos.le)
    _ = _ := by ring

theorem residual_error
    (hω : (ℰ).own.data.toPhysicalNoiseData.Good ω)
    (hb : ∀ t ≤ horizon, ∀ c, |(ℛ).driver t c| ≤ innovationAllowance)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) horizon) :
    |𝓓 t-rampResidual valueRate (level high) (1/100) t| < 4*innovationAllowance := by
  let C := (1+2*epsilon)*innovationAllowance
  have hC : 0 ≤ C := mul_nonneg (by linarith [epsilon_pos]) allowance_pos.le
  have hn := valueNoise_continuous s hs G hG use sourceQuery high ω
  have hk : Continuous (fun u : ℝ ↦ Real.exp (-valueRate*(t-u))) := by fun_prop
  have hi : |valueRate*(∫ u in (0:ℝ)..t, Real.exp (-valueRate*(t-u))*𝓝 u)| ≤ C := by
    have habs := intervalIntegral.abs_integral_le_integral_abs ht.1
      (μ := volume) (f := fun u ↦ Real.exp (-valueRate*(t-u))*𝓝 u)
    have hmono : (∫ u in (0:ℝ)..t, |Real.exp (-valueRate*(t-u))*𝓝 u|) ≤
        ∫ u in (0:ℝ)..t, Real.exp (-valueRate*(t-u))*C := by
      apply intervalIntegral.integral_mono_on ht.1
        ((hk.mul hn).abs.intervalIntegrable _ _)
        ((hk.mul continuous_const).intervalIntegrable _ _)
      intro u hu
      change |Real.exp (-valueRate*(t-u))*𝓝 u| ≤ Real.exp (-valueRate*(t-u))*C
      rw [abs_mul,abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul_of_nonneg_left
        (valueNoise_bound s hs G hG use sourceQuery high ω hb u ⟨hu.1,hu.2.trans ht.2⟩)
        (Real.exp_pos _).le
    have hmul := mul_le_mul_of_nonneg_left (habs.trans hmono) valueRate_pos.le
    rw [intervalIntegral.integral_mul_const] at hmul
    have he := expKernel_integral valueRate_pos t
    rw [← mul_assoc,he] at hmul
    rw [abs_mul,abs_of_pos valueRate_pos]
    exact hmul.trans (by nlinarith [Real.exp_pos (-valueRate*t)])
  have he := residual_representation s hs G hG use sourceQuery high ω hω hb t ht
  have hnt := valueNoise_bound s hs G hG use sourceQuery high ω hb t ht
  have hh : |𝓓 t-rampResidual valueRate (level high) (1/100) t| ≤ 2*C := by
    calc
      _ = |-𝓝 t+valueRate*(∫ u in (0:ℝ)..t, Real.exp (-valueRate*(t-u))*𝓝 u)| := by
        congr 1
        rw [he]
        ring
      _ ≤ |𝓝 t|+|valueRate*(∫ u in (0:ℝ)..t, Real.exp (-valueRate*(t-u))*𝓝 u)| := by
        simpa only [abs_neg] using abs_add_le (-𝓝 t)
          (valueRate*(∫ u in (0:ℝ)..t, Real.exp (-valueRate*(t-u))*𝓝 u))
      _ ≤ 2*C := by linarith
  have hcsmall : 2*C < 4*innovationAllowance := by
    dsimp only [C]
    norm_num [epsilon,innovationAllowance]
  exact hh.trans_lt hcsmall

theorem residual_positive
    (hω : (ℰ).own.data.toPhysicalNoiseData.Good ω)
    (hb : ∀ t ≤ horizon, ∀ c, |(ℛ).driver t c| ≤ innovationAllowance)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) horizon) : 9/1000 < 𝓓 t := by
  have herr := abs_lt.mp (residual_error s hs G hG use sourceQuery high ω hω hb t ht)
  have hlo : (99/10000:ℝ) ≤ (1/100:ℝ)/valueRate := by norm_num [valueRate,epsilon]
  have hhi : (1/100:ℝ)/valueRate ≤ level high := by
    cases high <;> norm_num [valueRate,epsilon,level]
  have hbar : (99/10000:ℝ) ≤ rampResidual valueRate (level high) (1/100) t := by
    unfold rampResidual
    nlinarith [mul_nonneg (sub_nonneg.mpr hhi) (Real.exp_pos (-valueRate*t)).le]
  have hsmall : 4*innovationAllowance < (9/10000:ℝ) := by
    norm_num [innovationAllowance,epsilon]
  linarith [herr.1]

theorem value_integral_bounds
    (hω : (ℰ).own.data.toPhysicalNoiseData.Good ω)
    (hb : ∀ t ≤ horizon, ∀ c, |(ℛ).driver t c| ≤ innovationAllowance)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) horizon) :
    0 ≤ (∫ u in (0:ℝ)..t, 𝓓 u) ∧ (∫ u in (0:ℝ)..t, 𝓓 u) ≤ 251/50 := by
  have hn := valueNoise_continuous s hs G hG use sourceQuery high ω
  have htarget : Continuous (fun u : ℝ ↦ level high+u/100-𝓝 u) :=
    (by fun_prop : Continuous (fun u : ℝ ↦ level high+u/100)).sub hn
  have htarg (u : ℝ) (hu : u ∈ Icc (0:ℝ) t) :
      0 ≤ level high+u/100-𝓝 u ∧ level high+u/100-𝓝 u ≤ 251/50 := by
    have hh := abs_le.mp (valueNoise_bound s hs G hG use sourceQuery high ω hb u
      ⟨hu.1,hu.2.trans ht.2⟩)
    have hl : 1 ≤ level high ∧ level high ≤ 2 := by cases high <;> norm_num [level]
    have hu1 : u ≤ 301 := hu.2.trans ht.2
    have hnsmall : (1+2*epsilon)*innovationAllowance < (1/1000:ℝ) := by
      norm_num [epsilon,innovationAllowance]
    constructor <;> linarith [hu.1]
  have hc := expConv_bounds (x₀ := 0) (M := 251/50) valueRate_pos ht.1 (by norm_num)
    (htarget.intervalIntegrable _ _) (fun u hu ↦ (htarg u hu).1) (fun u hu ↦ (htarg u hu).2)
  have hp := valuePrediction_integral s hs G hG use sourceQuery high ω hω hb t ht
  rw [valuePrediction_convolution s hs G hG use sourceQuery high ω hω hb t ht] at hp
  have he : expConv valueRate 0 (fun u ↦ level high+u/100-𝓝 u) t =
      valueRate*(∫ u in (0:ℝ)..t, 𝓓 u) := by linarith
  rw [he] at hc
  have hr : 1 ≤ valueRate := by unfold valueRate; nlinarith [sq_nonneg epsilon]
  have hI0 : 0 ≤ (∫ u in (0:ℝ)..t, 𝓓 u) :=
    nonneg_of_mul_nonneg_right hc.1 valueRate_pos
  refine ⟨hI0,?_⟩
  norm_num at hc
  nlinarith [hc.2]

theorem cue_value_bound
    (hω : (ℰ).own.data.toPhysicalNoiseData.Good ω)
    (hb : ∀ t ≤ horizon, ∀ c, |(ℛ).driver t c| ≤ innovationAllowance)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) horizon) : |(ℛ).v t cue 0 ()| < 51/10 := by
  have he := values_integral s hs G hG use sourceQuery high ω hω hb t ht cue
  have hi := value_integral_bounds s hs G hG use sourceQuery high ω hω hb t ht
  have hn := abs_le.mp (hb t.toNNReal (Real.toNNReal_le_iff_le_coe.mpr ht.2)
    (.inr (.inr (.inl (cue,0,())))))
  have hsml : innovationAllowance < (1/100:ℝ) := by norm_num [epsilon,innovationAllowance]
  have hp : preparedPresence cue=1 := by simp [preparedPresence]
  have hz : initialValue cue=0 := by norm_num [initialValue,cue,event]
  rw [hp,hz,one_mul,zero_add] at he
  exact abs_lt.mpr ⟨by linarith,by linarith⟩

theorem receiver_value_bound
    (hω : (ℰ).own.data.toPhysicalNoiseData.Good ω)
    (hb : ∀ t ≤ horizon, ∀ c, |(ℛ).driver t c| ≤ innovationAllowance)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) horizon) (z : Contents)
    (hz : z = original ∨ z = replacement) : |(ℛ).v t z 0 ()| < 6*epsilon+innovationAllowance := by
  have he := values_integral s hs G hG use sourceQuery high ω hω hb t ht z
  have hi := value_integral_bounds s hs G hG use sourceQuery high ω hω hb t ht
  have hn := abs_le.mp (hb t.toNNReal (Real.toNNReal_le_iff_le_coe.mpr ht.2)
    (.inr (.inr (.inl (z,0,())))))
  have hp : preparedPresence z=epsilon := by
    rcases hz with rfl | rfl <;> norm_num [preparedPresence,cue,original,replacement]
  have hv0 : initialValue z=0 := by
    rcases hz with rfl | rfl <;> norm_num [initialValue,event,original,replacement]
  rw [hp,hv0,zero_add] at he
  have heps := epsilon_pos
  exact abs_lt.mpr ⟨by nlinarith,by nlinarith⟩

theorem event_value_retention
    (hω : (ℰ).own.data.toPhysicalNoiseData.Good ω)
    (hb : ∀ t ≤ horizon, ∀ c, |(ℛ).driver t c| ≤ innovationAllowance)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) horizon) : |(ℛ).v t event 0 ()-1| ≤ innovationAllowance := by
  have hp : preparedPresence event=0 := by
    norm_num [preparedPresence,event,cue,original,replacement]
  have he := zero_presence_values s hs G hG use sourceQuery high ω hω hb t ht event hp
  have hv0 : initialValue event=1 := by simp [initialValue]
  rw [hv0] at he
  rw [he,add_sub_cancel_left]
  exact hb t.toNNReal (Real.toNNReal_le_iff_le_coe.mpr ht.2) _

theorem all_values_bound
    (hω : (ℰ).own.data.toPhysicalNoiseData.Good ω)
    (hb : ∀ t ≤ horizon, ∀ c, |(ℛ).driver t c| ≤ innovationAllowance)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) horizon) (i : Contents) : |(ℛ).v t i 0 ()| < 6 := by
  by_cases hc : i=cue
  · subst i
    linarith [cue_value_bound s hs G hG use sourceQuery high ω hω hb t ht]
  · by_cases hz : i=original ∨ i=replacement
    · have hr := receiver_value_bound s hs G hG use sourceQuery high ω hω hb t ht i hz
      have hnum : 6*epsilon+innovationAllowance < (6:ℝ) := by norm_num [epsilon,innovationAllowance]
      exact hr.trans hnum
    · have hp : preparedPresence i=0 := by simp [preparedPresence,hc,hz]
      rw [zero_presence_values s hs G hG use sourceQuery high ω hω hb t ht i hp]
      have hi : |initialValue i| ≤ 1 := by unfold initialValue; split_ifs <;> norm_num
      have hn := hb t.toNNReal (Real.toNNReal_le_iff_le_coe.mpr ht.2)
        (.inr (.inr (.inl (i,0,()))))
      have hnum : innovationAllowance < (1:ℝ) := by norm_num [epsilon,innovationAllowance]
      exact (abs_add_le _ _).trans_lt (by linarith)

end
end MindFormal.RetellingSeparation.Symmetric
