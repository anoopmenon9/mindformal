import MindFormal.Chapters.Ch12.ConditionalNewsChain.Modes
import MindFormal.Tools.ConditionalNewsChain.Exponential
set_option linter.style.header false

/-! The maximum-norm propagation estimate follows from the operator power
series and the proved reflecting contraction. -/
namespace MindFormal.ConditionalNewsChain
noncomputable section
open Set MeasureTheory
open scoped BigOperators
open Judgment.Chain

def reflectingContinuous (m : ℕ) : (Fin m → ℝ) →L[ℝ] (Fin m → ℝ) :=
  (reflecting m).toContinuousLinearMap

theorem reflectingContinuous_norm (m : ℕ) : ‖reflectingContinuous m‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  change ‖reflecting m x‖ ≤ 1 * ‖x‖
  simpa only [one_mul] using reflecting_norm x

def transition (m : ℕ) (ν χ t : ℝ) : (Fin m → ℝ) →L[ℝ] (Fin m → ℝ) :=
  Real.exp (-ν * t) • NormedSpace.exp ((ν * χ * t) • reflectingContinuous m)

theorem transition_continuous (m : ℕ) (ν χ : ℝ) : Continuous (transition m ν χ) := by
  unfold transition
  have he : Continuous (NormedSpace.exp :
      ((Fin m → ℝ) →L[ℝ] (Fin m → ℝ)) → ((Fin m → ℝ) →L[ℝ] (Fin m → ℝ))) :=
    continuous_iff_continuousAt.mpr fun A ↦ (NormedSpace.exp_analytic (𝕂 := ℝ) A).continuousAt
  exact (Real.continuous_exp.comp (continuous_const.mul continuous_id)).smul
    (he.comp
      ((continuous_const.mul continuous_id).smul continuous_const))

theorem transition_eigen {m : ℕ} (hm : 0 < m) (ν χ t : ℝ) (j : Fin m) :
    transition m ν χ t (phi j) = Real.exp (-decayRate ν χ j * t) • phi j := by
  have he : ((ν * χ * t) • reflectingContinuous m) (phi j) =
      (ν * χ * t * eigenvalue j) • phi j := by
    change (ν * χ * t) • reflecting m (phi j) = _
    rw [reflecting_eigen hm, smul_smul]
  unfold transition
  rw [smul_apply, operator_exp_eigen _ _ _ he, smul_smul, ← Real.exp_add]
  congr 2
  dsimp [decayRate]
  ring

theorem transition_diagonal {m : ℕ} (hm : 0 < m) (ν χ t : ℝ) (x : Fin m → ℝ) :
    transition m ν χ t x =
      ∑ j, (coefficient j x * Real.exp (-decayRate ν χ j * t)) • phi j := by
  conv_lhs => rw [vector_expansion hm x, map_sum]
  simp_rw [map_smul, transition_eigen hm, smul_smul]

theorem transition_coefficient {m : ℕ} (hm : 0 < m) (ν χ t : ℝ)
    (j : Fin m) (x : Fin m → ℝ) :
    coefficient j (transition m ν χ t x) =
      Real.exp (-decayRate ν χ j * t) * coefficient j x := by
  rw [transition_diagonal hm, map_sum]
  simp only [map_smul, smul_eq_mul]
  have ho (k : Fin m) : coefficient j (phi k) = if j = k then 1 else 0 :=
    phi_orthogonal hm j k
  simp_rw [ho]
  simp [mul_comm]

theorem transition_norm {m : ℕ} (hm : 0 < m) {ν χ t : ℝ}
    (hν : 0 ≤ ν) (hχ : 0 ≤ χ) (ht : 0 ≤ t) :
    ‖transition m ν χ t‖ ≤ Real.exp (-ν * (1 - χ) * t) := by
  let : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have hr : 0 ≤ ν * χ * t := mul_nonneg (mul_nonneg hν hχ) ht
  have hb : ‖(ν * χ * t) • reflectingContinuous m‖ ≤ ν * χ * t := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hr]
    exact (mul_le_mul_of_nonneg_left (reflectingContinuous_norm m) hr).trans_eq (mul_one _)
  unfold transition
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  calc
    _ ≤ Real.exp (-ν * t) * Real.exp ‖(ν * χ * t) • reflectingContinuous m‖ :=
      mul_le_mul_of_nonneg_left (operator_exp_norm _) (Real.exp_pos _).le
    _ ≤ Real.exp (-ν * t) * Real.exp (ν * χ * t) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hb) (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

theorem centredPulse_norm {m : ℕ} (hm : 0 < m) (a : Fin m) : ‖centredPulse a‖ ≤ 1 := by
  apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
  intro i
  rw [Real.norm_eq_abs, abs_le]
  have hpos : 0 < (m : ℝ) := by exact_mod_cast hm
  have hone : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hq : 0 ≤ 1 / (m : ℝ) := by positivity
  have hq1 : 1 / (m : ℝ) ≤ 1 := (div_le_one hpos).mpr hone
  dsimp [centredPulse]
  split_ifs <;> constructor <;> linarith

theorem integral_decay (k d L : ℝ) (hk : k ≠ 0) :
    (∫ s in (0 : ℝ)..L, Real.exp (-k * (d + s))) =
      Real.exp (-k * d) * (1 - Real.exp (-k * L)) / k := by
  have hi : IntervalIntegrable (fun s ↦ Real.exp (-k * (d + s))) volume 0 L :=
    (Real.continuous_exp.comp
      (continuous_const.mul (continuous_const.add continuous_id))).intervalIntegrable _ _
  have hd : ∀ s ∈ uIcc (0 : ℝ) L,
      HasDerivAt (fun s ↦ Real.exp (-k * (d + s)) / (-k))
        (Real.exp (-k * (d + s))) s := by
    intro s _
    convert! ((((hasDerivAt_id s).const_add d).const_mul (-k)).exp).div_const (-k) using 1
    dsimp
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi]
  rw [show -k * (d + L) = -k * d + -k * L by ring, Real.exp_add]
  simp only [add_zero]
  ring

def pulseIntegral {m : ℕ} (P : HeldParameters m) (U L d : ℝ) (a : Fin m) : Fin m → ℝ :=
  (P.ν * U / P.poolStar) •
    ∫ s in (0 : ℝ)..L, transition m P.ν P.χ (d + s) (centredPulse a)

theorem pulseIntegral_coefficient {m : ℕ} (P : HeldParameters m) (U L d : ℝ)
    (a j : Fin m) :
    coefficient j (pulseIntegral P U L d a) =
      (P.ν * U / P.poolStar) * coefficient j (centredPulse a) *
        (Real.exp (-decayRate P.ν P.χ j * d) *
          (1 - Real.exp (-decayRate P.ν P.χ j * L)) / decayRate P.ν P.χ j) := by
  let C := (coefficient j).toContinuousLinearMap
  have hi : IntervalIntegrable
      (fun s ↦ transition m P.ν P.χ (d + s) (centredPulse a)) volume 0 L :=
    (((transition_continuous m P.ν P.χ).comp (continuous_const.add continuous_id)).clm_apply
      continuous_const).intervalIntegrable _ _
  have hΩ := (decayRate_pos P.rate_pos
    (div_nonneg P.link_pos.le P.poolStar_pos.le) P.stable j).ne'
  unfold pulseIntegral
  rw [map_smul]
  change (P.ν * U / P.poolStar) * C (∫ s in (0 : ℝ)..L,
    transition m P.ν P.χ (d + s) (centredPulse a)) = _
  rw [← C.intervalIntegral_comp_comm hi]
  change (P.ν * U / P.poolStar) * (∫ s in (0 : ℝ)..L,
    coefficient j (transition m P.ν P.χ (d + s) (centredPulse a))) = _
  simp_rw [transition_coefficient P.dimension_pos]
  rw [intervalIntegral.integral_mul_const, integral_decay (decayRate P.ν P.χ j) d L hΩ]
  ring

theorem pulseIntegral_norm {m : ℕ} (P : HeldParameters m) {U L d : ℝ}
    (hU : 0 ≤ U) (hL : 0 ≤ L) (hd : 0 ≤ d) (a : Fin m) :
    ‖pulseIntegral P U L d a‖ ≤ U / (P.poolStar * (1 - P.χ)) *
      (1 - Real.exp (-P.ν * (1 - P.χ) * L)) * Real.exp (-P.ν * (1 - P.χ) * d) := by
  have hk : 0 < P.ν * (1 - P.χ) := mul_pos P.rate_pos (sub_pos.mpr P.stable)
  have hχ : 0 ≤ P.χ := div_nonneg P.link_pos.le P.poolStar_pos.le
  have hfactor : 0 ≤ P.ν * U / P.poolStar :=
    div_nonneg (mul_nonneg P.rate_pos.le hU) P.poolStar_pos.le
  have hi : IntervalIntegrable
      (fun s ↦ Real.exp (-(P.ν * (1 - P.χ)) * (d + s))) volume 0 L :=
    (Real.continuous_exp.comp
      (continuous_const.mul (continuous_const.add continuous_id))).intervalIntegrable _ _
  have hb : ‖∫ s in (0 : ℝ)..L, transition m P.ν P.χ (d + s) (centredPulse a)‖ ≤
      ∫ s in (0 : ℝ)..L, Real.exp (-(P.ν * (1 - P.χ)) * (d + s)) := by
    apply intervalIntegral.norm_integral_le_of_norm_le hL _ hi
    exact Filter.Eventually.of_forall fun s hs ↦ by
      calc
        _ ≤ ‖transition m P.ν P.χ (d + s)‖ * ‖centredPulse a‖ :=
          ContinuousLinearMap.le_opNorm _ _
        _ ≤ Real.exp (-P.ν * (1 - P.χ) * (d + s)) * 1 :=
          mul_le_mul (transition_norm P.dimension_pos P.rate_pos.le hχ (by linarith [hs.1]))
            (centredPulse_norm P.dimension_pos a) (norm_nonneg _) (Real.exp_pos _).le
        _ = _ := by simp only [mul_one, neg_mul]
  unfold pulseIntegral
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hfactor]
  calc
    _ ≤ (P.ν * U / P.poolStar) *
        (∫ s in (0 : ℝ)..L, Real.exp (-(P.ν * (1 - P.χ)) * (d + s))) :=
      mul_le_mul_of_nonneg_left hb hfactor
    _ = _ := by
      rw [integral_decay _ _ _ hk.ne']
      have hν := P.rate_pos.ne'
      field_simp

end
end MindFormal.ConditionalNewsChain
