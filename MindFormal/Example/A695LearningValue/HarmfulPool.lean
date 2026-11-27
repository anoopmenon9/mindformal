import MindFormal.Example.A695LearningValue.HarmfulRowExpansion

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695LearningValue.Harmful
noncomputable section
open Set MeasureTheory
open scoped BigOperators NNReal
attribute [local instance] Classical.decEq Classical.propDecidable

def rowSum (eps : ℝ) (ρ : SmallPause) (t : ℝ) : ℝ :=
  w eps ρ 0 0 t + w eps ρ 1 0 t + w eps ρ 2 0 t

def phasePool (eps : ℝ) (ρ : SmallPause) (t : ℝ) : ℝ :=
  5 + Sx eps ρ t * rowSum eps ρ t

theorem input_formula (eps : ℝ) (ρ : SmallPause) {t : ℝ}
    (ht : 0 ≤ t) (ht3 : t ≤ 3 * (ρ : ℝ)) (i : Fin 3) :
    assembledInputs (R eps ρ).data ((R eps ρ).input t) ((R eps ρ).pulse t)
      ((R eps ρ).state t) i = drive eps ρ i t + Sx eps ρ t * w eps ρ i 0 t := by
  have he : assembledInputs (R eps ρ).data ((R eps ρ).input t) ((R eps ρ).pulse t)
      ((R eps ρ).state t) i =
      max (drive eps ρ i t + ∑ j : Fin 3, w eps ρ i j t * x eps ρ j t) 0 := by
    rw [R_input]
    norm_num [assembledInputs,rawInput,R,mind,Holding.withClock,data,
      RationalMind.toInstance,EquationInstance.drift,positivePartTransform,
      oneContentDriftData,x,w,drive]
  rw [he]
  have hw (j : Fin 3) := columns_equal eps ρ ht ht3 i j 0
  simp only [hw,sum_three]
  have hh : drive eps ρ i t +
      (w eps ρ i 0 t * x eps ρ 0 t + w eps ρ i 0 t * x eps ρ 1 t +
        w eps ρ i 0 t * x eps ρ 2 t) =
      drive eps ρ i t + Sx eps ρ t * w eps ρ i 0 t := by unfold Sx; ring
  rw [hh,max_eq_left]
  exact add_nonneg (drive_bounds eps ρ i ht).1
    (mul_nonneg (Sx_bounds eps ρ ht).1 (w_nonnegative eps ρ ht ht3 i 0))

theorem phase_pool_formula (eps : ℝ) (ρ : SmallPause) (k : ℕ) (hk : k < 3)
    {t : ℝ} (ht : (k : ℝ) * (ρ : ℝ) ≤ t)
    (ht1 : t < ((k : ℝ) + 1) * (ρ : ℝ)) :
    pool 1 (assembledInputs (R eps ρ).data ((R eps ρ).input t) ((R eps ρ).pulse t)
      ((R eps ρ).state t)) = phasePool eps ρ t := by
  have ht0 : 0 ≤ t := (mul_nonneg (Nat.cast_nonneg _) ρ.property.1.le).trans ht
  have ht3 : t ≤ 3 * (ρ : ℝ) := by
    have hkr : (k : ℝ) + 1 ≤ 3 := by exact_mod_cast hk
    exact ht1.le.trans (mul_le_mul_of_nonneg_right hkr ρ.property.1.le)
  have hd (i : Fin 3) : drive eps ρ i t = phaseDrive k i := by
    unfold drive phaseDrive
    rw [pulse_slot eps ρ k hk ht ht1]
  have hs : phaseDrive k 0 + phaseDrive k 1 + phaseDrive k 2 = 4 := by
    interval_cases k <;> norm_num [phaseDrive,input,turn]
  dsimp [pool]
  rw [sum_three]
  simp only [input_formula eps ρ ht0 ht3,hd]
  dsimp [phasePool,rowSum]
  linarith [hs]

theorem phase_pool_bounds (eps : ℝ) (ρ : SmallPause) {t : ℝ}
    (ht : 0 ≤ t) (ht3 : t ≤ 3 * (ρ : ℝ)) :
    5 ≤ phasePool eps ρ t ∧ phasePool eps ρ t ≤ 5 + 6 * t := by
  have hS := Sx_bounds eps ρ ht
  have hw0 := w_nonnegative eps ρ ht ht3 0 0
  have hw1 := w_nonnegative eps ρ ht ht3 1 0
  have hw2 := w_nonnegative eps ρ ht ht3 2 0
  have hW : 0 ≤ rowSum eps ρ t ∧ rowSum eps ρ t ≤ 6 * t := by
    dsimp [rowSum]
    constructor <;> linarith [w_linear_upper eps ρ ht ht3 0 0,
      w_linear_upper eps ρ ht ht3 1 0,w_linear_upper eps ρ ht ht3 2 0]
  have hp := mul_nonneg hS.1 hW.1
  have hu := mul_le_mul hS.2 hW.2 hW.1 (by norm_num : (0 : ℝ) ≤ 1)
  dsimp [phasePool]
  constructor <;> nlinarith

/-- All off branches are checked against the complete three-row pool. -/
theorem target_off (eps : ℝ) (ρ : SmallPause) {t : ℝ}
    (ht : 0 ≤ t) (ht3 : t ≤ 3 * (ρ : ℝ)) (i : Fin 3)
    (hi : i ≠ 2) (hq : (R eps ρ).pulse t i = 0) : target eps ρ i t = 0 := by
  let J := assembledInputs (R eps ρ).data ((R eps ρ).input t) ((R eps ρ).pulse t)
    ((R eps ρ).state t)
  have hp : 1 ≤ pool 1 J := by
    dsimp [pool]
    exact le_add_of_nonneg_right (Finset.sum_nonneg (fun j _ ↦
      (R eps ρ).data.transform.nonneg _))
  have hj : J i = Sx eps ρ t * w eps ρ i 0 t := by
    rw [show J i = _ from input_formula eps ρ ht ht3 i]
    simp [drive,input,hi,hq]
  have hu : J i ≤ 2 * t := by
    rw [hj]
    have hh := mul_le_mul (Sx_bounds eps ρ ht).2 (w_linear_upper eps ρ ht ht3 i 0)
      (w_nonnegative eps ρ ht ht3 i 0) (by norm_num : (0 : ℝ) ≤ 1)
    simpa using hh
  change max (J i / pool 1 J - 1/20) 0 = 0
  rw [max_eq_right]
  have hshare : J i / pool 1 J ≤ 1/20 := by
    apply (div_le_iff₀ (by linarith : 0 < pool 1 J)).mpr
    nlinarith [ρ.property.2]
  linarith

theorem target_on (eps : ℝ) (ρ : SmallPause) (k : ℕ) (hk : k < 3)
    {t : ℝ} (ht : (k : ℝ) * (ρ : ℝ) ≤ t)
    (ht1 : t < ((k : ℝ) + 1) * (ρ : ℝ)) :
    target eps ρ (turn k) t =
      (1 + Sx eps ρ t * w eps ρ (turn k) 0 t) / phasePool eps ρ t - 1/20 := by
  have ht0 : 0 ≤ t := (mul_nonneg (Nat.cast_nonneg _) ρ.property.1.le).trans ht
  have ht3 : t ≤ 3 * (ρ : ℝ) := by
    have hkr : (k : ℝ) + 1 ≤ 3 := by exact_mod_cast hk
    exact ht1.le.trans (mul_le_mul_of_nonneg_right hkr ρ.property.1.le)
  have hi : turn k ≠ 2 := by
    intro he
    have hh := congrArg Fin.val he
    dsimp [turn] at hh
    omega
  have hd : drive eps ρ (turn k) t = 1 := by
    simp [drive,input,hi,pulse_slot eps ρ k hk ht ht1]
  unfold target normalizedTarget
  rw [phase_pool_formula eps ρ k hk ht ht1,input_formula eps ρ ht0 ht3,hd,max_eq_left]
  have hp := phase_pool_bounds eps ρ ht0 ht3
  have hp0 : 0 < phasePool eps ρ t := by linarith
  have hwl := mul_nonneg (Sx_bounds eps ρ ht0).1
    (w_nonnegative eps ρ ht0 ht3 (turn k) 0)
  have hshare : 1/20 ≤ (1 + Sx eps ρ t * w eps ρ (turn k) 0 t) / phasePool eps ρ t := by
    apply (le_div_iff₀ hp0).mpr
    nlinarith [ρ.property.2]
  linarith

theorem second_target_identity (eps : ℝ) (ρ : SmallPause) {t : ℝ}
    (ht : (ρ : ℝ) ≤ t) (ht2 : t < 2 * (ρ : ℝ)) :
    target eps ρ 1 t - 3/20 = Sx eps ρ t *
      (5 * w eps ρ 1 0 t - rowSum eps ρ t) / (5 * phasePool eps ρ t) := by
  have hh := target_on eps ρ 1 (by norm_num) (t := t) (by simpa using ht)
    (by norm_num; exact ht2)
  have ht0 := ρ.property.1.le.trans ht
  have ht3 : t ≤ 3 * (ρ : ℝ) := by linarith [ρ.property.1]
  have hp : phasePool eps ρ t ≠ 0 := by
    linarith [(phase_pool_bounds eps ρ ht0 ht3).1]
  norm_num [turn] at hh
  rw [hh]
  unfold phasePool at hp ⊢
  field_simp
  ring

end
end MindFormal.A695LearningValue.Harmful
