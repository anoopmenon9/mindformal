import MindFormal.Example.A695LearningValue.HarmfulSurvival

set_option linter.style.header false

namespace MindFormal.A695LearningValue.Harmful
noncomputable section

theorem need_lt_trough (ρ : SmallPause) : need ρ < trough ρ := by
  unfold need chi
  nlinarith [sq_pos_of_pos ρ.property.1]

theorem need_above_off (ρ : SmallPause) : trough ρ * Real.exp (-(ρ : ℝ)) < need ρ := by
  let E := Real.exp (ρ : ℝ)
  let d := Real.exp (-(ρ : ℝ))
  have hd0 : 0 ≤ d := (Real.exp_pos _).le
  have hd1 : 1-(ρ : ℝ) ≤ d := by
    have hh := Real.add_one_le_exp (-(ρ : ℝ)); dsimp [d]; linarith
  have hd2 : d ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [ρ.property.1])
  have he : E * d = 1 := by dsimp [E,d]; rw [← Real.exp_add]; simp
  have hE : 1+(ρ : ℝ) ≤ E := by
    have hh := Real.add_one_le_exp (ρ : ℝ); dsimp [E]; linarith
  have hm := mul_le_mul_of_nonneg_right hE hd0
  have hr := mul_le_mul_of_nonneg_left hd1 ρ.property.1.le
  have hgap : (ρ : ℝ)/2 ≤ 1-d := by
    have hu := mul_le_mul_of_nonneg_left ρ.property.2 ρ.property.1.le
    nlinarith
  have htr := mul_le_mul (trough_bounds ρ).1 hgap
    (by linarith : 0 ≤ (ρ : ℝ)/2) (trough_positive ρ).le
  have hu := mul_le_mul_of_nonneg_left ρ.property.2 ρ.property.1.le
  unfold need chi
  change trough ρ * d < _
  nlinarith [ρ.property.1]

theorem need_lower (ρ : SmallPause) : 3/50 < need ρ := by
  have ht := (trough_bounds ρ).1
  have hu := mul_le_mul_of_nonneg_left ρ.property.2 ρ.property.1.le
  unfold need chi
  nlinarith [ρ.property.2]

def maintenanceBudget (ρ : SmallPause) : ℝ :=
  Real.log (1+(3/20)*(Real.exp (ρ : ℝ)-1)/need ρ)/(ρ : ℝ)

def initialWaitBudget (ρ : SmallPause) : ℝ :=
  1+Real.log (itemStart ρ/need ρ)/(ρ : ℝ)

def initialCount (ρ : SmallPause) : ℕ :=
  ⌊min (maintenanceBudget ρ) (initialWaitBudget ρ)⌋₊

theorem maintenanceBudget_gt_two (ρ : SmallPause) : 2 < maintenanceBudget ρ := by
  let E := Real.exp (ρ : ℝ)
  have hE : 1 < E := Real.one_lt_exp_iff.mpr ρ.property.1
  have hden : 0 < E+1 := by linarith
  have hn := need_lt_trough ρ
  change need ρ < (3/20)/(E+1) at hn
  have hm := (lt_div_iff₀ hden).mp hn
  have hprod := mul_lt_mul_of_pos_right hm (show 0 < E-1 by linarith)
  have hquot : E^2-1 < (3/20)*(E-1)/need ρ := by
    apply (lt_div_iff₀ (need_positive ρ)).mpr
    nlinarith
  have hA : Real.exp (2*(ρ : ℝ)) < 1+(3/20)*(E-1)/need ρ := by
    rw [show 2*(ρ : ℝ)=(ρ : ℝ)+(ρ : ℝ) by ring,Real.exp_add]
    change E*E < _
    nlinarith
  have hp : 0 < 1+(3/20)*(E-1)/need ρ := (Real.exp_pos _).trans hA
  have hl := (Real.lt_log_iff_exp_lt hp).mpr hA
  unfold maintenanceBudget
  apply (lt_div_iff₀ ρ.property.1).mpr
  exact hl

theorem initialWaitBudget_bounds (ρ : SmallPause) :
    2 < initialWaitBudget ρ ∧ initialWaitBudget ρ < 3 := by
  let E := Real.exp (ρ : ℝ)
  let d := Real.exp (-(ρ : ℝ))
  have hE : 0 < E := Real.exp_pos _
  have he : E*d=1 := by dsimp [E,d]; rw [← Real.exp_add]; simp
  have hn := need_positive ρ
  have hlo : E < itemStart ρ/need ρ := by
    apply (lt_div_iff₀ hn).mpr
    exact mul_lt_mul_of_pos_left (need_lt_trough ρ) hE
  have heq : (trough ρ*d)*E^2=itemStart ρ := by
    calc
      _ = (E*d)*(E*trough ρ) := by ring
      _ = E*trough ρ := by rw [he,one_mul]
      _ = _ := rfl
  have hhi : itemStart ρ/need ρ < E^2 := by
    apply (div_lt_iff₀ hn).mpr
    have hh := mul_lt_mul_of_pos_right (need_above_off ρ) (sq_pos_of_pos hE)
    rw [heq] at hh
    simpa only [mul_comm] using hh
  have hp : 0 < itemStart ρ/need ρ := div_pos (itemStart_positive ρ) hn
  have hl := (Real.lt_log_iff_exp_lt hp).mpr hlo
  have he2 : E^2=Real.exp (2*(ρ : ℝ)) := by
    rw [show 2*(ρ : ℝ)=(ρ : ℝ)+(ρ : ℝ) by ring,Real.exp_add]
    dsimp [E]
    ring
  rw [he2] at hhi
  have hu := (Real.log_lt_iff_lt_exp hp).mpr hhi
  have hl' : 1 < Real.log (itemStart ρ/need ρ)/(ρ : ℝ) :=
    (lt_div_iff₀ ρ.property.1).mpr (by linarith)
  have hu' : Real.log (itemStart ρ/need ρ)/(ρ : ℝ) < 2 :=
    (div_lt_iff₀ ρ.property.1).mpr hu
  unfold initialWaitBudget
  constructor <;> linarith

theorem initialCount_eq_two (ρ : SmallPause) : initialCount ρ = 2 := by
  apply (Nat.floor_eq_iff' (by decide : (2 : ℕ) ≠ 0)).mpr
  norm_num only [Nat.cast_ofNat]
  exact ⟨le_min (maintenanceBudget_gt_two ρ).le (initialWaitBudget_bounds ρ).1.le,
    (min_le_right _ _).trans_lt (initialWaitBudget_bounds ρ).2⟩

/-- The third-item maintenance test also fails, independently of its wait. -/
theorem frozen_three_fails (ρ : SmallPause) :
    (3/20)/(Real.exp (ρ : ℝ)^2+Real.exp (ρ : ℝ)+1) < need ρ := by
  have hE : 1 ≤ Real.exp (ρ : ℝ) := Real.one_le_exp ρ.property.1.le
  have hp : 0 < Real.exp (ρ : ℝ)^2+Real.exp (ρ : ℝ)+1 := by positivity
  apply (div_lt_iff₀ hp).mpr
  have hs : 3 ≤ Real.exp (ρ : ℝ)^2+Real.exp (ρ : ℝ)+1 := by nlinarith
  have hh := mul_le_mul_of_nonneg_left hs (need_positive ρ).le
  nlinarith [need_lower ρ]

end
end MindFormal.A695LearningValue.Harmful
