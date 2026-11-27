import MindFormal.Tools.ActivityConvolution
import MindFormal.Tools.A595Carried.ConvolutionRestart
set_option linter.style.header false

/-! Fixed support includes its own contribution in the denominator. The
background and persistent extra load are retained at every time. -/
namespace MindFormal.A881MovingReturn
noncomputable section
open Set MeasureTheory

structure FixedSupport where
  σ : ℝ
  z : ℝ
  background : ℝ
  persistent : ℝ
  D : ℝ
  δ : ℝ
  g : ℝ
  floor_positive : 0 < σ
  support_positive : 0 < z
  background_nonnegative : 0 ≤ background
  persistent_nonnegative : 0 ≤ persistent
  load_nonnegative : 0 ≤ D
  rate_positive : 0 < δ
  inhibition_nonnegative : 0 ≤ g

def FixedSupport.base (F : FixedSupport) : ℝ := F.σ + F.z + F.background + F.persistent
def FixedSupport.pool (F : FixedSupport) (t : ℝ) : ℝ :=
  F.base + F.D * Real.exp (-F.δ * t)
def FixedSupport.target (F : FixedSupport) (t : ℝ) : ℝ :=
  max (F.z / F.pool t - F.g) 0
def FixedSupport.slack (F : FixedSupport) (level : ℝ) : ℝ :=
  F.z / (F.g + level) - F.base
def switchTime (δ D s : ℝ) : ℝ := max 0 (Real.log (D / s) / δ)
def FixedSupport.horizon (F : FixedSupport) (ν α ε : ℝ) : ℝ :=
  switchTime F.δ F.D (F.slack (α + 2 * ε)) + Real.log ((α + 2 * ε) / ε) / ν

theorem FixedSupport.base_positive (F : FixedSupport) : 0 < F.base := by
  dsimp [FixedSupport.base]
  linarith [F.floor_positive, F.support_positive, F.background_nonnegative,
    F.persistent_nonnegative]

theorem FixedSupport.pool_positive (F : FixedSupport) (t : ℝ) : 0 < F.pool t := by
  dsimp [FixedSupport.pool]
  exact add_pos_of_pos_of_nonneg F.base_positive (mul_nonneg F.load_nonnegative
    (Real.exp_pos _).le)

theorem FixedSupport.target_continuous (F : FixedSupport) : Continuous F.target := by
  have hp : Continuous F.pool := by unfold FixedSupport.pool; fun_prop
  unfold FixedSupport.target
  exact ((continuous_const.div hp (fun t => (F.pool_positive t).ne')).sub
    continuous_const).max continuous_const

theorem switchTime_nonnegative (δ D s : ℝ) : 0 ≤ switchTime δ D s := le_max_left _ _

theorem load_after_switch {δ D s t : ℝ} (hδ : 0 < δ) (hD : 0 ≤ D)
    (hs : 0 < s) (ht : switchTime δ D s ≤ t) : D * Real.exp (-δ * t) ≤ s := by
  by_cases hz : D = 0
  · simp [hz, hs.le]
  have hDp : 0 < D := lt_of_le_of_ne hD (Ne.symm hz)
  have hlog : Real.log (D / s) ≤ δ * t := by
    have hh := (le_max_right 0 (Real.log (D / s) / δ)).trans ht
    simpa only [mul_comm] using (div_le_iff₀ hδ).mp hh
  have he := Real.exp_le_exp.mpr (neg_le_neg hlog)
  rw [Real.exp_neg (Real.log (D / s)), Real.exp_log (div_pos hDp hs)] at he
  have hm := mul_le_mul_of_nonneg_left he hD
  have hc : D * (D / s)⁻¹ = s := by field_simp
  simpa only [neg_mul] using hm.trans_eq hc

theorem FixedSupport.target_after_switch (F : FixedSupport) {level t : ℝ}
    (hl : 0 < level) (hs : 0 < F.slack level)
    (ht : switchTime F.δ F.D (F.slack level) ≤ t) : level ≤ F.target t := by
  have hload := load_after_switch F.rate_positive F.load_nonnegative hs ht
  have hg : 0 < F.g + level := add_pos_of_nonneg_of_pos F.inhibition_nonnegative hl
  have hp : F.pool t ≤ F.z / (F.g + level) := by
    dsimp [FixedSupport.pool, FixedSupport.slack] at *
    linarith
  have hz : (F.g + level) * F.pool t ≤ F.z := by
    simpa only [mul_comm] using (le_div_iff₀ hg).mp hp
  have hf : F.g + level ≤ F.z / F.pool t := (le_div_iff₀ (F.pool_positive t)).mpr hz
  exact (by linarith : level ≤ F.z / F.pool t - F.g).trans (le_max_left _ _)

theorem constant_convolution {ν : ℝ} (hν : 0 < ν) (x c t : ℝ) :
    expConv ν x (fun _ => c) t = Real.exp (-ν * t) * x + c * (1 - Real.exp (-ν * t)) := by
  rw [expConv_eq, intervalIntegral.integral_mul_const]
  rw [← mul_assoc, expKernel_integral hν t]
  ring

theorem FixedSupport.activity_nonnegative (F : FixedSupport) {ν x t : ℝ}
    (hν : 0 < ν) (hx : 0 ≤ x) (ht : 0 ≤ t) : 0 ≤ expConv ν x F.target t := by
  rw [expConv_eq]
  apply add_nonneg (mul_nonneg (Real.exp_pos _).le hx)
  exact mul_nonneg hν.le (intervalIntegral.integral_nonneg ht (fun s _ =>
    mul_nonneg (Real.exp_pos _).le (le_max_right _ _)))

/-- R12, with positive clearance for every positive fading rate. No
quasistatic premise, zero entry, or activity reset is used. -/
theorem FixedSupport.return_bound (F : FixedSupport) {ν x α ε : ℝ}
    (hν : 0 < ν) (hx : 0 ≤ x) (hα : 0 < α) (hε : 0 < ε)
    (hs : 0 < F.slack (α + 2 * ε)) :
    0 ≤ F.horizon ν α ε ∧
      α + ε ≤ expConv ν x F.target (F.horizon ν α ε) := by
  let b := switchTime F.δ F.D (F.slack (α + 2 * ε))
  let r := Real.log ((α + 2 * ε) / ε) / ν
  have hb : 0 ≤ b := switchTime_nonnegative _ _ _
  have hp : 0 < (α + 2 * ε) / ε := div_pos (by linarith) hε
  have hrat : 1 ≤ (α + 2 * ε) / ε := (le_div_iff₀ hε).mpr (by linarith)
  have hr : 0 ≤ r := div_nonneg (Real.log_nonneg hrat) hν.le
  have he : Real.exp (-ν * r) = ε / (α + 2 * ε) := by
    have hm : -ν * r = -Real.log ((α + 2 * ε) / ε) := by dsimp [r]; field_simp
    rw [hm, Real.exp_neg, Real.exp_log hp]
    field_simp
  have hmono := expConv_mono hν hr (F.activity_nonnegative hν hx hb)
    intervalIntegrable_const ((F.target_continuous.comp (by fun_prop :
      Continuous (fun s : ℝ => b + s))).intervalIntegrable _ _)
    (fun s hs' => F.target_after_switch (by linarith : 0 < α + 2 * ε) hs (by
      dsimp [b] at *; linarith [hs'.1]))
  rw [constant_convolution hν 0 (α + 2 * ε) r, mul_zero, zero_add, he] at hmono
  have hid := A595Carried.expConv_restart (ν := ν) (x := x) (a := b) (t := r) F.target
    (F.target_continuous.intervalIntegrable _ _) (F.target_continuous.intervalIntegrable _ _)
  have hcalc : (α + 2 * ε) * (1 - ε / (α + 2 * ε)) = α + ε := by
    field_simp
    ring
  dsimp only [Function.comp_def] at hmono
  rw [hcalc, ← hid] at hmono
  exact ⟨add_nonneg hb hr, hmono⟩

end
end MindFormal.A881MovingReturn
