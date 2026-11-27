import Mathlib

set_option linter.style.header false

namespace MindFormal.CompanionTransactions
noncomputable section
open Set MeasureTheory

def quadraticFactor (p : ℝ → ℝ) (t : ℝ) : ℝ :=
  Real.exp ((p t)^2 - (p 0)^2 - 2 * ∫ s in (0:ℝ)..t, (p s)^2)

theorem quadratic_factor_continuous {p : ℝ → ℝ} (hp : Continuous p) :
    Continuous (quadraticFactor p) := by
  have hi : Continuous (fun t ↦ ∫ s in (0 : ℝ)..t, (p s)^2) :=
    intervalIntegral.continuous_primitive (fun a b ↦ (hp.pow 2).intervalIntegrable a b) 0
  exact Real.continuous_exp.comp (((hp.pow 2).sub continuous_const).sub
    (continuous_const.mul hi))

theorem quadratic_factor_ne_zero (p : ℝ → ℝ) (t : ℝ) : quadraticFactor p t ≠ 0 :=
  (Real.exp_pos _).ne'

/-- The actual derivative-of-presence contribution integrates to a
quadratic endpoint term; it is not discarded as a quiet comparison. -/
theorem quadratic_loss_identity (p r : ℝ → ℝ) (hp : Continuous p) (hr : Continuous r)
    (hd : ∀ s : ℝ, 0 ≤ s → HasDerivWithinAt p (r s) (Ici 0) s)
    {t : ℝ} (ht : 0 ≤ t) :
    (∫ s in (0:ℝ)..t, 2*p s*(p s-r s)) =
      (p 0)^2 - (p t)^2 + 2 * ∫ s in (0:ℝ)..t, (p s)^2 := by
  have he : (∫ s in (0:ℝ)..t, 2*p s*r s) = (p t)^2 - (p 0)^2 := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht (hp.pow 2).continuousOn
    · intro s hs
      convert ((hd s hs.1.le).hasDerivAt (Ici_mem_nhds hs.1)).pow 2 using 1
      ring
    · exact ((continuous_const.mul hp).mul hr).intervalIntegrable _ _
  have hf : (fun s ↦ 2*p s*(p s-r s)) =
      fun s ↦ 2*(p s)^2 - 2*p s*r s := by funext s; ring
  have h1 : IntervalIntegrable (fun s : ℝ ↦ 2*(p s)^2) volume 0 t :=
    (show Continuous (fun s : ℝ ↦ 2*(p s)^2) from by fun_prop).intervalIntegrable _ _
  have h2 : IntervalIntegrable (fun s : ℝ ↦ 2*p s*r s) volume 0 t :=
    (show Continuous (fun s : ℝ ↦ 2*p s*r s) from by fun_prop).intervalIntegrable _ _
  rw [hf, intervalIntegral.integral_sub h1 h2, intervalIntegral.integral_const_mul, he]
  ring

theorem quadratic_factor_eq_loss (p r : ℝ → ℝ) (hp : Continuous p) (hr : Continuous r)
    (hd : ∀ s : ℝ, 0 ≤ s → HasDerivWithinAt p (r s) (Ici 0) s)
    {t : ℝ} (ht : 0 ≤ t) :
    quadraticFactor p t = Real.exp (-(∫ s in (0:ℝ)..t, 2*p s*(p s-r s))) := by
  rw [quadratic_loss_identity p r hp hr hd ht,quadraticFactor]
  congr 1
  ring

/-- Uniform pathwise factor bounds from the true physical presence band.
The input/world and the original noises do not enter these inequalities. -/
theorem quadratic_factor_bounds (p : ℝ → ℝ) (hp : Continuous p)
    (hp0 : p 0 = 1 / 2) {t : ℝ} (ht : 0 ≤ t)
    (hb : ∀ s ∈ Icc 0 t, p s ∈ Icc (0 : ℝ) 1) :
    0 < quadraticFactor p t ∧
      Real.exp (-1/4-2*t) ≤ quadraticFactor p t ∧
      quadraticFactor p t ≤ Real.exp (3/4) ∧ quadraticFactor p t < Real.exp 1 := by
  have hi0 : 0 ≤ ∫ s in (0:ℝ)..t, (p s)^2 :=
    intervalIntegral.integral_nonneg ht (fun _ _ ↦ sq_nonneg _)
  have hi1 : (∫ s in (0:ℝ)..t, (p s)^2) ≤ t := by
    have h := intervalIntegral.integral_mono_on ht
      (show IntervalIntegrable (fun s : ℝ ↦ (p s)^2) volume 0 t from
        (hp.pow 2).intervalIntegrable _ _)
      (show IntervalIntegrable (fun _ : ℝ ↦ (1:ℝ)) volume 0 t from intervalIntegrable_const)
      (fun s hs ↦ ?_)
    · simpa using h
    · have hs' := hb s hs
      nlinarith [hs'.1,hs'.2]
  have hpt := hb t ⟨ht,le_rfl⟩
  have hlo : -1/4-2*t ≤ (p t)^2-(p 0)^2-2*∫ s in (0:ℝ)..t, (p s)^2 := by
    rw [hp0]
    nlinarith [sq_nonneg (p t)]
  have hhi : (p t)^2-(p 0)^2-2*∫ s in (0:ℝ)..t, (p s)^2 ≤ 3/4 := by
    rw [hp0]
    nlinarith [hpt.1,hpt.2]
  exact ⟨Real.exp_pos _,Real.exp_le_exp.mpr hlo,Real.exp_le_exp.mpr hhi,
    (Real.exp_le_exp.mpr hhi).trans_lt (Real.exp_lt_exp.mpr (by norm_num))⟩

end
end MindFormal.CompanionTransactions
