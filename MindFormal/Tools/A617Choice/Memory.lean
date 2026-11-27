import MindFormal.Tools.ActivityConvolution
import MindFormal.Tools.A617Judgment.EpisodePulseCoefficients
import MindFormal.Tools.A617Choice.Held

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A617Choice
noncomputable section
open MeasureTheory Set
open scoped NNReal

/-- DW1.5, including the discounted actual entering trace. -/
theorem retained_trace_error {ρ r₀ b t : ℝ} (hρ : 0 < ρ) (ht : 0 ≤ t)
    (x error : ℝ → ℝ) (hx : Continuous x)
    (he : IntervalIntegrable error volume 0 t)
    (herror : ∀ s ∈ Icc 0 t, |x s - b| ≤ error s) :
    |expConv ρ r₀ x t - b| ≤ Real.exp (-ρ * t) * |r₀ - b| +
      ρ * ∫ s in 0..t, Real.exp (-ρ * (t - s)) * error s := by
  let K := fun s : ℝ ↦ Real.exp (-ρ * (t - s))
  have hk : Continuous K := by dsimp [K]; fun_prop
  have hxi : IntervalIntegrable (fun s ↦ K s * x s) volume 0 t :=
    (hk.mul hx).intervalIntegrable 0 t
  have hb : IntervalIntegrable (fun s ↦ K s * b) volume 0 t :=
    (hk.mul continuous_const).intervalIntegrable 0 t
  have hs : expConv ρ r₀ x t - b = Real.exp (-ρ * t) * (r₀ - b) +
      ρ * ∫ s in 0..t, K s * (x s - b) := by
    rw [expConv_eq]
    change Real.exp (-ρ * t) * r₀ + ρ * (∫ s in 0..t, K s * x s) - b =
      Real.exp (-ρ * t) * (r₀ - b) + ρ * ∫ s in 0..t, K s * (x s - b)
    simp_rw [mul_sub]
    rw [intervalIntegral.integral_sub hxi hb, intervalIntegral.integral_mul_const]
    have hu := expKernel_integral hρ t
    change ρ * (∫ s in 0..t, K s) = 1 - Real.exp (-ρ * t) at hu
    linear_combination b * hu
  rw [hs]
  apply (abs_add_le _ _).trans
  rw [abs_mul, abs_of_pos (Real.exp_pos _), abs_mul, abs_of_pos hρ]
  apply add_le_add_right
  apply mul_le_mul_of_nonneg_left _ hρ.le
  apply (intervalIntegral.abs_integral_le_integral_abs ht).trans
  apply intervalIntegral.integral_mono_on ht
    ((hk.mul (hx.sub continuous_const)).abs.intervalIntegrable 0 t)
    (he.continuousOn_mul hk.continuousOn)
  intro s hs
  change |K s * (x s - b)| ≤ K s * error s
  rw [abs_mul, abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul_of_nonneg_left (herror s hs) (Real.exp_pos _).le

/-- DW1.6 on the stated containing trace box, with maximum-norm errors. -/
theorem presence_substitution {Λ : Type*} [Fintype Λ]
    {box : Set (Λ → ℝ)} {c : (Λ → ℝ) → ℝ} {K : ℝ≥0}
    (hc : LipschitzOnWith K c box) {r b : Λ → ℝ}
    (hr : r ∈ box) (hb : b ∈ box) {unit R : ℝ} (hu : 0 < unit)
    (hR : 0 ≤ R) (herr : ∀ l, |r l - b l| ≤ R) :
    |c r / unit - c b / unit| ≤ (K : ℝ) / unit * R := by
  have hd : dist r b ≤ R := (dist_pi_le_iff hR).mpr fun l ↦ by
    simpa only [Real.dist_eq] using herr l
  have he := (hc.dist_le_mul r hr b hb).trans
    (mul_le_mul_of_nonneg_left hd K.coe_nonneg)
  rw [Real.dist_eq] at he
  rw [ ← sub_div, abs_div, abs_of_pos hu]
  calc
    |c r - c b| / unit ≤ ((K : ℝ) * R) / unit := div_le_div_of_nonneg_right he hu.le
    _ = (K : ℝ) / unit * R := by ring

theorem diagonal_calibration {Λ : Type*} (c : (Λ → ℝ) → ℝ) (χ : ℝ)
    (hu : 0 < c (fun _ ↦ χ)) (z : ℝ) :
    c (fun _ ↦ χ * z) / c (fun _ ↦ χ) = z ↔
      c (fun _ ↦ χ * z) = z * c (fun _ ↦ χ) := div_eq_iff hu.ne'

def temporalExposure (ν ρ t : ℝ) : ℝ :=
  if ρ = ν then 1 - (1 + ν * t) * Real.exp (-ν * t)
  else 1 - (ρ * Real.exp (-ν * t) - ν * Real.exp (-ρ * t)) / (ρ - ν)

theorem exponential_integral (k t : ℝ) (hk : k ≠ 0) :
    (∫ s in (0 : ℝ)..t, Real.exp (k * s)) = (Real.exp (k * t) - 1) / k := by
  have hd (s : ℝ) : HasDerivAt (fun s : ℝ ↦ Real.exp (k * s) / k) (Real.exp (k * s)) s := by
    convert (((hasDerivAt_id s).const_mul k).exp).div_const k using 1
    · funext z
      rfl
    · simp only [id_eq, mul_one]
      field_simp [hk]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hd s)
    ((by fun_prop : Continuous fun s : ℝ ↦ Real.exp (k * s)).intervalIntegrable 0 t)]
  simp only [mul_zero, Real.exp_zero]
  ring

/-- DW1.7's two branches are proved by integration; the unit is still the
fixed settled unit. The held activity here is a comparison, not a claim
that the noisy activity path has no innovation. -/
theorem filtered_held (ν ρ a t : ℝ) (hρ : 0 < ρ) :
    expConv ρ 0 (held ν a) t = a * temporalExposure ν ρ t := by
  unfold held
  rw [A617Judgment.Episodes.expConv_zero_mul]
  congr 1
  unfold temporalExposure
  by_cases heq : ρ = ν
  · subst ρ
    rw [ite_eq_left rfl]
    have h := A617Judgment.Episodes.expConv_firstTail ν t
    change expConv ν 0 (A617Judgment.Episodes.firstTail ν) t = _
    simpa only [A617Judgment.Episodes.secondTail,
      mul_comm (Real.exp (-ν * t)) (1 + ν * t)] using h
  · rw [ite_eq_right heq]
    have hne : ρ - ν ≠ 0 := sub_ne_zero.mpr heq
    have hf (s : ℝ) : Real.exp (ρ * s) * (1 - Real.exp (-ν * s)) =
        Real.exp (ρ * s) - Real.exp ((ρ - ν) * s) := by
      rw [mul_sub, mul_one, ← Real.exp_add]
      congr 2
      ring
    unfold expConv
    simp_rw [hf]
    rw [intervalIntegral.integral_sub
      ((by fun_prop : Continuous fun s : ℝ ↦ Real.exp (ρ * s)).intervalIntegrable 0 t)
      ((by fun_prop : Continuous fun s : ℝ ↦ Real.exp ((ρ - ν) * s)).intervalIntegrable 0 t),
      exponential_integral ρ t hρ.ne', exponential_integral (ρ - ν) t hne]
    have hp : Real.exp (-ρ * t) * Real.exp (ρ * t) = 1 := by
      rw [ ← Real.exp_add]
      simp
    have hq : Real.exp (-ρ * t) * Real.exp ((ρ - ν) * t) = Real.exp (-ν * t) := by
      rw [ ← Real.exp_add]
      congr 1
      ring
    field_simp [hρ.ne', hne]
    ring_nf at hp hq ⊢
    linear_combination (ρ - ν) * hp - ρ * hq

theorem linear_exposure {Λ : Type*} [Fintype Λ]
    (L ρ : Λ → ℝ) (ν χ j t : ℝ) (hρ : ∀ l, 0 < ρ l)
    (hχ : 0 < χ) (hL : 0 < ∑ l, L l) :
    (∑ l, L l * expConv (ρ l) 0 (held ν (χ * j)) t) / (χ * ∑ l, L l) =
      j * (∑ l, L l * temporalExposure ν (ρ l) t) / (∑ l, L l) := by
  simp_rw [filtered_held ν _ (χ * j) t (hρ _)]
  have he : (∑ l, L l * (χ * j * temporalExposure ν (ρ l) t)) =
      χ * j * ∑ l, L l * temporalExposure ν (ρ l) t := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro l _
    ring
  rw [he]
  field_simp [hχ.ne', hL.ne']

end
end MindFormal.A617Choice
