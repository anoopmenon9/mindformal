import Mathlib

set_option linter.style.header false

namespace MindFormal.A595Carried
noncomputable section
open Set MeasureTheory

def circulatingField (z : ℝ × ℝ) : ℝ × ℝ :=
  (1/16 - (3/16)*z.1 - (1/8)*z.2,
    1/32 - (1/32)*z.1 - (3/16)*z.2)

def circulatingDistance (z : ℝ × ℝ) : ℝ :=
  (1/4)*(z.1 - 1/4)^2 + (z.2 - 1/8)^2

theorem integral_affine_unit (a b : ℝ) :
    (∫ s in (0 : ℝ)..1, a*s+b) = a/2+b := by
  have hd (s : ℝ) : HasDerivAt (fun t ↦ (a/2)*t^2+b*t) (a*s+b) s := by
    convert (((hasDerivAt_id s).pow 2).const_mul (a/2)).add
      ((hasDerivAt_id s).const_mul b) using 1
    · rfl
    · simp only [id_eq]
      ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hd s)
    ((by fun_prop : Continuous fun s : ℝ ↦ a*s+b).intervalIntegrable _ _)]
  norm_num

/-- The Euclidean one-form has a nonzero period on the unit rectangle. -/
theorem circulating_period :
    (∫ s in (0 : ℝ)..1, (circulatingField (s,0)).1) +
    (∫ s in (0 : ℝ)..1, (circulatingField (1,s)).2) -
    (∫ s in (0 : ℝ)..1, (circulatingField (s,1)).1) -
    (∫ s in (0 : ℝ)..1, (circulatingField (0,s)).2) = 3/32 := by
  have he (a b : ℝ) (f : ℝ → ℝ) (h : ∀ s, f s = a*s+b) :
      (∫ s in (0 : ℝ)..1, f s) = a/2+b := by
    rw [show f = fun s ↦ a*s+b from funext h]
    exact integral_affine_unit a b
  rw [he (-(3/16)) (1/16) _ (fun s ↦ by dsimp [circulatingField]; ring),
    he (-(3/16)) 0 _ (fun s ↦ by dsimp [circulatingField]; ring),
    he (-(3/16)) (-(1/16)) _ (fun s ↦ by dsimp [circulatingField]; ring),
    he (-(3/16)) (1/32) _ (fun s ↦ by dsimp [circulatingField]; ring)]
  norm_num

theorem circulating_distance_derivative {z : ℝ → ℝ × ℝ} {t : ℝ}
    (hz : HasDerivAt z (circulatingField (z t)) t) :
    HasDerivAt (fun s ↦ circulatingDistance (z s))
      (-((1/16)*(z t).1-(1/64))*(z t).1 +
        (1/4)*((1/16)*(z t).1-(1/64)) -
        (1/4)*((z t).2-1/8)^2 -
        (1/2)*((1/4)*((z t).1-1/4)+(1/2)*((z t).2-1/8))^2) t := by
  have h1 : HasDerivAt (fun s ↦ (z s).1) (circulatingField (z t)).1 t :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hz
  have h2 : HasDerivAt (fun s ↦ (z s).2) (circulatingField (z t)).2 t :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hz
  convert (((h1.sub_const (1/4)).pow 2).const_mul (1/4)).add
    ((h2.sub_const (1/8)).pow 2) using 1
  · rfl
  · simp only [circulatingField]
    ring

/-- The simpler square form makes strict descent transparent. -/
theorem circulating_descent {z : ℝ → ℝ × ℝ} {t : ℝ}
    (hz : HasDerivAt z (circulatingField (z t)) t) :
    HasDerivAt (fun s ↦ circulatingDistance (z s))
      (-((1/16)*((z t).1-1/4)^2 + (1/4)*((z t).2-1/8)^2 +
        (1/2)*((1/4)*((z t).1-1/4)+(1/2)*((z t).2-1/8))^2)) t := by
  convert circulating_distance_derivative hz using 1
  ring

theorem circulating_strict {z : ℝ × ℝ} (hz : z ≠ (1 / 4, 1 / 8)) :
    0 < (1/16)*(z.1-1/4)^2 + (1/4)*(z.2-1/8)^2 +
      (1/2)*((1/4)*(z.1-1/4)+(1/2)*(z.2-1/8))^2 := by
  have hn : z.1 ≠ 1/4 ∨ z.2 ≠ 1/8 := by
    by_contra h
    push Not at h
    exact hz (Prod.ext h.1 h.2)
  rcases hn with h | h
  · nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr h), sq_nonneg (z.2-1/8),
      sq_nonneg ((1/4)*(z.1-1/4)+(1/2)*(z.2-1/8))]
  · nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr h), sq_nonneg (z.1-1/4),
      sq_nonneg ((1/4)*(z.1-1/4)+(1/2)*(z.2-1/8))]

end
end MindFormal.A595Carried
