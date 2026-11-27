import MindFormal.Chapters.Ch17.ReplayAccounting
import MindFormal.Run.SupportRecords
import MindFormal.Chapters.Ch08.ValueCurves
set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.NumericalCode
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators

def weight (q₀ q₁ : ℝ) : ℝ := q₁ / (q₀ + q₁)
def center (q₀ q₁ old goal : ℝ) : ℝ := (1 - weight q₀ q₁) * old + weight q₀ q₁ * goal

/-- Completing the square preserves the whole intercept, for arbitrary finite codes. -/
theorem complete_square {q₀ q₁ : ℝ} (hq : q₀ + q₁ ≠ 0) (old goal z : ℝ) :
    q₀ * (z-old)^2 + q₁ * (z-goal)^2 =
      (q₀+q₁) * (z-center q₀ q₁ old goal)^2 +
        q₀*q₁/(q₀+q₁) * (old-goal)^2 := by
  unfold center weight
  field_simp [hq]
  ring

/-- I's convolution gives G6, rather than a new numerical update equation. -/
theorem integrated_quadratic (ν H a₀ b₀ old goal z : ℝ) (a b : ℝ → ℝ)
    (ha : IntervalIntegrable a volume 0 H) (hb : IntervalIntegrable b volume 0 H) :
    expConv ν (a₀-b₀*(z-old)^2) (fun t ↦ a t-b t*(z-goal)^2) H =
      expConv ν a₀ a H -
        (Real.exp (-ν*H)*b₀*(z-old)^2 +
          (ν * ∫ t in (0 : ℝ)..H, Real.exp (-ν*(H-t))*b t)*(z-goal)^2) := by
  have hea := ha.continuousOn_mul (g := fun t ↦ Real.exp (-ν*(H-t))) (by fun_prop)
  have heb := hb.continuousOn_mul (g := fun t ↦ Real.exp (-ν*(H-t))) (by fun_prop)
  rw [expConv_eq, expConv_eq]
  have he : (∫ t in (0 : ℝ)..H, Real.exp (-ν*(H-t))*(a t-b t*(z-goal)^2)) =
      (∫ t in (0 : ℝ)..H, Real.exp (-ν*(H-t))*a t) -
        (∫ t in (0 : ℝ)..H, Real.exp (-ν*(H-t))*b t)*(z-goal)^2 := by
    rw [← intervalIntegral.integral_mul_const,
      ← intervalIntegral.integral_sub hea (heb.mul_const _)]
    apply intervalIntegral.integral_congr
    intro t _
    ring
  rw [he]
  ring

/-- G6's weights lie in the unit interval and the response lies on the segment. -/
theorem weighted_shift {q₀ q₁ : ℝ} (h₀ : 0 < q₀) (h₁ : 0 ≤ q₁) (old goal : ℝ) :
    0 ≤ weight q₀ q₁ ∧ weight q₀ q₁ < 1 ∧
    center q₀ q₁ old goal - old = weight q₀ q₁ * (goal-old) ∧
    |center q₀ q₁ old goal - old| ≤ |goal-old| := by
  have hq : 0 < q₀+q₁ := by linarith
  have hγ : 0 ≤ weight q₀ q₁ := div_nonneg h₁ hq.le
  have hγ1 : weight q₀ q₁ < 1 := (div_lt_one hq).mpr (by linarith)
  refine ⟨hγ,hγ1,by unfold center; ring,?_⟩
  rw [show center q₀ q₁ old goal-old = weight q₀ q₁*(goal-old) by unfold center; ring,
    abs_mul, abs_of_nonneg hγ]
  exact mul_le_of_le_one_left (abs_nonneg _) hγ1.le

/-- G7 on any maximizing finite read, retaining both errors, with no unique-grid-gap premise. -/
theorem grid_bound {N : ℕ} (number score : Fin N → ℝ) (chosen nearest : Fin N)
    (a q c err : ℝ) (hq : 0 < q) (he : 0 ≤ err)
    (enclosure : ∀ j, |score j-(a-q*(number j-c)^2)| ≤ err)
    (maximal : score nearest ≤ score chosen) :
    |number chosen-c| ≤ Real.sqrt ((number nearest-c)^2+2*err/q) ∧
    (q*((number chosen-c)^2-(number nearest-c)^2) ≤ 2*err) := by
  have hi := abs_le.mp (enclosure chosen)
  have hj := abs_le.mp (enclosure nearest)
  have hdiff : q*((number chosen-c)^2-(number nearest-c)^2) ≤ 2*err := by linarith
  have hsq : (number chosen-c)^2 ≤ (number nearest-c)^2+2*err/q := by
    have hd : (number chosen-c)^2-(number nearest-c)^2 ≤ 2*err/q :=
      (le_div_iff₀ hq).mpr (by nlinarith [hdiff])
    linarith
  refine ⟨?_,hdiff⟩
  apply (Real.le_sqrt (abs_nonneg _) (by positivity)).mpr
  simpa only [sq_abs] using hsq

theorem unique_grid {N : ℕ} (number score : Fin N → ℝ) (chosen nearest : Fin N)
    (a q c err : ℝ) (hq : 0 < q) (he : 0 ≤ err)
    (enclosure : ∀ j, |score j-(a-q*(number j-c)^2)| ≤ err)
    (maximal : score nearest ≤ score chosen)
    (gap : ∀ j, j ≠ nearest → 2*err < q*((number j-c)^2-(number nearest-c)^2)) :
    chosen = nearest := by
  by_contra hn
  exact (not_lt_of_ge (grid_bound number score chosen nearest a q c err hq he enclosure maximal).2)
    (gap chosen hn)

/-- G8's equal-duration curvature, with fixed opportunity and entering curvature. -/
def delayedCurvature (ν H h cue d : ℝ) : ℝ :=
  cue * Real.exp (-ν*(H-d-h)) * (1-Real.exp (-ν*h))

theorem delayed_derivative {ν H h cue q₀ d old goal : ℝ}
    (hν : 0 < ν) (hh : 0 < h) (hc : 0 < cue) (h₀ : 0 < q₀) :
    let γ := weight q₀ (delayedCurvature ν H h cue d)
    HasDerivAt (fun d ↦ weight q₀ (delayedCurvature ν H h cue d))
      (ν*γ*(1-γ)) d ∧ 0 < ν*γ*(1-γ) ∧
    HasDerivAt (fun d ↦ center q₀ (delayedCurvature ν H h cue d) old goal)
      (ν*γ*(1-γ)*(goal-old)) d := by
  dsimp only
  have hex : 0 < 1-Real.exp (-ν*h) := by
    have he : Real.exp (-ν*h) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
    linarith
  have hd : HasDerivAt (delayedCurvature ν H h cue)
      (ν*delayedCurvature ν H h cue d) d := by
    have hx := (((hasDerivAt_const d H).sub (hasDerivAt_id d)).sub_const h).const_mul (-ν)
    have hx' : HasDerivAt (fun d : ℝ ↦ -ν*(H-d-h)) ν d := by
      convert hx using 1 <;> norm_num
    convert ((hx'.exp.const_mul cue).mul_const (1-Real.exp (-ν*h))) using 1
    · rfl
    · unfold delayedCurvature; ring
  have hp : 0 < delayedCurvature ν H h cue d := mul_pos (mul_pos hc (Real.exp_pos _)) hex
  have hs : q₀+delayedCurvature ν H h cue d ≠ 0 := (add_pos h₀ hp).ne'
  have hw := hd.div (hd.const_add q₀) hs
  have hw' : HasDerivAt (fun d ↦ weight q₀ (delayedCurvature ν H h cue d))
      (ν*weight q₀ (delayedCurvature ν H h cue d)*
        (1-weight q₀ (delayedCurvature ν H h cue d))) d := by
    convert hw using 1
    · rfl
    · unfold weight
      field_simp [hs]
  have hg := weighted_shift h₀ hp.le old goal
  refine ⟨hw',mul_pos (mul_pos hν (div_pos hp (add_pos h₀ hp)))
    (sub_pos.mpr hg.2.1),?_⟩
  convert (((hw'.const_sub 1).mul_const old).add (hw'.mul_const goal)) using 1
  · rfl
  · ring

end
end MindFormal.NumericalCode
