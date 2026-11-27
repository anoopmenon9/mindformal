import MindFormal.Example.A617Judgment.EpisodeBlankQueryFrozen
import MindFormal.Example.PageReductions.ScalarConvolution

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.A695LogicPaper.ShortQuery
noncomputable section
open Set MeasureTheory A617Judgment.Episodes A617Judgment.EpisodeFamily
open PageReductions.Query
variable {N : ℕ}

theorem field_continuous {σ M : ℝ} (hσ : 0 < σ) (hM : 0 ≤ M)
    (g : ℝ) (G : Fin N → Fin N → ℝ) (e : Fin N)
    (hrow : ∀ i,∑ j,|G i j| ≤ M) : Continuous (field σ g G e) := by
  have hL : 0 ≤ rate N σ M := by unfold rate; positivity
  have hh : LipschitzWith ⟨rate N σ M,hL⟩ (field σ g G e) :=
    LipschitzWith.of_dist_le_mul fun x y ↦ by
      change ‖field σ g G e x-field σ g G e y‖ ≤ rate N σ M*‖x-y‖
      exact field_lipschitz hσ hM g G e hrow x y
  exact hh.continuous

theorem first_continuous (ν a : ℝ) (e : Fin N) : Continuous (firstQuery ν a e) := by
  apply continuous_pi
  intro i
  by_cases hi : i=e <;> simp only [firstQuery,hi,ite_true,ite_false]
  · unfold firstTail
    fun_prop
  · fun_prop

theorem cutoff_field (σ g : ℝ) (hg : 0 ≤ g)
    (G : Fin N → Fin N → ℝ) (e : Fin N) (x : Fin N → ℝ) (i : Fin N) :
    |field σ g G e x i-field σ 0 G e x i| ≤ g := by
  have hh := abs_max_sub_max_le_abs
    (raw σ G e x i/pool σ (raw σ G e x)-g)
    (raw σ G e x i/pool σ (raw σ G e x)) 0
  simpa only [field,normalizedTarget,sub_zero,sub_sub_cancel_left,
    abs_neg,abs_of_nonneg hg] using hh

/-- The positive threshold is chosen after the short finite deadlines.
This estimates its effect, instead of silently using a zero-threshold mind. -/
theorem second_cutoff_error {ν σ g M t : ℝ}
    (hν : 0 < ν) (hσ : 0 < σ) (hg : 0 ≤ g) (hM : 0 ≤ M) (ht : 0 ≤ t)
    (G : Fin N → Fin N → ℝ) (e : Fin N)
    (hrow : ∀ i,∑ j,|G i j| ≤ M) (i : Fin N) :
    |secondQuery ν σ g G e t i-secondQuery ν σ 0 G e t i| ≤
      (1+rate N σ M)*g := by
  let L := rate N σ M
  have hL : 0 ≤ L := by dsimp [L,rate]; positivity
  have hfg : Continuous (fun s ↦ field σ g G e (firstQuery ν (1/2-g) e s) i) :=
    (continuous_apply i).comp ((field_continuous hσ hM g G e hrow).comp
      (first_continuous ν (1/2-g) e))
  have hf0 : Continuous (fun s ↦ field σ 0 G e (firstQuery ν (1/2-0) e s) i) :=
    (continuous_apply i).comp ((field_continuous hσ hM 0 G e hrow).comp
      (first_continuous ν (1/2-0) e))
  apply PageReductions.convolution_uniform_le hν ht (mul_nonneg (by positivity) hg)
    (hfg.intervalIntegrable _ _) (hf0.intervalIntegrable _ _)
  filter_upwards [] with s hs
  have hx : ‖firstQuery ν (1/2-g) e s-firstQuery ν (1/2-0) e s‖ ≤ g := by
    apply (pi_norm_le_iff_of_nonneg hg).mpr
    intro j
    by_cases hj : j=e
    · simp only [Pi.sub_apply,firstQuery,hj,ite_true,Real.norm_eq_abs]
      rw [show (1/2-g)*firstTail ν s-(1/2-0)*firstTail ν s=
        -g*firstTail ν s by ring,abs_mul,abs_neg,abs_of_nonneg hg,
        abs_of_nonneg (firstTail_nonneg hν.le hs.1)]
      exact mul_le_of_le_one_right hg (firstTail_le_one ν s)
    · simpa [firstQuery,hj] using hg
  have hl := (norm_le_pi_norm
    (field σ 0 G e (firstQuery ν (1/2-g) e s)-
      field σ 0 G e (firstQuery ν (1/2-0) e s)) i).trans
    ((field_lipschitz hσ hM 0 G e hrow _ _).trans
      (mul_le_mul_of_nonneg_left hx hL))
  have hc := cutoff_field σ g hg G e (firstQuery ν (1/2-g) e s) i
  have hh := abs_sub_le (field σ g G e (firstQuery ν (1/2-g) e s) i)
    (field σ 0 G e (firstQuery ν (1/2-g) e s) i)
    (field σ 0 G e (firstQuery ν (1/2-0) e s) i)
  simp only [Real.norm_eq_abs,Pi.sub_apply] at hl
  linarith

end
end MindFormal.A695LogicPaper.ShortQuery
