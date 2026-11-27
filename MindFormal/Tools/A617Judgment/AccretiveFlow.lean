import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.ODE.Gronwall
set_option linter.style.header false

/-! Euclidean contraction of the actual operator exponential follows
from its quadratic energy inequality, including nonsymmetric operators. -/
namespace MindFormal.A617Judgment
noncomputable section
open Set Filter NormedSpace
open scoped Topology RealInnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

def decay (A : E →L[ℝ] E) (t : ℝ) (v : E) : E := NormedSpace.exp (t • (-A)) v

omit [CompleteSpace E] in
@[simp] theorem decay_zero (A : E →L[ℝ] E) (v : E) : decay A 0 v = v := by
  simp [decay]

theorem decay_hasDerivAt (A : E →L[ℝ] E) (v : E) (t : ℝ) :
    HasDerivAt (fun s ↦ decay A s v) (-A (decay A t v)) t := by
  simpa only [decay,mul_apply_eq_comp,neg_apply,
    map_zero,add_zero] using
    (hasDerivAt_exp_smul_const' (-A) t).clm_apply (hasDerivAt_const t v)

omit [CompleteSpace E] in
theorem decay_commute (A : E →L[ℝ] E) (t : ℝ) (v : E) :
    decay A t (A v) = A (decay A t v) := by
  have hc : Commute A (t • (-A)) := (Commute.refl A).neg_right.smul_right t
  have he := congrArg (fun B : E →L[ℝ] E ↦ B v) hc.exp_right.eq
  simpa only [decay,mul_apply_eq_comp] using he.symm

theorem decay_continuous (A : E →L[ℝ] E) (v : E) : Continuous (fun t ↦ decay A t v) :=
  continuous_iff_continuousAt.mpr fun t ↦ (decay_hasDerivAt A v t).continuousAt

theorem decay_contract (A : E →L[ℝ] E) (c : ℝ)
    (hA : ∀ v : E, c*‖v‖^2 ≤ ⟪v,A v⟫) (v : E) {t : ℝ} (ht : 0 ≤ t) :
    ‖decay A t v‖ ≤ Real.exp (-c*t)*‖v‖ := by
  let f : ℝ → ℝ := fun s ↦ ‖decay A s v‖^2
  let f' : ℝ → ℝ := fun s ↦ -2*⟪decay A s v,A (decay A s v)⟫
  have hd (s : ℝ) : HasDerivAt f (f' s) s := by
    simpa [f,f',inner_neg_right] using (decay_hasDerivAt A v s).norm_sq
  have hh := le_gronwallBound_of_liminf_deriv_right_le
    ((decay_continuous A v).norm.pow 2).continuousOn
    (fun s _ _ hr ↦ (hd s).hasDerivWithinAt.liminf_right_slope_le hr)
    (δ := ‖v‖^2) (K := -2*c) (ε := 0)
    (by simp) (fun s _ ↦ by
      dsimp [f,f']
      nlinarith [hA (decay A s v)]) t ⟨ht,le_rfl⟩
  simp only [gronwallBound_ε0,sub_zero] at hh
  have he : Real.exp ((-2*c)*t) = (Real.exp (-c*t))^2 := by
    rw [pow_two,← Real.exp_add]
    congr 1
    ring
  rw [he] at hh
  change ‖decay A t v‖^2 ≤ _ at hh
  have hs : ‖decay A t v‖^2 ≤ (Real.exp (-c*t)*‖v‖)^2 := by
    nlinarith only [hh]
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.exp_pos _).le (norm_nonneg _))).mp hs

end
end MindFormal.A617Judgment
