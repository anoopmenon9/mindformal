import MindFormal.Tools.StationaryWriterRows.Linear
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.StationaryWriterRows
noncomputable section
open ContinuousLinearMap
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

/-- Differentiation of the actual inverse-solution curve. Only invertibility
at the point is assumed: openness of units and differentiability of inverse
are supplied by normed-algebra calculus, not an assumed derivative of w. -/
theorem inverse_solution_derivative (A : ℝ → V →L[ℝ] V) (rhs : ℝ → V)
    (b : ℝ) (A' : V →L[ℝ] V) (rhs' : V)
    (u : (V →L[ℝ] V)ˣ) (hu : A b = u)
    (hA : HasDerivAt A A' b) (hR : HasDerivAt rhs rhs' b) :
    HasDerivAt (fun t ↦ Ring.inverse (A t) (rhs t))
      ((↑(u⁻¹) : V →L[ℝ] V) (rhs' - A' ((↑(u⁻¹) : V →L[ℝ] V) (rhs b)))) b := by
  have hi : HasDerivAt (fun t ↦ Ring.inverse (A t))
      (-((↑(u⁻¹) : V →L[ℝ] V) : V →L[ℝ] V) * A' *
        ((↑(u⁻¹) : V →L[ℝ] V) : V →L[ℝ] V)) b := by
    have hh := (hasFDerivAt_ringInverse (𝕜 := ℝ) u).comp_hasDerivAt_of_eq b hA hu.symm
    simpa [Function.comp_def, ContinuousLinearMap.mulLeftRight_apply,
      neg_mul] using hh
  convert hi.clm_apply hR using 1
  rw [hu, Ring.inverse_unit]
  simp only [mul_apply_eq_comp, neg_apply, map_sub]
  abel

def continuousRowMap (G : V →L[ℝ] V) (d β : ℝ) : V →L[ℝ] V :=
  (1 - β) • G + (β * d) • ContinuousLinearMap.id ℝ V

theorem fixed_statistics_derivative (G : V →L[ℝ] V) (d : ℝ) (F H : V)
    (β : ℝ) (u : (V →L[ℝ] V)ˣ) (hu : continuousRowMap G d β = u) :
    HasDerivAt (fun b ↦ Ring.inverse (continuousRowMap G d b) (rowRHS F H b))
      ((↑(u⁻¹) : V →L[ℝ] V) (H - F -
        (d • ContinuousLinearMap.id ℝ V - G)
          ((↑(u⁻¹) : V →L[ℝ] V) (rowRHS F H β)))) β := by
  have hA : HasDerivAt (continuousRowMap G d)
      (d • ContinuousLinearMap.id ℝ V - G) β := by
    convert (((hasDerivAt_const β (1 : ℝ)).sub (hasDerivAt_id β)).smul_const G).add
      (((hasDerivAt_id β).mul_const d).smul_const (ContinuousLinearMap.id ℝ V)) using 1
    · rfl
    · simp; module
  have hR : HasDerivAt (rowRHS F H) (H - F) β := by
    convert (((hasDerivAt_const β (1 : ℝ)).sub (hasDerivAt_id β)).smul_const F).add
      ((hasDerivAt_id β).smul_const H) using 1
    · rfl
    · simp; module
  exact inverse_solution_derivative _ _ β _ _ u hu hA hR

omit [CompleteSpace V] in
/-- Along a differentiable family, A' and rhs' include every moving moment.
The differentiated balance is derived by the product rule. -/
theorem total_balance_differential (A : ℝ → V →L[ℝ] V) (rhs w : ℝ → V)
    (b : ℝ) (A' : V →L[ℝ] V) (rhs' w' : V)
    (hA : HasDerivAt A A' b) (hR : HasDerivAt rhs rhs' b)
    (hw : HasDerivAt w w' b) (hbal : ∀ᶠ t in nhds b, A t (w t) = rhs t)
    (u : (V →L[ℝ] V)ˣ) (hu : A b = u) :
    w' = (↑(u⁻¹) : V →L[ℝ] V) (rhs' - A' (w b)) := by
  have hh : A' (w b) + A b w' = rhs' :=
    (hA.clm_apply hw).unique (hR.congr_of_eventuallyEq hbal)
  have he : A b w' = rhs' - A' (w b) := by rw [← hh]; abel
  have hi := congrArg (fun z ↦ (↑(u⁻¹) : V →L[ℝ] V) z) he
  rw [hu] at hi
  simpa only [← mul_apply_eq_comp, Units.inv_mul, one_apply_eq_self] using hi

omit [CompleteSpace V] in
/-- Expanding the total differential retains derivatives of all supplied
statistics. F=f-Kcor and H=h-Kbind carry both moving correlations. -/
theorem moving_statistics_derivatives
    (β d : ℝ → ℝ) (G : ℝ → V →L[ℝ] V) (F H : ℝ → V)
    (b β' d' : ℝ) (G' : V →L[ℝ] V) (F' H' : V)
    (hβ : HasDerivAt β β' b) (hd : HasDerivAt d d' b)
    (hG : HasDerivAt G G' b) (hF : HasDerivAt F F' b) (hH : HasDerivAt H H' b) :
    HasDerivAt (fun t ↦ continuousRowMap (G t) (d t) (β t))
      ((1 - β b) • G' - β' • G b +
        (β' * d b + β b * d') • ContinuousLinearMap.id ℝ V) b ∧
    HasDerivAt (fun t ↦ rowRHS (F t) (H t) (β t))
      ((1 - β b) • F' + β b • H' + β' • (H b - F b)) b := by
  constructor
  · convert (((hasDerivAt_const b (1 : ℝ)).sub hβ).smul hG).add
      ((hβ.mul hd).smul_const (ContinuousLinearMap.id ℝ V)) using 1
    · rfl
    · simp; module
  · convert (((hasDerivAt_const b (1 : ℝ)).sub hβ).smul hF).add (hβ.smul hH) using 1
    · rfl
    · simp; module

/-- Exact signed local directions at a fixed instantaneous state. -/
theorem instantaneous_derivatives (M β C e xi prediction wij : ℝ) :
    HasDerivAt (fun m ↦ m * ((1 - β) * C * (e - prediction) + β * xi * (C - wij)))
      ((1 - β) * C * (e - prediction) + β * xi * (C - wij)) M ∧
    HasDerivAt (fun b ↦ M * ((1 - b) * C * (e - prediction) + b * xi * (C - wij)))
      (M * (xi * (C - wij) - C * (e - prediction))) β := by
  constructor
  · simpa using (hasDerivAt_id M).mul_const
      ((1 - β) * C * (e - prediction) + β * xi * (C - wij))
  · convert (((((hasDerivAt_const β (1 : ℝ)).sub (hasDerivAt_id β)).mul_const C).mul_const
      (e - prediction)).add
      (((hasDerivAt_id β).mul_const xi).mul_const (C - wij))).const_mul M using 1
    all_goals first
      | (ext b <;> simp only [Pi.add_apply, Pi.sub_apply, id_eq])
      | ring

end
end MindFormal.StationaryWriterRows
