import MindFormal.Chapters.Ch07Concepts.CoholdingRowBound
import MindFormal.Tools.A595Carried.TraceSettling

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A595Carried.CT1
noncomputable section
open Set MeasureTheory CoholdingExample ConceptPreparation CoholdingCertificate
open scoped BigOperators

variable {N : ℕ}

/-- The installed two-mode row estimate with the actual integrated
activity/presence error. This pays finite ramps and carried trace lag
without multiplying their error by the later plateau duration. -/
theorem held_row_integral_error (P : Parameters) (e : ℝ) (U a w₀ : Fin N → ℝ)
    (i : Fin N) {H b Ub X K V : ℝ} (hH : 0 ≤ H)
    (s : ℝ → CoholdingExample.State N) (ξ : ℝ → EuclideanSpace ℝ (Fin N))
    (δ : ℝ → ℝ) (hs : Continuous s) (hξ : Continuous ξ) (hδc : Continuous δ)
    (hA : 0 < ∑ j,a j^2) (hd : (1-9/10)*∑ j,a j^2+(9/10)*a i ≠ 0)
    (hX : 0 ≤ X) (hK : 0 ≤ K) (hδ : ∀ t ∈ Icc 0 H,0 ≤ δ t)
    (hU : ∀ j,|U j| ≤ Ub) (hbox : ∀ t ∈ Icc 0 H,InFormationBox X K V (s t))
    (ha : ∀ j,a j ∈ Icc 0 X)
    (hx : ∀ t ∈ Icc 0 H,∀ j,|mindActivity (s t) j-a j| ≤ δ t)
    (hr : ∀ t ∈ Icc 0 H,∀ j,|mindTrace (s t) j ()-a j| ≤ δ t)
    (hb : ∀ t ∈ Icc 0 H,‖ξ t‖ ≤ b)
    (heq : ∀ t ∈ Icc 0 H,euclideanLift (relationRow (s t) i)=
      euclideanLift (relationRow (s 0) i)+
        (∫ u in (0 : ℝ)..t,writerVector P e U (s u) i)+ξ t) :
    ‖euclideanLift (relationRow (s H) i-coholdRow P.m (9/10) (U i) (a i) a w₀ H)‖ ≤
      ‖euclideanLift (relationRow (s 0) i-w₀)‖+
        (Real.sqrt N*sourceLW N P Ub X K)*(∫ t in (0 : ℝ)..H,δ t)+3*b := by
  let z := fun t ↦ euclideanLift (relationRow (s t) i-
    coholdRow P.m (9/10) (U i) (a i) a w₀ t)
  let F := fun t ↦ heldForcing P e U a (s t) i
  let μ : ℝ → ℝ := fun _ ↦ (P.m : ℝ)*((1-9/10)*(∑ j,a j^2)+9/10*a i)
  let ν : ℝ → ℝ := fun _ ↦ (P.m : ℝ)*(9/10)*a i
  have hm : 0 ≤ (P.m : ℝ) := by exact_mod_cast P.m_pos.le
  have hz : Continuous z := euclideanLift.continuous.comp
    (((relationRow_continuous i).comp hs).sub
      (coholdRow_continuous P.m (9/10) (U i) (a i) a w₀))
  have hF : Continuous F := (heldForcing_continuous P e U a i).comp hs
  have hμ : ∀ t ∈ Icc 0 H,0 ≤ μ t := by
    intro t _
    exact mul_nonneg hm (add_nonneg (mul_nonneg (by norm_num) hA.le)
      (mul_nonneg (by norm_num) (ha i).1))
  have hν : ∀ t ∈ Icc 0 H,0 ≤ ν t := by
    intro t _
    exact mul_nonneg (mul_nonneg hm (by norm_num)) (ha i).1
  have hbound := two_mode_row_estimate (activitySpan a) hH z ξ F μ ν
    (euclideanLift (relationRow (s 0) i-w₀)) hz hξ hF continuous_const continuous_const
    hμ hν hb (held_error_equation P e U a w₀ i s ξ hs hA hd heq)
  have hcost : (∫ t in (0 : ℝ)..H,‖F t‖) ≤
      (Real.sqrt N*sourceLW N P Ub X K)*(∫ t in (0 : ℝ)..H,δ t) := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on hH (hF.norm.intervalIntegrable 0 H)
      ((continuous_const.mul hδc).intervalIntegrable 0 H)
      (fun t ht ↦ heldForcing_bound P e U a hX hK (hδ t ht) hU (hbox t ht) ha
        (hx t ht) (hr t ht) i)
  exact hbound.trans (add_le_add (add_le_add le_rfl hcost) le_rfl)

/-- A unit physical ramp and its carried D4 tail have total writer
cost at most e times the full source coefficient. It is O(m), separately
from any later probe allowance. -/
theorem held_row_ramp_error (P : Parameters) (e : ℝ) (U a w₀ : Fin N → ℝ)
    (i : Fin N) {H b Ub X K V : ℝ} (hH : 0 ≤ H)
    (s : ℝ → CoholdingExample.State N) (ξ : ℝ → EuclideanSpace ℝ (Fin N))
    (hs : Continuous s) (hξ : Continuous ξ)
    (hA : 0 < ∑ j,a j^2) (hd : (1-9/10)*∑ j,a j^2+(9/10)*a i ≠ 0)
    (hX : 0 ≤ X) (hK : 0 ≤ K) (hUb : 0 ≤ Ub)
    (hU : ∀ j,|U j| ≤ Ub) (hbox : ∀ t ∈ Icc 0 H,InFormationBox X K V (s t))
    (ha : ∀ j,a j ∈ Icc 0 X)
    (hx : ∀ t ∈ Icc 0 H,∀ j,|mindActivity (s t) j-a j| ≤ Real.exp (1-t))
    (hr : ∀ t ∈ Icc 0 H,∀ j,|mindTrace (s t) j ()-a j| ≤ Real.exp (1-t))
    (hb : ∀ t ∈ Icc 0 H,‖ξ t‖ ≤ b)
    (heq : ∀ t ∈ Icc 0 H,euclideanLift (relationRow (s t) i)=
      euclideanLift (relationRow (s 0) i)+
        (∫ u in (0 : ℝ)..t,writerVector P e U (s u) i)+ξ t) :
    ‖euclideanLift (relationRow (s H) i-coholdRow P.m (9/10) (U i) (a i) a w₀ H)‖ ≤
      ‖euclideanLift (relationRow (s 0) i-w₀)‖+
        Real.sqrt N*sourceLW N P Ub X K*Real.exp 1+3*b := by
  have hm : 0 ≤ (P.m : ℝ) := by exact_mod_cast P.m_pos.le
  have hL : 0 ≤ Real.sqrt N*sourceLW N P Ub X K := by
    unfold sourceLW
    positivity
  exact (held_row_integral_error P e U a w₀ i hH s ξ (fun t ↦ Real.exp (1-t)) hs hξ
    (by fun_prop) hA hd hX hK (fun t _ ↦ (Real.exp_pos _).le) hU hbox ha hx hr hb heq).trans
    (by gcongr; exact ramp_error_integral H)

end
end MindFormal.A595Carried.CT1
