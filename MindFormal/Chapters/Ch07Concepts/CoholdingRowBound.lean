import MindFormal.Chapters.Ch07Concepts.CoholdingRowError
set_option linter.style.header false

namespace MindFormal.ConceptPreparation
noncomputable section
open Set MeasureTheory
open scoped BigOperators
open CoholdingExample CoholdingCertificate

variable {N : ℕ}

/-- CT1 C3--C4 with all quantities exposed. The complete actual II row
is compared with its closed held row from a separately declared entry.
All dynamic and finite-box premises here are deterministic local-estimate
premises; they must be derived in a particular stochastic certificate. -/
theorem held_row_error_bound (P : Parameters) (e : ℝ) (U a w₀ : Fin N → ℝ)
    (i : Fin N) {H b Ub X K V δ : ℝ} (hH : 0 ≤ H)
    (s : ℝ → CoholdingExample.State N) (ξ : ℝ → EuclideanSpace ℝ (Fin N))
    (hs : Continuous s) (hξ : Continuous ξ) (hA : 0 < ∑ j, a j ^ 2)
    (hd : (1 - 9 / 10) * ∑ j, a j ^ 2 + (9 / 10) * a i ≠ 0)
    (hX : 0 ≤ X) (hK : 0 ≤ K) (hδ : 0 ≤ δ) (hU : ∀ j, |U j| ≤ Ub)
    (hbox : ∀ t ∈ Icc 0 H, InFormationBox X K V (s t))
    (ha : ∀ j, a j ∈ Icc 0 X)
    (hx : ∀ t ∈ Icc 0 H, ∀ j, |mindActivity (s t) j - a j| ≤ δ)
    (hr : ∀ t ∈ Icc 0 H, ∀ j, |mindTrace (s t) j () - a j| ≤ δ)
    (hb : ∀ t ∈ Icc 0 H, ‖ξ t‖ ≤ b)
    (heq : ∀ t ∈ Icc 0 H, euclideanLift (relationRow (s t) i) =
      euclideanLift (relationRow (s 0) i) +
        (∫ u in (0 : ℝ)..t, writerVector P e U (s u) i) + ξ t) :
    ‖euclideanLift (relationRow (s H) i -
      coholdRow P.m (9 / 10) (U i) (a i) a w₀ H)‖ ≤
      ‖euclideanLift (relationRow (s 0) i - w₀)‖ +
        H * (Real.sqrt N * sourceLW N P Ub X K * δ) + 3 * b := by
  let z := fun t ↦ euclideanLift (relationRow (s t) i -
    coholdRow P.m (9 / 10) (U i) (a i) a w₀ t)
  let F := fun t ↦ heldForcing P e U a (s t) i
  let μ : ℝ → ℝ := fun _ ↦
    (P.m : ℝ) * ((1 - 9 / 10) * (∑ j, a j ^ 2) + 9 / 10 * a i)
  let ν : ℝ → ℝ := fun _ ↦ (P.m : ℝ) * (9 / 10) * a i
  have hm : 0 ≤ (P.m : ℝ) := by exact_mod_cast P.m_pos.le
  have hz : Continuous z := euclideanLift.continuous.comp
    (((relationRow_continuous i).comp hs).sub
      (coholdRow_continuous P.m (9 / 10) (U i) (a i) a w₀))
  have hF : Continuous F := (heldForcing_continuous P e U a i).comp hs
  have hμ₀ : ∀ t ∈ Icc 0 H, 0 ≤ μ t := by
    intro t ht
    exact mul_nonneg hm (add_nonneg
      (mul_nonneg (by norm_num) hA.le) (mul_nonneg (by norm_num) (ha i).1))
  have hν₀ : ∀ t ∈ Icc 0 H, 0 ≤ ν t := by
    intro t ht
    exact mul_nonneg (mul_nonneg hm (by norm_num)) (ha i).1
  have herror := held_error_equation P e U a w₀ i s ξ hs hA hd heq
  have hbound := two_mode_row_estimate (activitySpan a) hH z ξ F μ ν
    (euclideanLift (relationRow (s 0) i - w₀)) hz hξ hF continuous_const continuous_const
    hμ₀ hν₀ hb herror
  have hcost : (∫ t in (0 : ℝ)..H, ‖F t‖) ≤
      H * (Real.sqrt N * sourceLW N P Ub X K * δ) := by
    calc
      _ ≤ ∫ _ in (0 : ℝ)..H, Real.sqrt N * sourceLW N P Ub X K * δ := by
        apply intervalIntegral.integral_mono_on hH (hF.norm.intervalIntegrable 0 H)
          intervalIntegrable_const
        intro t ht
        exact heldForcing_bound P e U a hX hK hδ hU (hbox t ht) ha (hx t ht) (hr t ht) i
      _ = _ := by simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  exact hbound.trans (add_le_add (add_le_add le_rfl hcost) le_rfl)

end
end MindFormal.ConceptPreparation
