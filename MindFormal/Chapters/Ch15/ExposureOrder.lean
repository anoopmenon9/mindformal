import MindFormal.Chapters.Ch15.HeldExposure
set_option linter.style.header false

namespace MindFormal.Transactions
noncomputable section
open Set MeasureTheory
open scoped BigOperators
variable {N : ℕ}

/-- The source's full-pattern rank-one projector, as an ordinary linear map. -/
def patternProjection (F : Fin N → ℝ) : Module.End ℝ (Fin N → ℝ) where
  toFun v := fun i ↦ F i / (∑ j, F j ^ 2) * ∑ j, F j * v j
  map_add' v w := by
    funext i
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c v := by
    funext i
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    have he : (∑ j, F j * (c * v j)) = c * ∑ j, F j * v j := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [he]
    ring

theorem held_map_projection (F v : Fin N → ℝ) (eta tau K t : ℝ) :
    heldValueMap F eta tau K t v =
      v - (1 - Real.exp (-(eta * (∑ j, F j ^ 2) / tau) * t)) • patternProjection F v +
        (fun i ↦ F i / (∑ j, F j ^ 2) * tau * K *
          (1 - Real.exp (-(eta * (∑ j, F j ^ 2) / tau) * t))) := by
  funext i
  simp only [heldValueMap, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
    smul_eq_mul, patternProjection, LinearMap.coe_mk, AddHom.coe_mk]
  ring

/-- TX3.4 including the affine translations from deliveries, proved by map algebra. -/
theorem ordered_affine_maps (P1 P2 : Module.End ℝ (Fin N → ℝ))
    (chi1 chi2 : ℝ) (j1 j2 v : Fin N → ℝ) :
    ((v - chi1 • P1 v + j1) - chi2 • P2 (v - chi1 • P1 v + j1) + j2) -
      ((v - chi2 • P2 v + j2) - chi1 • P1 (v - chi2 • P2 v + j2) + j1) =
      (chi1 * chi2) • (P2 (P1 v) - P1 (P2 v)) +
        ((j1 - chi2 • P2 j1) + j2 - (j2 - chi1 • P1 j2) - j1) := by
  simp only [map_add, map_sub, map_smul]
  module

/-- TX3.4's unrewarded exposure commutator for the actual held III maps. -/
theorem held_exposure_order (F1 F2 v : Fin N → ℝ) (eta tau h1 h2 : ℝ) :
    heldValueMap F2 eta tau 0 h2 (heldValueMap F1 eta tau 0 h1 v) -
      heldValueMap F1 eta tau 0 h1 (heldValueMap F2 eta tau 0 h2 v) =
      ((1 - Real.exp (-(eta * (∑ j, F1 j ^ 2) / tau) * h1)) *
        (1 - Real.exp (-(eta * (∑ j, F2 j ^ 2) / tau) * h2))) •
          (patternProjection F2 (patternProjection F1 v) -
            patternProjection F1 (patternProjection F2 v)) := by
  simp_rw [held_map_projection]
  simp only [mul_zero, zero_mul,
    show (fun _ : Fin N ↦ (0 : ℝ)) = (0 : Fin N → ℝ) from rfl, add_zero]
  simpa only [map_zero, smul_zero, zero_add, sub_zero, add_zero] using
    ordered_affine_maps (patternProjection F1) (patternProjection F2)
      (1 - Real.exp (-(eta * (∑ j, F1 j ^ 2) / tau) * h1))
      (1 - Real.exp (-(eta * (∑ j, F2 j ^ 2) / tau) * h2)) 0 0 v

/-- The proof's noncommuting directions, with an arbitrary nonzero admitted scale.
Using (c,0),(c,c) gives the same projectors as the normalized directions. -/
theorem two_pattern_commutator {c : ℝ} (hc : c ≠ 0) :
    let F1 : Fin 2 → ℝ := ![c,0]
    let F2 : Fin 2 → ℝ := ![c,c]
    patternProjection F2 (patternProjection F1 ![1,0]) -
      patternProjection F1 (patternProjection F2 ![1,0]) = ![0,1/2] := by
  dsimp only
  funext i
  fin_cases i <;> simp [patternProjection, Fin.sum_univ_two]
  all_goals field_simp
  all_goals ring

end
end MindFormal.Transactions
