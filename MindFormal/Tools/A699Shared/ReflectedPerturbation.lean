import MindFormal.Tools.A699Shared.FloorDistance
import MindFormal.Tools.GroupsWorld.TimeVariation
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A699Shared
noncomputable section
open Set MeasureTheory ItoFiltration
open scoped NNReal ENNReal
open MathFin.ItoIntegralL2 (timeMeasure)

theorem time_integral_abs_bound (H : ℝ≥0) (d : ℝ≥0 → ℝ) {D : ℝ}
    (hd : ∀ t ≤ H, |d t| ≤ D) :
    |∫ t in Ioc 0 H, d t ∂timeMeasure| ≤ D * H := by
  let : IsFiniteMeasure (timeMeasure.restrict (Ioc 0 H)) := ⟨by
    rw [Measure.restrict_apply_univ, timeMeasure_Ioc_zero]
    exact ENNReal.coe_lt_top⟩
  have hb := norm_integral_le_of_norm_le_const
    (show ∀ᵐ t ∂timeMeasure.restrict (Ioc 0 H), ‖d t‖ ≤ D from by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      exact (Real.norm_eq_abs _).trans_le (hd t ht.2))
  simpa only [Real.norm_eq_abs, Measure.real, Measure.restrict_apply_univ,
    timeMeasure_Ioc_zero, ENNReal.coe_toReal] using hb

/-- The factor-two reflected perturbation estimate with its explicit
initial, drift and martingale excursion charges. The primitive equation
is the output of Itô; the bound is proved using the physical minimal floor.
Only the prefix S is compared, so no transformed continuation past awareness
is required. Integrability is not substituted for a pathwise drift bound. -/
theorem reflected_perturbation_distance (H S : ℝ≥0) (hSH : S ≤ H)
    (Y K W E d : ℝ≥0 → ℝ)
    (hYc : Continuous Y) (hKc : Continuous K) (hWc : Continuous W)
    (hYp : ∀ t ≤ S, 0 ≤ Y t) (hKm : MonotoneOn K (Icc 0 S))
    (hKf : ∀ a b, a ≤ b → b ≤ S → (∀ t ∈ Icc a b, 0 < Y t) → K a = K b)
    (he : ∀ t ≤ S, Y t - Y 0 =
      (∫ s in Ioc 0 t, d s ∂timeMeasure) + (K t - K 0) + (W t - W 0) + E t)
    {a D b : ℝ} (ha : 0 ≤ a) (hD : 0 ≤ D) (hb : 0 ≤ b)
    (hinit : |Y 0| ≤ a) (hdrift : ∀ t ≤ S, |d t| ≤ D)
    (herror : ∀ t ≤ S, |E t| ≤ b) (t : ℝ≥0) (ht : t ≤ S) :
    |Y t - reflectedBrownianPath 0 W hWc t| ≤ 2 * (a + D * H + b) := by
  let Z := fun s ↦ Y s - K s
  have hZc : Continuous Z := hYc.sub hKc
  apply floor_distance_bound S Y K Z W hYc hKc hZc hWc
    (fun _ _ ↦ by dsimp only [Z]; ring) hYp hKm hKf
    (show 0 ≤ a + D * H + b by positivity)
    (hinit.trans (by nlinarith [mul_nonneg hD H.coe_nonneg])) _ t ht
  intro s hs
  have hi := time_integral_abs_bound s d (fun u hu ↦ hdrift u (hu.trans hs))
  have heq : (Z s - Z 0) - (W s - W 0) =
      (∫ u in Ioc 0 s, d u ∂timeMeasure) + E s := by
    have hh := he s hs
    dsimp only [Z]
    linarith
  rw [heq]
  have hbnd := (abs_add_le _ _).trans (add_le_add hi (herror s hs))
  have hsH : (s : ℝ) ≤ H := hs.trans hSH
  exact hbnd.trans (by nlinarith [mul_le_mul_of_nonneg_left hsH hD])


/-- RC8 allows a nonzero nominal entering activity and hence a nonzero Brownian start. -/
theorem reflected_perturbation_distance_from (H S : ℝ≥0) (hSH : S ≤ H)
    (Y K W E d : ℝ≥0 → ℝ)
    (hYc : Continuous Y) (hKc : Continuous K) (hWc : Continuous W)
    (hYp : ∀ t ≤ S, 0 ≤ Y t) (hKm : MonotoneOn K (Icc 0 S))
    (hKf : ∀ a b, a ≤ b → b ≤ S → (∀ t ∈ Icc a b, 0 < Y t) → K a = K b)
    (he : ∀ t ≤ S, Y t - Y 0 =
      (∫ s in Ioc 0 t, d s ∂timeMeasure) + (K t - K 0) + (W t - W 0) + E t)
    {z₀ a D b : ℝ} (hz₀ : 0 ≤ z₀) (ha : 0 ≤ a) (hD : 0 ≤ D) (hb : 0 ≤ b)
    (hinit : |Y 0 - z₀| ≤ a) (hdrift : ∀ t ≤ S, |d t| ≤ D)
    (herror : ∀ t ≤ S, |E t| ≤ b) (t : ℝ≥0) (ht : t ≤ S) :
    |Y t - reflectedBrownianPath z₀ W hWc t| ≤ 2 * (a + D * H + b) := by
  let Z := fun s ↦ Y s - K s
  have hZc : Continuous Z := hYc.sub hKc
  apply floor_distance_bound_from S Y K Z W hYc hKc hZc hWc
    (fun _ _ ↦ by dsimp only [Z]; ring) hYp hKm hKf hz₀
    (show 0 ≤ a + D * H + b by positivity)
    (hinit.trans (by nlinarith [mul_nonneg hD H.coe_nonneg])) _ t ht
  intro s hs
  have hi := time_integral_abs_bound s d (fun u hu ↦ hdrift u (hu.trans hs))
  have heq : (Z s - Z 0) - (W s - W 0) =
      (∫ u in Ioc 0 s, d u ∂timeMeasure) + E s := by
    have hh := he s hs
    dsimp only [Z]
    linarith
  rw [heq]
  have hbnd := (abs_add_le _ _).trans (add_le_add hi (herror s hs))
  have hsH : (s : ℝ) ≤ H := hs.trans hSH
  exact hbnd.trans (by nlinarith [mul_le_mul_of_nonneg_left hsH hD])

end
end MindFormal.A699Shared
