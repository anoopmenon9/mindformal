import MindFormal.Chapters.Ch07Concepts.CoholdingCalendarBank
import MindFormal.Chapters.Ch07Concepts.CoholdingCalendarTrace
set_option linter.style.header false

namespace MindFormal.ConceptPreparation
noncomputable section
open Set MeasureTheory
open scoped NNReal
open CoholdingExample AccessibleOutcome

variable {N : ℕ}

/-- The complete calendar reference, with all signed relations and
values. The values are the zero solution of full III, not omitted
coordinates; D4 is the single convolution through the entire calendar. -/
def calendarState (P : Parameters) (x : ℝ → Fin N → ℝ)
    (W : ℝ → RelationBank N) (t : ℝ) : CoholdingExample.State N
  | .inl ij => W t ij
  | .inr (.inl i) => x t i
  | .inr (.inr (.inl _)) => 0
  | .inr (.inr (.inr il)) => calendarTrace P x t il.1

theorem calendarState_continuous (P : Parameters) {x : ℝ → Fin N → ℝ}
    {W : ℝ → RelationBank N} (hx : Continuous x) (hW : Continuous W) :
    Continuous (calendarState P x W) := by
  apply continuous_pi
  intro c
  rcases c with ij | (i | (iba | il))
  · exact (continuous_apply ij).comp hW
  · exact (continuous_apply i).comp hx
  · exact continuous_const
  · exact (continuous_apply il.1).comp (calendarTrace_continuous P hx)

theorem calendarState_zero (P : Parameters) {x : ℝ → Fin N → ℝ}
    {W : ℝ → RelationBank N} (hx : x 0 = 0) (hW : W 0 = 0) :
    calendarState P x W 0 = 0 := by
  ext c
  rcases c with ij | (i | (iba | il)) <;>
    simp [calendarState, hx, hW, calendarTrace_zero]

theorem calendarState_physical (P : Parameters) {x : ℝ → Fin N → ℝ}
    (W : ℝ → RelationBank N) (hx : Continuous x) {H X t : ℝ}
    (hX : 0 ≤ X) (ht : t ∈ Icc 0 H)
    (hxB : ∀ s ∈ Icc 0 H, ∀ i, x s i ∈ Icc 0 X) :
    PhysicalMindState (calendarState P x W t) := by
  exact ⟨fun i ↦ (hxB t ht i).1,
    fun i _ ↦ (calendarTrace_bounds P hx hX ht hxB i).1⟩

/-- Full native coefficient identification for II, at every bank
coordinate, without a sign or off-diagonal restriction. -/
theorem calendarState_relation (P : Parameters) (e : ℝ)
    (x : ℝ → Fin N → ℝ) (W : ℝ → RelationBank N) (U : Fin N → ℝ)
    (t : ℝ) (ij : Fin N × Fin N) :
    assembledDrift (coefficients N P e) U 0 (calendarState P x W t) (.inl ij) =
      calendarRelation P x (calendarTrace P x) (fun _ ↦ U) t (W t) ij := by
  simp only [assembledDrift, Sum.elim_inl, coefficients_gain, coefficients_presence,
    coefficients_drive, coefficients_beta, Pi.zero_apply, zero_div, add_zero,
    mindTrace, mindActivity, mindRelation, calendarState, calendarRelation]
  ring

theorem calendarState_value_drift (P : Parameters) (e : ℝ)
    (x : ℝ → Fin N → ℝ) (W : ℝ → RelationBank N) (U : Fin N → ℝ)
    (t : ℝ) (i : Fin N) (b : Fin 1) (τ : Unit) :
    assembledDrift (coefficients N P e) U 0 (calendarState P x W t)
      (.inr (.inr (.inl (i, b, τ)))) = 0 := by
  change (coefficients N P e).presence _ * (coefficients N P e).η b *
    (coefficients N P e).response (assembledResidual _ _ _ τ) b = 0
  rw [coefficients_response]
  simp [assembledResidual, coefficients_reward, mindValue, calendarState]

theorem calendarState_trace_hasDerivAt (P : Parameters) (e : ℝ)
    {x : ℝ → Fin N → ℝ} (hx : Continuous x) (W : ℝ → RelationBank N)
    (U : Fin N → ℝ) (t : ℝ) (i : Fin N) (l : Unit) :
    HasDerivAt (fun t ↦ calendarState P x W t (.inr (.inr (.inr (i, l)))))
      (assembledDrift (coefficients N P e) U 0 (calendarState P x W t)
        (.inr (.inr (.inr (i, l))))) t := by
  apply (calendarTrace_hasDerivAt P hx i t).congr_deriv
  simp only [assembledDrift, Sum.elim_inr, coefficients_rate,
    mindActivity, mindTrace, calendarState]

/-- Coordinatewise finite-energy preparation regularity: the activity
calendar's declared Lipschitz constant gives AC; the constructed full bank
and the carried D4 equation provide the other coordinates. -/
theorem calendarState_ac (P : Parameters) {x : ℝ → Fin N → ℝ}
    {W : ℝ → RelationBank N} {H : ℝ} {L : ℝ≥0}
    (hx : ∀ i, LipschitzWith L (fun t ↦ x t i))
    (hW : ∀ ij, AbsolutelyContinuousOnInterval (fun t ↦ W t ij) 0 H)
    (c : CoordinateIndex (Fin N) 1 Unit Unit) :
    AbsolutelyContinuousOnInterval (fun t ↦ calendarState P x W t c) 0 H := by
  have hxc : Continuous x := continuous_pi (fun i ↦ (hx i).continuous)
  rcases c with ij | (i | (iba | il))
  · exact hW ij
  · exact (hx i).lipschitzOnWith.absolutelyContinuousOnInterval
  · exact (LipschitzWith.const (0 : ℝ)).lipschitzOnWith.absolutelyContinuousOnInterval
  · exact calendarTrace_ac P hxc H il.1

end
end MindFormal.ConceptPreparation
