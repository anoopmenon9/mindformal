import MindFormal.Example.SharedNoiseOptimizer.Diagonal
import MindFormal.Example.SharedNoiseOptimizer.NativeGuards
set_option linter.style.header false

namespace MindFormal.SharedNoiseOptimizer
noncomputable section
open Set MeasureTheory
open scoped NNReal Topology

/-- 03.19 OC18: the full empty-record physical response satisfies its
constructed reflected equation; the empty pulse is proved to be zero. -/
theorem quiet_equation {H : ℝ≥0} (D : PhysicalCouplingData H 2 1 Unit Unit) :
    reflectedForcing H.coe_nonneg mindFloor
      (AccessibleOutcome.quietForcing D (D.response (AccessibleOutcome.emptyClocks 2)))
      (AccessibleOutcome.quietForcing_integrable D _
        (physical_response_spec D (AccessibleOutcome.emptyClocks 2)).2.1)
      D.start.val D.driver = D.response (AccessibleOutcome.emptyClocks 2) := by
  change reflectedForcing H.coe_nonneg mindFloor
    (fun t ↦ assembledDrift D.data (D.world.input (emptyHistory (Fin 2)) t) 0
      ((D.response (AccessibleOutcome.emptyClocks 2)).IccExtend H.coe_nonneg t)) _
      D.start.val D.driver = D.response (AccessibleOutcome.emptyClocks 2)
  simpa only [AccessibleOutcome.emptyClocks, AccessibleOutcome.empty_pulse] using
    (physical_response_spec D (AccessibleOutcome.emptyClocks 2)).2.2.choose_spec

/-- 03.19 OC18: every non-activity coordinate of that same response has
its full ordinary integral equation, with the original driver and no floor. -/
theorem quiet_coordinate {H : ℝ≥0} (D : PhysicalCouplingData H 2 1 Unit Unit)
    (c : Coord) (hc : mindFloor c = false) (t : HorizonTime H) :
    D.response (AccessibleOutcome.emptyClocks 2) t c = D.start.val c +
      (∫ s in (0 : ℝ)..(t : ℝ), AccessibleOutcome.quietForcing D
        (D.response (AccessibleOutcome.emptyClocks 2)) s c) + D.driver t c := by
  simpa only [AccessibleOutcome.quietForcing, AccessibleOutcome.emptyClocks,
    AccessibleOutcome.empty_pulse, hc, Bool.false_eq_true, ↓reduceIte, add_zero] using
    physical_response_coordinate D (AccessibleOutcome.emptyClocks 2) t c

/-- 03.19 OC18: equal D4 traces make the two COMPLETE III drifts equal.
The complete residual includes both unequal values and the averaged delivery;
only its common multiplicative trace factor is equated. -/
theorem quiet_value_drift (P : Parameters) {H : ℝ≥0}
    (D : PhysicalCouplingData H 2 1 Unit Unit)
    (hd : D.data = canonicalPresenceData (mind P).drift)
    (hdiag : ∀ t, diagonal (D.response (AccessibleOutcome.emptyClocks 2) t) =
      D.response (AccessibleOutcome.emptyClocks 2) t)
    (s : ℝ) (hs : s ∈ Icc 0 (H : ℝ)) :
    AccessibleOutcome.quietForcing D (D.response (AccessibleOutcome.emptyClocks 2)) s
        (.inr (.inr (.inl (0, 0, ())))) =
      AccessibleOutcome.quietForcing D (D.response (AccessibleOutcome.emptyClocks 2)) s
        (.inr (.inr (.inl (1, 0, ())))) := by
  let x := D.response (AccessibleOutcome.emptyClocks 2)
  have htr : mindTrace (x ⟨s, hs⟩) 0 = mindTrace (x ⟨s, hs⟩) 1 := by
    funext l
    exact congrFun (hdiag ⟨s, hs⟩) (.inr (.inr (.inr (1, l))))
  dsimp only [AccessibleOutcome.quietForcing]
  rw [show x.IccExtend H.coe_nonneg s = x ⟨s, hs⟩ from
    Set.IccExtend_val H.coe_nonneg x ⟨s, hs⟩, hd]
  change (mind P).presence (mindTrace (x ⟨s, hs⟩) 0) * P.learning * _ =
    (mind P).presence (mindTrace (x ⟨s, hs⟩) 1) * P.learning * _
  rw [htr]

/-- 03.19 OC18: the strict preparation gap is preserved along the full
empty-record response by equal full III drifts and its shared original value
noise. It is not assumed as a solved path or source-family certificate. -/
theorem quiet_value_gap (P : Parameters) {H : ℝ≥0}
    (D : PhysicalCouplingData H 2 1 Unit Unit)
    (hd : D.data = canonicalPresenceData (mind P).drift)
    (hs : D.start.val = startValue P)
    (hu : ∀ t ∈ Icc 0 (H : ℝ),
      D.world.input (emptyHistory (Fin 2)) t = fun _ ↦ P.input)
    (hw : diagonalPath D.driver = D.driver)
    (hv : ∀ t, D.driver t (.inr (.inr (.inl (0, 0, ())))) =
      D.driver t (.inr (.inr (.inl (1, 0, ()))))) (t : HorizonTime H) :
    mindValue (D.response (AccessibleOutcome.emptyClocks 2) t) 0 0 () -
      mindValue (D.response (AccessibleOutcome.emptyClocks 2) t) 1 0 () = P.Δ := by
  have heq : (∫ s in (0 : ℝ)..(t : ℝ), AccessibleOutcome.quietForcing D
      (D.response (AccessibleOutcome.emptyClocks 2)) s (.inr (.inr (.inl (0, 0, ()))))) =
    ∫ s in (0 : ℝ)..(t : ℝ), AccessibleOutcome.quietForcing D
      (D.response (AccessibleOutcome.emptyClocks 2)) s (.inr (.inr (.inl (1, 0, ())))) := by
    apply intervalIntegral.integral_congr
    intro s hst
    rw [uIcc_of_le t.property.1] at hst
    exact quiet_value_drift P D hd (quiet_diagonal P D hd hs hu hw) s
      ⟨hst.1, hst.2.trans t.property.2⟩
  dsimp only [mindValue]
  rw [quiet_coordinate D _ rfl t, quiet_coordinate D _ rfl t, heq, hv t, hs]
  have hstart := start_gap P
  linarith

end
end MindFormal.SharedNoiseOptimizer
