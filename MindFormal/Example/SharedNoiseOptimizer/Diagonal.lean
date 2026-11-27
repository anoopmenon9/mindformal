import MindFormal.Example.SharedNoiseOptimizer.Construction
import MindFormal.Run.AccessibleOutcome.Reference
set_option linter.style.header false

namespace MindFormal.SharedNoiseOptimizer
noncomputable section
open Set MeasureTheory
open scoped NNReal Topology

/-- 03.19 OC18: copy activity zero, trace row zero and relation (0,0)
onto the corresponding coordinates, while preserving EACH original value.
Thus the deliberately unequal value preparation is not permuted or erased. -/
def diagonalIndex : Coord → Coord
  | .inl _ => .inl (0, 0)
  | .inr (.inl _) => .inr (.inl 0)
  | .inr (.inr (.inl iba)) => .inr (.inr (.inl iba))
  | .inr (.inr (.inr (_, l))) => .inr (.inr (.inr (0, l)))

/-- 03.19 OC18: the diagonal comparison is a bounded linear coordinate
copy, not a second stochastic run or a frozen actual learning equation. -/
def diagonal : State →L[ℝ] State :=
  ContinuousLinearMap.pi fun c ↦ ContinuousLinearMap.proj (diagonalIndex c)

/-- 03.19 OC18: copying coordinates has maximum-norm operator bound one. -/
theorem diagonal_norm (s : State) : ‖diagonal s‖ ≤ ‖s‖ := by
  exact (pi_norm_le_iff_of_nonneg (norm_nonneg s)).mpr
    (fun c ↦ norm_le_pi_norm s (diagonalIndex c))

/-- 03.19 OC18: the comparison preserves the physical activity and trace
domain, and leaves every signed value coordinate unchanged. -/
theorem diagonal_physical {s : State} (hs : PhysicalMindState s) :
    PhysicalMindState (diagonal s) :=
  ⟨fun _ ↦ hs.1 0, fun _ l ↦ hs.2 0 l⟩

/-- 03.19 OC18: the explicit zero-activity/trace and equal-relation
preparation is fixed by this projection despite its strict value gap. -/
theorem diagonal_start (P : Parameters) : diagonal (startValue P) = startValue P := by
  ext c
  rcases c with ij | (i | (iba | il)) <;> rfl

/-- 03.19 OC18: all I, both II writers and D4 agree on this diagonal
with equal constant input and empty native focus; III retains its full
residual and its original individual values. This is an algebraic invariance
of the complete primitive drift, not a permutation of unequal values. -/
theorem diagonal_drift (P : Parameters) (s : State) :
    diagonal (assembledDrift (canonicalPresenceData (mind P).drift)
      (fun _ ↦ P.input) 0 (diagonal s)) =
    assembledDrift (canonicalPresenceData (mind P).drift)
      (fun _ ↦ P.input) 0 (diagonal s) := by
  ext c
  rcases c with ij | (i | (iba | il)) <;> rfl

/-- 03.19 OC18: the shared original loading takes values in the same
coordinate diagonal, including all four relations, with zero trace noise. -/
theorem diagonal_loading (P : Parameters) {Ω : Type*} [MeasurableSpace Ω]
    (G : EquationGround Ω Coord) (t : ℝ≥0) (ω : Ω) :
    diagonal (((constantNoise P).noise G).driver.path t ω) =
      ((constantNoise P).noise G).driver.path t ω := by
  ext c
  rcases c with ij | (i | (iba | il)) <;>
    simp [diagonal, diagonalIndex, loading_formula, mindFloor, source, loading]

/-- 03.19 OC18: apply the coordinate copy to a continuous full path. -/
def diagonalPath {H : ℝ≥0} (x : C(HorizonTime H, State)) : C(HorizonTime H, State) :=
  ⟨fun t ↦ diagonal (x t), diagonal.continuous.comp x.continuous⟩

/-- 03.19 OC18: ordinary activity-floor reflection commutes with the
coordinate copy. Signed writers and values and deterministic traces are
retained; the copied activity coordinate has the same floor mask. -/
theorem diagonal_reflection {H : ℝ≥0} (x : C(HorizonTime H, State)) :
    diagonalPath (productReflection mindFloor x) =
      productReflection mindFloor (diagonalPath x) := by
  ext t c
  rcases c with ij | (i | (iba | il)) <;> rfl

/-- 03.19 OC18: bounded linear coordinate copying preserves the full
interval-integrability supplied by the physical equation. -/
theorem diagonal_integrable {H : ℝ≥0} {f : ℝ → State}
    (hf : IntervalIntegrable f volume 0 (H : ℝ)) :
    IntervalIntegrable (fun t ↦ diagonal (f t)) volume 0 (H : ℝ) :=
  intervalIntegrable_iff.mpr (diagonal.integrable_comp (intervalIntegrable_iff.mp hf))

/-- 03.19 OC18: copying a reflected integral solution gives a solution
with copied forcing and the same driver and initial information whenever
those primitive fields lie on the diagonal. This comparison is internal to
the invariant proof; no writer is removed from the actual equation. -/
theorem diagonal_equation {H : ℝ≥0} (f : ℝ → State)
    (hf : IntervalIntegrable f volume 0 (H : ℝ)) (a : State)
    (w x : C(HorizonTime H, State)) (ha : diagonal a = a)
    (hw : diagonalPath w = w)
    (hx : reflectedForcing H.coe_nonneg mindFloor f hf a w = x) :
    reflectedForcing H.coe_nonneg mindFloor (fun t ↦ diagonal (f t))
      (diagonal_integrable hf) a w = diagonalPath x := by
  have hfree : forcingInput H.coe_nonneg (fun t ↦ diagonal (f t))
      (diagonal_integrable hf) a w =
        diagonalPath (forcingInput H.coe_nonneg f hf a w) := by
    ext t c
    have ht : uIcc (0 : ℝ) (t : ℝ) ⊆ uIcc 0 (H : ℝ) := by
      rw [uIcc_of_le t.property.1, uIcc_of_le H.coe_nonneg]
      exact Icc_subset_Icc le_rfl t.property.2
    have hi := diagonal.intervalIntegral_comp_comm (hf.mono_set ht)
    have hw' := congrArg (fun z ↦ z t) hw
    change diagonal (w t) = w t at hw'
    change (a + (∫ s in (0 : ℝ)..(t : ℝ), diagonal (f s)) + w t) c =
      diagonal (a + (∫ s in (0 : ℝ)..(t : ℝ), f s) + w t) c
    rw [map_add, map_add, ha, hw', hi]
  change productReflection mindFloor _ = diagonalPath x
  rw [hfree, ← diagonal_reflection]
  exact congrArg diagonalPath hx

set_option maxHeartbeats 800000 in
-- The diagonal forcing comparison uses the complete physical state and all native data.
/-- 03.19 OC18: the empty-record physical response has equal activities,
equal traces and ALL four relations equal, with the unequal values retained.
Coordinate-copy invariance, commuting reflection and the full drift's compact
Lipschitz bound give zero Gronwall error. No solved symmetry is a premise. -/
theorem quiet_diagonal (P : Parameters) {H : ℝ≥0}
    (D : PhysicalCouplingData H 2 1 Unit Unit)
    (hd : D.data = canonicalPresenceData (mind P).drift)
    (hs : D.start.val = startValue P)
    (hu : ∀ t ∈ Icc 0 (H : ℝ),
      D.world.input (emptyHistory (Fin 2)) t = fun _ ↦ P.input)
    (hw : diagonalPath D.driver = D.driver) :
    ∀ t, diagonal (D.response (AccessibleOutcome.emptyClocks 2) t) =
      D.response (AccessibleOutcome.emptyClocks 2) t := by
  let e := AccessibleOutcome.emptyClocks 2
  let x := D.response e
  let y := diagonalPath x
  let f := AccessibleOutcome.quietForcing D x
  have hp := (physical_response_spec D e).2.1
  have hf := AccessibleOutcome.quietForcing_integrable D x hp
  have hx : reflectedForcing H.coe_nonneg mindFloor f hf D.start.val D.driver = x := by
    change reflectedForcing H.coe_nonneg mindFloor
      (fun t ↦ assembledDrift D.data (D.world.input (emptyHistory (Fin 2)) t) 0
        ((D.response e).IccExtend H.coe_nonneg t)) hf D.start.val D.driver = D.response e
    simpa only [e, AccessibleOutcome.emptyClocks, AccessibleOutcome.empty_pulse] using
      (physical_response_spec D e).2.2.choose_spec
  have ha : diagonal D.start.val = D.start.val := by rw [hs]; exact diagonal_start P
  have hy := diagonal_equation f hf D.start.val D.driver x ha hw hx
  let B := ‖x‖
  let L : ℝ := fullBoxLipschitz D.data D.regular P.input B
  have hL : 0 ≤ L := (fullBoxLipschitz D.data D.regular P.input B).coe_nonneg
  have hfg (s : HorizonTime H) :
      ‖f s - diagonal (f s)‖ ≤ (2 * L) * ‖x s - y s‖ + 0 := by
    let gy := assembledDrift D.data (fun _ ↦ P.input) 0 (y s)
    have hgy : diagonal gy = gy := by
      dsimp only [gy, y, diagonalPath, ContinuousMap.coe_mk]
      rw [hd]
      exact diagonal_drift P (x s)
    have hfy : f s = assembledDrift D.data (fun _ ↦ P.input) 0 (x s) := by
      dsimp only [f, AccessibleOutcome.quietForcing]
      rw [hu s s.property,
        show x.IccExtend H.coe_nonneg s = x s from Set.IccExtend_val H.coe_nonneg x s]
    have hub : ‖fun _ : Fin 2 ↦ P.input‖ ≤ P.input := by
      simp only [pi_norm_const, Real.norm_eq_abs, abs_of_pos P.input_pos, le_refl]
    have hb (t : HorizonTime H) : ‖y t‖ ≤ B :=
      (diagonal_norm (x t)).trans (ContinuousMap.norm_coe_le_norm x t)
    have hh := physicalDrift_box_difference D.data D.regular P.input_pos.le
      (norm_nonneg x) (fun _ ↦ P.input) 0 (fun _ ↦ P.input) 0 (x s) (y s)
      hub (by simp) (ContinuousMap.norm_coe_le_norm x s) hub (by simp) (hb s)
      (fun _ ↦ P.input_pos.le) (fun _ ↦ P.input_pos.le)
      (by intro _; simp) (by intro _; simp) (hp s).2 (diagonal_physical (hp s)).2
    have hl : ‖f s - gy‖ ≤ L * ‖x s - y s‖ := by
      simpa only [hfy, gy, sub_self, norm_zero, zero_add, add_zero, L, B] using hh
    calc
      _ = ‖(f s - gy) - diagonal (f s - gy)‖ := by rw [map_sub, hgy]; congr 1; abel
      _ ≤ ‖f s - gy‖ + ‖diagonal (f s - gy)‖ := norm_sub_le _ _
      _ ≤ (2 * L) * ‖x s - y s‖ + 0 := by linarith [diagonal_norm (f s - gy)]
  have hc := reflectedForcing_corridor_prefix H.coe_nonneg mindFloor f
    (fun t ↦ diagonal (f t)) hf (diagonal_integrable hf) D.start.val D.start.val
    D.driver D.driver x y hx hy (d0 := 0) (dw := 0) (Δ := 0)
    le_rfl le_rfl (mul_nonneg (by norm_num) hL) le_rfl (by simp)
    ⟨H, H.coe_nonneg, le_rfl⟩ (by intro _ _; simp) (fun _ ↦ 0)
    intervalIntegrable_const (by intro _; simp) (fun s _ ↦ hfg s)
  intro t
  have hz : x t = y t := sub_eq_zero.mp (norm_eq_zero.mp
    (le_antisymm (by simpa using hc t t.property.2) (norm_nonneg _)))
  exact hz.symm

end
end MindFormal.SharedNoiseOptimizer
