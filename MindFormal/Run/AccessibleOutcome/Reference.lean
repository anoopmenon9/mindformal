import MindFormal.Run.AccessibleOutcome.FirstEvent
import MindFormal.Run.LearningCorridor
set_option linter.style.header false

namespace MindFormal.AccessibleOutcome
noncomputable section
open Set MeasureTheory
open scoped NNReal Topology

variable {H : ℝ≥0} {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]

/-- 02.20 RP17: the complete drift along the proposed path, before either
native clock records an event. The prescribed empty action record retains
the original world's arbitrary response to every later action. -/
def quietForcing (D : PhysicalCouplingData H N n T Λ)
    (y : C(HorizonTime H, MindState (Fin N) n T Λ)) (s : ℝ) :=
  assembledDrift D.data (D.world.input (emptyHistory (Fin N)) s) 0
    (y.IccExtend H.coe_nonneg s)

/-- 02.20 RP17: physical primitive regularity and the world's fixed-history
bound prove integrability of every writer along any continuous physical
proposed path. No reference equation or drift-integrability premise is needed. -/
theorem quietForcing_integrable (D : PhysicalCouplingData H N n T Λ)
    (y : C(HorizonTime H, MindState (Fin N) n T Λ))
    (hy : ∀ t, PhysicalMindState (y t)) :
    IntervalIntegrable (quietForcing D y) volume 0 (H : ℝ) := by
  let u := D.world.input (emptyHistory (Fin N))
  obtain ⟨U, hU, hb⟩ := D.world.bounded _ (emptyHistory_valid _)
  have hu : Measurable u := D.world.measurable _ (emptyHistory_valid _)
  have hub : ∀ t ∈ Icc 0 (H : ℝ), ‖u t‖ ≤ U := by
    intro t ht
    simpa only [u, PhysicalWorld.input, max_eq_left ht.1] using hb t ht
  have hun : ∀ t ∈ Icc 0 (H : ℝ), 0 ≤ u t := by
    intro t ht
    simpa only [u, PhysicalWorld.input, max_eq_left ht.1] using
      D.world.nonnegative _ (emptyHistory_valid _) t ht
  let b := fun t s ↦ assembledDrift (extendMindData D.data) (u t) 0 s
  have hi := localDrift_integrable H.coe_nonneg
    (assembledDrift_localDriftOn (extendMindData D.data)
      (extendMindData_regular D.data D.regular) hU u (fun _ ↦ 0) hu measurable_const
      hub (by intro _ _; simp)) y
  apply hi.congr
  intro t ht
  rw [uIoc_of_le H.coe_nonneg] at ht
  have ht' : t ∈ Icc 0 (H : ℝ) := ⟨ht.1.le, ht.2⟩
  change assembledDrift (extendMindData D.data) (u t) 0
    (y.IccExtend H.coe_nonneg t) = quietForcing D y t
  exact extendMindData_drift_eq D.data (u t) 0 (y.IccExtend H.coe_nonneg t)
    (hun t ht') (by intro _; simp) (by
      rw [show y.IccExtend H.coe_nonneg t = y ⟨t, ht'⟩ from
        Set.IccExtend_val H.coe_nonneg y ⟨t, ht'⟩]
      exact (hy _).2)

/-- 02.20 RP17: the innovation demanded by the proposed full state. It
subtracts the complete I--III/D4 integral and the actual initial state. -/
def referenceInnovation (D : PhysicalCouplingData H N n T Λ)
    (y : C(HorizonTime H, MindState (Fin N) n T Λ))
    (hy : ∀ t, PhysicalMindState (y t)) :
    C(HorizonTime H, MindState (Fin N) n T Λ) :=
  y - ContinuousMap.const _ D.start.val -
    horizonPrimitive H.coe_nonneg (quietForcing D y) (quietForcing_integrable D y hy)

/-- 02.20 RP17: a proposed nonnegative activity path requires no floor
push when driven by its constructed reference innovation. This derives its
reflected integral equation, including paths entering from an initial floor. -/
theorem reference_equation (D : PhysicalCouplingData H N n T Λ)
    (y : C(HorizonTime H, MindState (Fin N) n T Λ))
    (hy : ∀ t, PhysicalMindState (y t)) :
    reflectedForcing H.coe_nonneg mindFloor (quietForcing D y)
      (quietForcing_integrable D y hy) D.start.val (referenceInnovation D y hy) = y := by
  have hfree : forcingInput H.coe_nonneg (quietForcing D y)
      (quietForcing_integrable D y hy) D.start.val (referenceInnovation D y hy) = y := by
    ext t j
    change (D.start.val + horizonPrimitive H.coe_nonneg (quietForcing D y)
      (quietForcing_integrable D y hy) t +
      (y t - D.start.val - horizonPrimitive H.coe_nonneg (quietForcing D y)
        (quietForcing_integrable D y hy) t)) j = y t j
    simp
  change productReflection mindFloor _ = y
  rw [hfree]
  ext t j
  cases hj : mindFloor j
  · simp [productReflection, hj, pathCoordinate]
  · have hn : ∀ t, 0 ≤ y t j := by
      intro s
      rcases j with ij | (i | (iba | il))
      · simp [mindFloor] at hj
      · exact (hy s).1 i
      · simp [mindFloor] at hj
      · simp [mindFloor] at hj
    have hr : floorRegulator (pathCoordinate y j) t = 0 :=
      le_antisymm (floorRegulator_le _ t le_rfl (fun s _ ↦ neg_nonpos.mpr (hn s)))
        (floorReflection_nonnegative _ t).1
    change (if mindFloor j = true then floorReflection (pathCoordinate y j)
      else pathCoordinate y j) t = y t j
    rw [hj]
    change y t j + floorRegulator (pathCoordinate y j) t = y t j
    rw [hr, add_zero]

/-- 02.20 RP18: empty records have exactly zero prescribed focus pulse,
at every real time and every positive or nonpositive pause. -/
theorem empty_pulse (p : ℝ) (s : ℝ) :
    historyPulse p (emptyHistory (Fin N)) s = 0 := by
  funext i
  simp [historyPulse, emptyHistory, emptyActionSlot]

/-- 02.20 RP18: localized reflected comparison for the empty-record
physical response and a proposed complete state. Primitive regularity derives
the full state Lipschitz constant. If the original additive driver is within
dw of the constructed reference innovation, the error is at most
2*dw*exp(2*L_s*H); strict clearance excludes localization, including at H.
All trace coordinates and both learning writers are in this norm. -/
theorem quiet_corridor (D : PhysicalCouplingData H N n T Λ)
    (y : C(HorizonTime H, MindState (Fin N) n T Λ))
    (hy : ∀ t, PhysicalMindState (y t))
    (hy₀ : y ⟨0, le_rfl, H.coe_nonneg⟩ = D.start.val)
    {U B C dw : ℝ} (hU : 0 ≤ U) (hB : 0 ≤ B) (hC : 0 < C) (hdw : 0 ≤ dw)
    (hinput : ∀ s ∈ Icc 0 (H : ℝ), ‖D.world.input (emptyHistory (Fin N)) s‖ ≤ U)
    (hbound : ∀ t, ‖y t‖ ≤ B)
    (hdriver : ∀ t, ‖D.driver t - referenceInnovation D y hy t‖ ≤ dw)
    (hclose : 2 * dw * Real.exp
      (2 * (fullBoxLipschitz D.data D.regular U (B + C) : ℝ) * H) < C) :
    ∀ t, ‖D.response (emptyClocks N) t-y t‖ ≤
      2*dw*Real.exp (2*(fullBoxLipschitz D.data D.regular U (B+C) : ℝ)*H) ∧
      ‖D.response (emptyClocks N) t-y t‖ < C := by
  let e := emptyClocks N
  let x := D.response e
  let f := quietForcing D x
  let g := quietForcing D y
  let K : ℝ := fullBoxLipschitz D.data D.regular U (B+C)
  obtain ⟨hx₀, hxphys, hf₀, hx₁⟩ := physical_response_spec D e
  have hf : IntervalIntegrable f volume 0 (H : ℝ) := by
    change IntervalIntegrable (fun t ↦ assembledDrift D.data
      (D.world.input (emptyHistory (Fin N)) t) 0
      ((D.response e).IccExtend H.coe_nonneg t)) volume 0 (H : ℝ)
    simpa only [e, emptyClocks, empty_pulse] using hf₀
  have hx : reflectedForcing H.coe_nonneg mindFloor f hf D.start.val D.driver = x := by
    change reflectedForcing H.coe_nonneg mindFloor
      (fun t ↦ assembledDrift D.data (D.world.input (emptyHistory (Fin N)) t) 0
        ((D.response e).IccExtend H.coe_nonneg t)) hf D.start.val D.driver = D.response e
    simpa only [e, emptyClocks, empty_pulse] using hx₁
  have hlocal (s : HorizonTime H) (hxy : ‖x s-y s‖ ≤ C) :
      ‖f s-g s‖ ≤ K*‖x s-y s‖+0 := by
    let u := D.world.input (emptyHistory (Fin N))
    have hxb : ‖x s‖ ≤ B+C := by
      have hh := norm_le_norm_sub_add (x s) (y s)
      linarith [hbound s]
    have hyb : ‖y s‖ ≤ B+C := (hbound s).trans (le_add_of_nonneg_right hC.le)
    have hun : 0 ≤ u s := by
      simpa only [u, PhysicalWorld.input, max_eq_left s.property.1] using
        D.world.nonnegative _ (emptyHistory_valid _) s s.property
    have h := physicalDrift_box_difference D.data D.regular hU (add_nonneg hB hC.le)
      (u s) 0 (u s) 0 (x s) (y s) (hinput s s.property) (by simp) hxb
      (hinput s s.property) (by simp) hyb hun hun (by intro _; simp)
      (by intro _; simp) (hxphys s).2 (hy s).2
    dsimp only [f, g, quietForcing]
    rw [show x.IccExtend H.coe_nonneg s = x s from Set.IccExtend_val H.coe_nonneg x s,
      show y.IccExtend H.coe_nonneg s = y s from Set.IccExtend_val H.coe_nonneg y s]
    simpa only [sub_self, norm_zero, zero_add, add_zero, K, u] using h
  have hzero : ‖x ⟨0, le_rfl, H.coe_nonneg⟩-y ⟨0, le_rfl, H.coe_nonneg⟩‖ < C := by
    rw [hx₀, hy₀, sub_self, norm_zero]
    exact hC
  simpa only [zero_add, add_zero] using
    reflectedForcing_corridor_closed H.coe_nonneg mindFloor f g hf
      (quietForcing_integrable D y hy) D.start.val D.start.val D.driver
      (referenceInnovation D y hy) x y hx (reference_equation D y hy)
      (d0 := 0) (Δ := 0) le_rfl hdw (fullBoxLipschitz D.data D.regular U (B+C)).coe_nonneg
      le_rfl (by simp) (fun _ _ s _ ↦ hdriver s) (fun _ ↦ 0)
      (intervalIntegrable_const) (by intro _; simp) hlocal hzero (by simpa using hclose)

set_option maxHeartbeats 800000 in
-- The native wrapper elaborates the constructed physical flow and its subtype-valued path.
/-- 02.20 RP18: geometric clearance around a proposed complete path and
the reflected driver estimate imply the actual first native label, without
assuming any actual pulse, path identity or chosen record. The guards are
the native reads supplied by the admitted-instance constructor. -/
theorem native_label_corridor (D : PhysicalCouplingData H N n T Λ)
    (y : C(HorizonTime H, MindState (Fin N) n T Λ))
    (hy : ∀ t, PhysicalMindState (y t))
    (hy₀ : y ⟨0, le_rfl, H.coe_nonneg⟩ = D.start.val)
    (i : Fin N) {U B C dw : ℝ}
    (hU : 0 ≤ U) (hB : 0 ≤ B) (hC : 0 < C) (hdw : 0 ≤ dw)
    (hinput : ∀ s ∈ Icc 0 (H : ℝ), ‖D.world.input (emptyHistory (Fin N)) s‖ ≤ U)
    (hbound : ∀ t, ‖y t‖ ≤ B)
    (hdriver : ∀ t, ‖D.driver t - referenceInnovation D y hy t‖ ≤ dw)
    (hclose : 2 * dw * Real.exp
      (2 * (fullBoxLipschitz D.data D.regular U (B + C) : ℝ) * H) < C)
    (hfocus : ∀ t (z : PhysicalState N n T Λ), ‖z.val - y t‖ < C →
      ∀ j, D.guard true z j < 0)
    (hrival : ∀ t (z : PhysicalState N n T Λ), ‖z.val - y t‖ < C →
      ∀ j, j ≠ i → D.guard false z j < 0)
    (hwin : ∀ z : PhysicalState N n T Λ, ‖z.val - y ⟨H, H.coe_nonneg, le_rfl⟩‖ < C →
      0 < D.guard false z i) :
    ∃ t ∈ Icc 0 (H : ℝ), ((D.flow.schedule D.coupledHistory false).search 0).event =
      some (t, i) ∧
      ∀ k s j, ((D.flow.schedule D.coupledHistory true).search k).event = some (s, j) →
        t < s := by
  have hc := quiet_corridor D y hy hy₀ hU hB hC hdw hinput hbound hdriver hclose
  have hext (s : ℝ) (hs : s ∈ Icc 0 (H : ℝ)) :
      (D.flow.path (emptyClocks N)).IccExtend H.coe_nonneg s =
        D.physicalPath (emptyClocks N) ⟨s, hs⟩ := by
    change ((D.physicalPath (emptyClocks N)).IccExtend H.coe_nonneg) s = _
    exact Set.IccExtend_val H.coe_nonneg (D.physicalPath (emptyClocks N)) ⟨s, hs⟩
  apply first_label_from_empty D.flow D.coupledHistory (physical_coupled_history_spec D) i
  · intro s hs j
    change D.guard true ((D.flow.path (emptyClocks N)).IccExtend H.coe_nonneg s) j < 0
    rw [hext s hs]
    exact hfocus ⟨s, hs⟩ _ (hc ⟨s, hs⟩).2 j
  · intro s hs j hj
    change D.guard false ((D.flow.path (emptyClocks N)).IccExtend H.coe_nonneg s) j < 0
    rw [hext s hs]
    exact hrival ⟨s, hs⟩ _ (hc ⟨s, hs⟩).2 j hj
  · change 0 ≤ D.guard false
      ((D.flow.path (emptyClocks N)).IccExtend H.coe_nonneg H) i
    rw [hext H ⟨H.coe_nonneg, le_rfl⟩]
    exact (hwin _ (hc ⟨H, H.coe_nonneg, le_rfl⟩).2).le

end
end MindFormal.AccessibleOutcome
