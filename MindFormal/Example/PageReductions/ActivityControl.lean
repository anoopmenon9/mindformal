import MindFormal.Run.RestartedActivity
set_option linter.style.header false

/-! Source-specific continuous controls for wrong-action tubes. The complete
mind enters only through its universally bounded, nonnegative activity target. -/
namespace MindFormal.PageReductions
noncomputable section
open Set MeasureTheory
open scoped NNReal

/-- A negative linear driver cancels a constant positive drift at the floor. -/
def suppressDriver {H : ℝ} (ν : ℝ) : C(HorizonTime H, ℝ) :=
  ⟨fun t ↦ -ν * t, by fun_prop⟩

/-- This zero comparison is solved explicitly, including its regulator. -/
theorem suppress_dynamics {H : ℝ} (hH : 0 ≤ H) (ν : ℝ) :
    ScalarDynamics hH 0 (suppressDriver ν) (fun _ ↦ ν) := by
  refine ⟨intervalIntegrable_const, ⟨0, rfl, fun _ _ _ ↦ le_rfl,
    by intros; rfl, ?_⟩, fun _ ↦ le_rfl⟩
  intro t
  simp [suppressDriver]
  ring

/-- A positive ramp supplies a scalar target through the additive driver. -/
def raiseDriver {H : ℝ} (ν A : ℝ) : C(HorizonTime H, ℝ) :=
  ⟨fun t ↦ ν * A * t, by fun_prop⟩

/-- The raised reference solves drift -νx with its explicit linear driver. -/
theorem raise_dynamics {H : ℝ} (hH : 0 ≤ H) (ν : ℝ≥0) {A : ℝ} (hA : 0 ≤ A) :
    ScalarDynamics hH (scalarReference ν A 0) (raiseDriver ν A)
      (fun t ↦ -(ν : ℝ) * referenceActivity ν A 0 t) := by
  have hc : Continuous (referenceActivity (ν : ℝ) A 0) := by
    unfold referenceActivity
    fun_prop
  refine ⟨(continuous_const.mul hc).intervalIntegrable _ _,
    ⟨0, rfl, fun _ _ _ ↦ le_rfl, by intros; rfl, ?_⟩, ?_⟩
  · intro t
    have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun u _ ↦ referenceActivity_solves (ν : ℝ) A 0 u)
      ((continuous_const.mul (continuous_const.sub hc)).intervalIntegrable 0 (t : ℝ))
    have hf : (fun u ↦ (ν : ℝ) * (A - referenceActivity ν A 0 u)) =
        fun u ↦ -(ν : ℝ) * referenceActivity ν A 0 u + ν * A := by funext u; ring
    rw [hf] at hi
    have hj := intervalIntegral.integral_add (μ := volume) (a := (0 : ℝ)) (b := (t : ℝ))
      (show IntervalIntegrable (fun u ↦ -(ν : ℝ) * referenceActivity ν A 0 u) volume 0 t from
        (continuous_const.mul hc).intervalIntegrable _ _)
      (show IntervalIntegrable (fun _ : ℝ ↦ (ν : ℝ) * A) volume 0 t from intervalIntegrable_const)
    rw [hj] at hi
    simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hi
    change referenceActivity ν A 0 t = referenceActivity ν A 0 0 + _ +
      (ν * A * t - ν * A * 0) + 0
    linarith
  · intro t
    exact scalarReference_nonnegative ν hA le_rfl t.property.1

/-- Any original scalar activity with target at most one stays near the
floor on the negative-driver tube, regardless of all other moving coordinates. -/
theorem suppressed_activity {H δ : ℝ} (hH : 0 ≤ H) (ν : ℝ≥0)
    (x w : C(HorizonTime H, ℝ)) (target : ℝ → ℝ)
    (hx : ScalarDynamics hH x w (fun t ↦ ν * (target t - x.IccExtend hH t)))
    (hstart : x ⟨0, le_rfl, hH⟩ = 0) (hδ : 0 ≤ δ)
    (hb : ∀ t : HorizonTime H, target t ≤ 1)
    (hw : ∀ t : HorizonTime H,
      |(w t - w ⟨0, le_rfl, hH⟩) + ν * t| ≤ δ) :
    ∀ t : HorizonTime H, x t ≤ 2 * δ := by
  intro t
  have he := scalar_dissipative_comparison hH x 0 w (suppressDriver ν) _ _ hx
    (suppress_dynamics hH ν) t hδ (by simpa [hstart] using hδ)
    (fun u _ ↦ by simpa [suppressDriver] using hw u) ?_
  · simpa using he
  · intro u _ _
    have hev : x.IccExtend hH (u : ℝ) = x u := Set.IccExtend_val hH x u
    rw [hev]
    have h := hx.nonnegative u
    have hh := hb u
    change (ν : ℝ) * (target u - x u) ≤ ν
    nlinarith [ν.coe_nonneg]

/-- Any original scalar activity with a nonnegative target rises on the
positive-driver tube, without requiring a fixed target or a zero current state. -/
theorem raised_activity {H δ A : ℝ} (hH : 0 ≤ H) (ν : ℝ≥0)
    (x w : C(HorizonTime H, ℝ)) (target : ℝ → ℝ)
    (hx : ScalarDynamics hH x w (fun t ↦ ν * (target t - x.IccExtend hH t)))
    (hA : 0 ≤ A) (hδ : 0 ≤ δ)
    (hb : ∀ t : HorizonTime H, 0 ≤ target t)
    (hw : ∀ t : HorizonTime H,
      |(w t - w ⟨0, le_rfl, hH⟩) - ν * A * t| ≤ δ) :
    ∀ t : HorizonTime H, referenceActivity ν A 0 t - 2 * δ ≤ x t := by
  intro t
  have he := scalar_dissipative_comparison hH (scalarReference ν A 0) x
    (raiseDriver ν A) w _ _ (raise_dynamics hH ν hA) hx t hδ ?_ ?_ ?_
  · change referenceActivity ν A 0 t - x t ≤ 2 * δ at he
    linarith
  · have h := hx.nonnegative ⟨0, le_rfl, hH⟩
    simp [scalarReference, referenceActivity]
    linarith
  · intro u _
    simpa [raiseDriver, abs_sub_comm] using hw u
  · intro u _ hxy
    have hev : x.IccExtend hH (u : ℝ) = x u := Set.IccExtend_val hH x u
    rw [hev]
    change x u ≤ referenceActivity ν A 0 u at hxy
    change -(ν : ℝ) * referenceActivity ν A 0 u ≤ ν * (target u - x u)
    nlinarith [hb u, ν.coe_nonneg]

/-- Suppression is transferred to an actual complete physical history. -/
theorem suppress_global {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]
    (G : PhysicalGlobalData N n T Λ) (i : Fin N) (H : ℝ≥0) {δ : ℝ} (hδ : 0 ≤ δ)
    (hstart : mindActivity (G.state 0) i = 0)
    (hw : ∀ t ∈ Icc (0 : ℝ) H,
      |G.driver t.toNNReal (.inr (.inl i)) + G.data.activity.ν * t| ≤ δ) :
    ∀ t ∈ Icc (0 : ℝ) H, mindActivity (G.state t) i ≤ 2 * δ := by
  let D := G.toFinite H
  let x := pathCoordinate (D.response D.coupledHistory) (.inr (.inl i))
  let w := pathCoordinate D.driver (.inr (.inl i))
  let ν : ℝ≥0 := ⟨G.data.activity.ν, G.data.activity.ν_pos.le⟩
  have hx := physical_scalar_dynamics D D.coupledHistory i
  have h0 : x ⟨0, le_rfl, H.property⟩ = 0 := by
    rw [G.window_activity]
    exact hstart
  have he := suppressed_activity H.property ν x w (D.scalarTarget D.coupledHistory i)
    hx h0 hδ (fun u ↦ ?_) (fun u ↦ ?_)
  · intro t ht
    exact (G.window_activity H i ⟨t, ht⟩) ▸ he ⟨t, ht⟩
  · rw [G.window_target H i u.property]
    exact (G.target_bounds i u).2.le.trans (by linarith [G.data.activity.g_pos])
  · change |pathCoordinate (G.toFinite H).driver (.inr (.inl i)) u -
        pathCoordinate (G.toFinite H).driver (.inr (.inl i)) ⟨0, le_rfl, H.property⟩ +
        G.data.activity.ν * u| ≤ δ
    rw [G.window_driver H i u, G.window_driver H i ⟨0, le_rfl, H.property⟩]
    simpa [G.driver_zero] using hw u u.property

/-- The positive-ramp lower bound applies after any deterministic training
cut, retaining the actual state and all history at that cut. -/
theorem raise_global {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]
    (G : PhysicalGlobalData N n T Λ) (i : Fin N) (H : ℝ≥0)
    (c : HorizonTime (H : ℝ)) {δ A : ℝ} (hδ : 0 ≤ δ) (hA : 0 ≤ A)
    (hw : ∀ t ∈ Icc (c : ℝ) H,
      |G.driver t.toNNReal (.inr (.inl i)) - G.driver (c : ℝ).toNNReal (.inr (.inl i)) -
        G.data.activity.ν * A * (t - c)| ≤ δ) :
    referenceActivity G.data.activity.ν A 0 ((H : ℝ) - c) - 2 * δ ≤
      mindActivity (G.state H) i := by
  let hc : 0 ≤ (H : ℝ) - c := sub_nonneg.mpr c.property.2
  let D := G.toFinite H
  let x := shiftPath c (pathCoordinate (D.response D.coupledHistory) (.inr (.inl i)))
  let w := shiftPath c (pathCoordinate D.driver (.inr (.inl i)))
  let ν : ℝ≥0 := ⟨G.data.activity.ν, G.data.activity.ν_pos.le⟩
  have hd := G.activity_window_dynamics H c i
  have he := raised_activity hc ν x w (fun t ↦ G.target i (c+t)) hd hA hδ
    (fun u ↦ (G.target_bounds i (c+u)).1) (fun u ↦ ?_)
      ⟨(H : ℝ) - c, hc, le_rfl⟩
  · change referenceActivity G.data.activity.ν A 0 ((H : ℝ) - c) - 2 * δ ≤
      shiftPath c (pathCoordinate ((G.toFinite H).response (G.toFinite H).coupledHistory)
        (.inr (.inl i))) ⟨(H : ℝ) - c, hc, le_rfl⟩ at he
    rw [G.shift_activity] at he
    rw [show (c : ℝ) + ((H : ℝ) - c) = H by ring] at he
    exact he
  · change |shiftPath c (pathCoordinate D.driver (.inr (.inl i))) u -
      shiftPath c (pathCoordinate D.driver (.inr (.inl i))) ⟨0, le_rfl, hc⟩ -
        G.data.activity.ν * A * u| ≤ δ
    rw [G.shift_driver, G.shift_driver]
    simpa using hw (c+u) ⟨by linarith [u.property.1], by linarith [u.property.2]⟩

end
end MindFormal.PageReductions
