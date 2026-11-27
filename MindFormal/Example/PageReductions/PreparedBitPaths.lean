import MindFormal.Example.PageReductions.PreparedBit
set_option linter.style.header false

/-! Exact activity/trace agreement and covariance-null value contrasts on
PAGE1 A6's original own history. -/
namespace MindFormal.PageReductions.NativeBit
noncomputable section
open Set MeasureTheory
open scoped NNReal

/-- Identical zero targets and identical drivers preserve activity equality,
including the constructed minimal lower regulators. -/
theorem zero_target_equal_activity {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]
    (G : PhysicalGlobalData N n T Λ) (H : ℝ≥0) (i j : Fin N)
    (hstart : mindActivity (G.state 0) i = mindActivity (G.state 0) j)
    (htarget : ∀ t ∈ Icc (0 : ℝ) H, G.target i t = 0 ∧ G.target j t = 0)
    (hnoise : ∀ t ∈ Icc (0 : ℝ) H, G.driver t.toNNReal (.inr (.inl i)) =
      G.driver t.toNNReal (.inr (.inl j))) :
    ∀ t ∈ Icc (0 : ℝ) H, mindActivity (G.state t) i = mindActivity (G.state t) j := by
  let D := G.toFinite H
  let x := fun k ↦ pathCoordinate (D.response D.coupledHistory) (.inr (.inl k))
  let w := fun k ↦ pathCoordinate D.driver (.inr (.inl k))
  have hw : w i = w j := by
    ext t
    exact (G.window_driver H i t).trans ((hnoise t t.property).trans
      (G.window_driver H j t).symm)
  have order (a b : Fin N) (hstart : mindActivity (G.state 0) a ≤ mindActivity (G.state 0) b)
      (hn : w a = w b) (ht : ∀ t ∈ Icc (0 : ℝ) H, G.target a t = 0 ∧ G.target b t = 0)
      (t : HorizonTime (H : ℝ)) : x a t ≤ x b t := by
    have hx := physical_scalar_dynamics D D.coupledHistory a
    have hy := physical_scalar_dynamics D D.coupledHistory b
    change ScalarDynamics H.property (x a) (w a) (fun s ↦ G.data.activity.ν *
      (D.scalarTarget D.coupledHistory a s - (x a).IccExtend H.property s)) at hx
    change ScalarDynamics H.property (x b) (w b) (fun s ↦ G.data.activity.ν *
      (D.scalarTarget D.coupledHistory b s - (x b).IccExtend H.property s)) at hy
    rw [← hn] at hy
    apply scalar_same_innovation_order H.property (x a) (x b) (w a) _ _ hx hy t
    · change x a ⟨0, le_rfl, H.property⟩ ≤ x b ⟨0, le_rfl, H.property⟩
      have h₁ := G.window_activity H a ⟨0, le_rfl, H.property⟩
      have h₂ := G.window_activity H b ⟨0, le_rfl, H.property⟩
      change x a ⟨0, le_rfl, H.property⟩ = mindActivity (G.state 0) a at h₁
      change x b ⟨0, le_rfl, H.property⟩ = mindActivity (G.state 0) b at h₂
      rw [h₁, h₂]
      exact hstart
    · intro u _ hub
      dsimp only [D]
      rw [G.window_target H a u.property, G.window_target H b u.property,
        (ht u u.property).1, (ht u u.property).2,
        show (x a).IccExtend H.property (u : ℝ) = x a u from Set.IccExtend_val H.property (x a) u,
        show (x b).IccExtend H.property (u : ℝ) = x b u from Set.IccExtend_val H.property (x b) u]
      exact mul_le_mul_of_nonneg_left (sub_le_sub_left hub 0) G.data.activity.ν_pos.le
  intro t ht
  have h₁ := order i j hstart.le hw htarget ⟨t, ht⟩
  have h₂ := order j i hstart.symm.le hw.symm
    (fun t ht ↦ ⟨(htarget t ht).2, (htarget t ht).1⟩) ⟨t, ht⟩
  simpa only [x, D, G.window_activity] using le_antisymm h₁ h₂

/-- A continuous scalar homogeneous equation with zero start has the zero
solution. This is a derived ODE step, not a held trajectory. -/
theorem linear_zero_on {w a : ℝ → ℝ} {H : ℝ}
    (hw : Continuous w) (ha : Continuous a) (hw0 : w 0 = 0)
    (hd : ∀ t ∈ Icc 0 H, HasDerivWithinAt w (a t * w t) (Ici 0) t) :
    ∀ t ∈ Icc 0 H, w t = 0 := by
  have he (t : ℝ) (ht : t ∈ Icc 0 H) :
      w t = w 0 + ∫ s in (0 : ℝ)..t, a s * w s := by
    have hh := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le ht.1 hw.continuousOn
      (fun s hs ↦ (hd s ⟨hs.1.le, hs.2.le.trans ht.2⟩).mono
        (show Ioi s ⊆ Ici 0 from fun u hu ↦ hs.1.le.trans hu.le))
      ((ha.mul hw).intervalIntegrable _ _)
    linarith
  intro t ht
  rw [contrast_integral_solution ht.1 hw ha
    (fun u hu ↦ he u ⟨hu.1, hu.2.trans ht.2⟩), hw0, zero_mul]

/-- Equal activities and starts give equal D4 traces with no trace noise. -/
theorem equal_activity_trace {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]
    (G : PhysicalGlobalData N n T Λ) {H : ℝ} (i j : Fin N) (l : Λ)
    (hr0 : mindTrace (G.state 0) i l = mindTrace (G.state 0) j l)
    (hx : ∀ t ∈ Icc 0 H, mindActivity (G.state t) i = mindActivity (G.state t) j) :
    ∀ t ∈ Icc 0 H, mindTrace (G.state t) i l = mindTrace (G.state t) j l := by
  let w := fun t ↦ mindTrace (G.state t) i l - mindTrace (G.state t) j l
  have hw : Continuous w := by unfold w mindTrace; fun_prop
  have hh := linear_zero_on hw (a := fun _ ↦ -G.data.rate l) continuous_const
    (by simp only [w, hr0, sub_self]) (by
      intro t ht
      have hd := (physicalGlobal_trace_derivative G t ht.1 i l).sub
        (physicalGlobal_trace_derivative G t ht.1 j l)
      rw [hx t ht] at hd
      convert hd using 1
      dsimp [w]
      ring)
  intro t ht
  exact sub_eq_zero.mp (hh t ht)

variable {Ω : Type*} [MeasurableSpace Ω]

theorem prepared_equal_activity_trace (G : EquationGround Ω (Coord 2))
    (hG : CompletedEquationGround G) (H : ℝ≥0) (bit : Bool) :
    ∀ᵐ ω ∂G.μ, ∀ t ∈ Icc (0 : ℝ) H,
      mindActivity (((preparedExperiment G hG H bit).supportHistory ω).state t) 0 =
        mindActivity (((preparedExperiment G hG H bit).supportHistory ω).state t) 1 ∧
      mindTrace (((preparedExperiment G hG H bit).supportHistory ω).state t) 0 () =
        mindTrace (((preparedExperiment G hG H bit).supportHistory ω).state t) 1 () := by
  filter_upwards [prepared_shared_drivers G hG H bit] with ω hn
  let R := (preparedExperiment G hG H bit).supportHistory ω
  have hx := zero_target_equal_activity R H 0 1
    (by rw [physicalGlobal_state_zero]; rfl)
    (fun t _ ↦ ⟨prepared_target_zero G hG H bit ω 0 t,
      prepared_target_zero G hG H bit ω 1 t⟩)
    (fun t ht ↦ (hn t.toNNReal (by simpa using Real.toNNReal_le_toNNReal ht.2)).1)
  have hr := equal_activity_trace R (H := H) 0 1 ()
    (by rw [physicalGlobal_state_zero]; rfl) hx
  exact fun t ht ↦ ⟨hx t ht, hr t ht⟩

end
end MindFormal.PageReductions.NativeBit
