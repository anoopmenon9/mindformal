import MindFormal.Run.RestartedActivity
set_option linter.style.header false

/-! Sharp linear-growth comparison for original nonfloor coordinates after a cut. -/
namespace MindFormal
noncomputable section
open Set MeasureTheory

variable {N n : ℕ} {T Λ I : Type*} [Fintype T] [Fintype Λ] [Fintype I]

/-- Complete drifts with linear growth and the actual entering state/driver
increments give the sharp affine Grönwall bound. No writer or incoming row
is held fixed. Applications must prove the coefficient bound on their run. -/
theorem PhysicalGlobalData.nonfloor_linear_from (G : PhysicalGlobalData N n T Λ)
    (rows : I → CoordinateIndex (Fin N) n T Λ) (hrows : ∀ i, mindFloor (rows i) = false)
    {a t W b F c : ℝ} (ha : 0 ≤ a) (hat : a ≤ t)
    (hW : 0 ≤ W) (hb : 0 ≤ b) (hF : 0 ≤ F) (hc : 0 < c)
    (hstart : ∀ i, |G.state a (rows i)| ≤ W)
    (hξ : ∀ r ∈ Icc a t, ∀ i,
      |G.driver r.toNNReal (rows i) - G.driver a.toNNReal (rows i)| ≤ b)
    (hd : ∀ r ∈ Ioc a t, ∀ i,
      |assembledDrift G.data (G.input r) (G.pulse r) (G.state r) (rows i)| ≤
        F + c * ‖fun j ↦ G.state r (rows j)‖) (i : I) :
    |G.state t (rows i)| ≤
      (W + b) * Real.exp (c * (t - a)) + F * (Real.exp (c * (t - a)) - 1) / c := by
  let φ : ℝ → ℝ := fun r ↦ ‖fun j ↦ G.state (a + r) (rows j)‖
  have hφ : Continuous φ :=
    (continuous_pi fun j ↦ (continuous_apply (rows j)).comp
      (G.state.continuous.comp (continuous_const.add continuous_id))).norm
  have hφ0 (r : ℝ) : 0 ≤ φ r := norm_nonneg _
  have hle : ∀ u ∈ Icc 0 (t - a),
      φ u ≤ (W + b) + F * u + c * ∫ r in (0 : ℝ)..u, φ r := by
    intro u hu
    have hau : a ≤ a + u := by linarith [hu.1]
    have haut : a + u ≤ t := by linarith [hu.2]
    have hIi : 0 ≤ ∫ r in (0 : ℝ)..u, φ r :=
      intervalIntegral.integral_nonneg hu.1 (fun r _ ↦ hφ0 r)
    apply (pi_norm_le_iff_of_nonneg (add_nonneg
      (add_nonneg (add_nonneg hW hb) (mul_nonneg hF hu.1)) (mul_nonneg hc.le hIi))).mpr
    intro j
    have he := physicalGlobal_increment G (rows j) (hrows j) ha hau
    have hdi := physicalGlobal_drift_coordinate_integrable G (rows j) ha hau
    have hright : Continuous (fun r ↦ F + c * ‖fun k ↦ G.state r (rows k)‖) := by
      fun_prop
    have hbound : |∫ r in a..(a + u),
        assembledDrift G.data (G.input r) (G.pulse r) (G.state r) (rows j)| ≤
        ∫ r in a..(a + u), (F + c * ‖fun k ↦ G.state r (rows k)‖) := by
      apply (intervalIntegral.abs_integral_le_integral_abs hau).trans
      apply intervalIntegral.integral_mono_on_of_le_Ioo hau hdi.abs
        (hright.intervalIntegrable _ _)
      intro r hr
      exact hd r ⟨hr.1, hr.2.le.trans haut⟩ j
    have hint : (∫ r in a..(a + u), (F + c * ‖fun k ↦ G.state r (rows k)‖)) =
        F * u + c * ∫ r in (0 : ℝ)..u, φ r := by
      have hshift := intervalIntegral.integral_comp_add_left
        (fun r ↦ F + c * ‖fun k ↦ G.state r (rows k)‖) a (a := 0) (b := u)
      rw [add_zero] at hshift
      rw [← hshift]
      change (∫ r in (0 : ℝ)..u, (F + c * φ r)) = _
      rw [intervalIntegral.integral_add intervalIntegrable_const
        ((hφ.intervalIntegrable _ _).const_mul c), intervalIntegral.integral_const,
        intervalIntegral.integral_const_mul]
      simp only [sub_zero, smul_eq_mul]
      ring
    rw [hint] at hbound
    have hnoise := hξ (a + u) ⟨hau, haut⟩ j
    have ha1 := abs_add_le (G.state a (rows j))
      ((∫ r in a..(a + u), assembledDrift G.data (G.input r) (G.pulse r)
        (G.state r) (rows j)) +
        (G.driver (a + u).toNNReal (rows j) - G.driver a.toNNReal (rows j)))
    have ha2 := abs_add_le
      (∫ r in a..(a + u), assembledDrift G.data (G.input r) (G.pulse r)
        (G.state r) (rows j))
      (G.driver (a + u).toNNReal (rows j) - G.driver a.toNNReal (rows j))
    have he' : G.state (a + u) (rows j) = G.state a (rows j) +
      ((∫ r in a..(a + u), assembledDrift G.data (G.input r) (G.pulse r)
        (G.state r) (rows j)) +
        (G.driver (a + u).toNNReal (rows j) - G.driver a.toNNReal (rows j))) := by
      linarith
    change |G.state (a + u) (rows j)| ≤ _
    rw [he']
    linarith [hstart j]
  have hf := le_affine_exp_of_le_add_integral hc hF hφ hφ0 hle
    (t - a) ⟨sub_nonneg.mpr hat, le_rfl⟩
  have hpi := norm_le_pi_norm (fun j ↦ G.state t (rows j)) i
  have hφt : φ (t - a) = ‖fun j ↦ G.state t (rows j)‖ := by
    dsimp [φ]
    rw [add_sub_cancel]
  rw [hφt] at hf
  exact hpi.trans hf

end
end MindFormal
