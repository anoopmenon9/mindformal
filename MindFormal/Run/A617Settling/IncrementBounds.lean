import MindFormal.Run.A617Settling.EvolutionActivity
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

/-! Increment estimates for the installed reflected physical solution.
The regulator contributes a nonnegative activity increment. -/
namespace MindFormal.A617Settling.Evolution
noncomputable section
open Set MeasureTheory
open scoped NNReal
variable {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]

theorem activity_increment_lower (R : Evolution N n T Λ) (i : Fin N)
    (s t : ℝ≥0) (hst : s ≤ t) :
    (∫ u in (s : ℝ)..(t : ℝ),
      assembledDrift R.data (R.input u) (R.pulse u) (R.state u) (.inr (.inl i))) +
        (R.driver t (.inr (.inl i)) - R.driver s (.inr (.inl i))) ≤
      mindActivity (R.state t) i - mindActivity (R.state s) i := by
  let x := pathCoordinate (R.finitePath t) (.inr (.inl i))
  let w := pathCoordinate (R.finiteDriver t) (.inr (.inl i))
  let f := fun u ↦ R.data.activity.ν * (R.target i u - x.IccExtend t.coe_nonneg u)
  let b := fun u ↦ assembledDrift R.data (R.input u) (R.pulse u) (R.state u)
    (.inr (.inl i))
  have hf : EqOn f b (Icc (0 : ℝ) t) := by
    intro u hu
    have hx : x.IccExtend t.coe_nonneg u = mindActivity (R.state u) i := by
      change Set.IccExtend t.coe_nonneg x u = _
      rw [Set.IccExtend_val t.coe_nonneg x ⟨u, hu⟩]
      exact congrArg (fun z ↦ mindActivity z i) (R.state_at t ⟨u, hu⟩).symm
    dsimp only [f]
    rw [hx]
    rfl
  obtain ⟨k, _, hkm, _, hke⟩ := (R.scalar_dynamics t i).regulator
  let a : HorizonTime (t : ℝ) := ⟨s, s.coe_nonneg, hst⟩
  let z : HorizonTime (t : ℝ) := ⟨t, t.coe_nonneg, le_rfl⟩
  have hs := hke a
  have ht := hke z
  have hfi (u : ℝ) (hu : u ∈ Icc 0 (t : ℝ)) :
      (∫ v in (0 : ℝ)..u, f v) = ∫ v in (0 : ℝ)..u, b v := by
    apply intervalIntegral.integral_congr
    intro v hv
    rw [uIcc_of_le hu.1] at hv
    exact hf ⟨hv.1, hv.2.trans hu.2⟩
  change x a = x ⟨0, le_rfl, t.coe_nonneg⟩ + (∫ v in (0 : ℝ)..(s : ℝ), f v) +
    (w a - w ⟨0, le_rfl, t.coe_nonneg⟩) + k a at hs
  change x z = x ⟨0, le_rfl, t.coe_nonneg⟩ + (∫ v in (0 : ℝ)..(t : ℝ), f v) +
    (w z - w ⟨0, le_rfl, t.coe_nonneg⟩) + k z at ht
  rw [hfi s ⟨s.coe_nonneg, hst⟩] at hs
  rw [hfi t ⟨t.coe_nonneg, le_rfl⟩] at ht
  have hadd := intervalIntegral.integral_add_adjacent_intervals
    (R.drift_coordinate_integrable (.inr (.inl i)) le_rfl s.coe_nonneg)
    (R.drift_coordinate_integrable (.inr (.inl i)) s.coe_nonneg hst)
  have hk := hkm (show a ≤ z from hst)
  have hxa : x a = mindActivity (R.state s) i :=
    congrArg (fun z ↦ mindActivity z i) (R.state_at t a).symm
  have hxz : x z = mindActivity (R.state t) i :=
    congrArg (fun z ↦ mindActivity z i) (R.state_at t z).symm
  rw [hxa] at hs
  rw [hxz] at ht
  dsimp only [mindActivity] at hs ht
  change (∫ u in (0 : ℝ)..(s : ℝ), b u) + (∫ u in (s : ℝ)..(t : ℝ), b u) =
    ∫ u in (0 : ℝ)..(t : ℝ), b u at hadd
  change R.state t (.inr (.inl i)) - R.state s (.inr (.inl i)) ≥
    (∫ u in (s : ℝ)..(t : ℝ), b u) + (w z - w a)
  linarith only [hs, ht, hk, hadd]

theorem drift_integral_bound (R : Evolution N n T Λ)
    (j : CoordinateIndex (Fin N) n T Λ)
    {H : ℝ≥0} {K : ℝ}
    (hb : ∀ u : ℝ≥0, u ≤ H →
      ‖assembledDrift R.data (R.input u) (R.pulse u) (R.state u)‖ ≤ K)
    (s t : ℝ≥0) (hst : s ≤ t) (ht : t ≤ H) :
    |∫ u in (s : ℝ)..(t : ℝ),
      assembledDrift R.data (R.input u) (R.pulse u) (R.state u) j| ≤
      K * ((t : ℝ) - s) := by
  have hi := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := (s : ℝ)) (b := (t : ℝ)) (f := fun u ↦
      assembledDrift R.data (R.input u) (R.pulse u) (R.state u) j) (C := K) (by
      intro u hu
      rw [uIoc_of_le (show (s : ℝ) ≤ t from hst)] at hu
      have hu0 : 0 ≤ u := s.coe_nonneg.trans hu.1.le
      have huH : u.toNNReal ≤ H := by
        simpa only [Real.toNNReal_coe] using
          Real.toNNReal_le_toNNReal (show u ≤ (H : ℝ) from hu.2.trans ht)
      have hu' := hb u.toNNReal huH
      rw [Real.coe_toNNReal u hu0] at hu'
      exact (norm_le_pi_norm _ j).trans hu')
  simpa only [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr
    (show (s : ℝ) ≤ t from hst))] using hi

theorem coordinate_increment_bound (R : Evolution N n T Λ)
    (j : CoordinateIndex (Fin N) n T Λ) (hj : mindFloor j = false)
    {H : ℝ≥0} {K : ℝ}
    (hb : ∀ u : ℝ≥0, u ≤ H →
      ‖assembledDrift R.data (R.input u) (R.pulse u) (R.state u)‖ ≤ K)
    (s t : ℝ≥0) (hst : s ≤ t) (ht : t ≤ H) :
    |R.state t j - R.state s j - (R.driver t j - R.driver s j)| ≤
      K * ((t : ℝ) - s) := by
  have he := R.increment j hj (s := (s : ℝ)) (t := (t : ℝ))
    s.coe_nonneg (show (s : ℝ) ≤ t from hst)
  simp only [Real.toNNReal_coe] at he
  rw [he, add_sub_cancel_right]
  exact R.drift_integral_bound j hb s t hst ht

theorem activity_increment_bound (R : Evolution N n T Λ) (i : Fin N)
    {H : ℝ≥0} {K : ℝ}
    (hb : ∀ u : ℝ≥0, u ≤ H →
      ‖assembledDrift R.data (R.input u) (R.pulse u) (R.state u)‖ ≤ K)
    (s t : ℝ≥0) (hst : s ≤ t) (ht : t ≤ H) :
    R.driver t (.inr (.inl i)) - R.driver s (.inr (.inl i)) - K * ((t : ℝ) - s) ≤
      mindActivity (R.state t) i - mindActivity (R.state s) i := by
  have h := R.activity_increment_lower i s t hst
  have hI := (abs_le.mp (R.drift_integral_bound (.inr (.inl i)) hb s t hst ht)).1
  linarith only [h, hI]

end
end MindFormal.A617Settling.Evolution
