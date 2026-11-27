import MindFormal.Tools.A699Shared.ReflectedDriverBound
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A699Shared
noncomputable section
open Set
open scoped NNReal

/-- Uniform comparison with reflected Brownian motion from zero, derived
from a continuous path's primitive equation and minimal floor push. The
driver may already include a drift primitive and an original martingale
error. Both initial and centered-driver errors are charged; no distance
from the floor or differentiability of the regulator is required. -/
theorem floor_distance_bound (H : ℝ≥0) (X K Z W : ℝ≥0 → ℝ)
    (hXc : Continuous X) (hKc : Continuous K) (hZc : Continuous Z) (hWc : Continuous W)
    (hX : ∀ t ≤ H, X t = X 0 + (Z t - Z 0) + (K t - K 0))
    (hXp : ∀ t ≤ H, 0 ≤ X t)
    (hKm : MonotoneOn K (Icc 0 H))
    (hKf : ∀ a b, a ≤ b → b ≤ H → (∀ t ∈ Icc a b, 0 < X t) → K a = K b)
    {δ : ℝ} (hδ : 0 ≤ δ) (hinit : |X 0| ≤ δ)
    (hdriver : ∀ t ≤ H, |(Z t - Z 0) - (W t - W 0)| ≤ δ)
    (t : ℝ≥0) (ht : t ≤ H) :
    |X t - reflectedBrownianPath 0 W hWc t| ≤ 2 * δ := by
  let x := restrictScalar H X hXc
  let z := restrictScalar H Z hZc
  let w := restrictScalar H W hWc
  let k := restrictScalar H (fun s ↦ K s - K 0) (hKc.sub continuous_const)
  have htime (s : HorizonTime (H : ℝ)) : s.val.toNNReal ≤ H :=
    Real.toNNReal_le_iff_le_coe.2 s.property.2
  have hdyn : ScalarDynamics H.coe_nonneg x z (fun _ ↦ 0) := by
    refine ⟨intervalIntegrable_const, ⟨k, ?_, ?_, ?_, ?_⟩, ?_⟩
    · simp [k, restrictScalar]
    · intro a b hab
      exact sub_le_sub_right
        (hKm ⟨bot_le, htime a⟩ ⟨bot_le, htime b⟩ (Real.toNNReal_le_toNNReal hab)) _
    · intro a b hab hpos
      have he := hKf a.val.toNNReal b.val.toNNReal (Real.toNNReal_le_toNNReal hab)
        (htime b) (fun s hs ↦ by
          let v : HorizonTime (H : ℝ) := ⟨s, s.coe_nonneg, hs.2.trans (htime b)⟩
          have hv : v ∈ Icc a b := by
            constructor
            · change a.val ≤ (s : ℝ)
              exact (Real.toNNReal_le_iff_le_coe).1 hs.1
            · change (s : ℝ) ≤ b.val
              exact (Real.le_toNNReal_iff_coe_le b.property.1).1 hs.2
          simpa [x, restrictScalar, v] using hpos v hv)
      change K a.val.toNNReal - K 0 = K b.val.toNNReal - K 0
      rw [he]
    · intro s
      simpa [x, z, k, restrictScalar, add_assoc] using hX _ (htime s)
    · intro s
      exact hXp _ (htime s)
  have hy := scalarOU_dynamics H.coe_nonneg 0 0 (le_refl (0 : ℝ)) w
  have hy' : ScalarDynamics H.coe_nonneg (scalarOU H.coe_nonneg 0 0 0 w) w
      (fun _ ↦ 0) := by simpa only [NNReal.coe_zero, zero_mul] using hy
  have h0 : scalarOU H.coe_nonneg 0 0 0 w ⟨0, le_rfl, H.coe_nonneg⟩ = 0 :=
    scalarOU_initial H.coe_nonneg 0 0 (le_refl 0) w
  let s : HorizonTime (H : ℝ) := ⟨t, t.coe_nonneg, ht⟩
  have hdr (u : HorizonTime (H : ℝ)) :
      |(z u - z ⟨0, le_rfl, H.coe_nonneg⟩) -
        (w u - w ⟨0, le_rfl, H.coe_nonneg⟩)| ≤ δ := by
    simpa [z, w, restrictScalar] using hdriver _ (htime u)
  have hf := scalar_dissipative_comparison H.coe_nonneg x _ z w (fun _ ↦ 0)
    (fun _ ↦ 0) hdyn hy' s hδ
    (by simpa [h0, x, restrictScalar] using (abs_le.1 hinit).2)
    (fun u _ ↦ hdr u) (fun _ _ _ ↦ le_rfl)
  have hb := scalar_dissipative_comparison H.coe_nonneg _ x w z (fun _ ↦ 0)
    (fun _ ↦ 0) hy' hdyn s hδ
    (by
      simp only [h0]
      simp only [x, restrictScalar, ContinuousMap.coe_mk, Real.toNNReal_zero]
      linarith [(abs_le.1 hinit).1])
    (fun u _ ↦ by simpa only [abs_sub_comm] using hdr u) (fun _ _ _ ↦ le_rfl)
  rw [reflectedBrownianPath, globalScalar_on_horizon 0 0 (le_refl 0) W hWc H t ht]
  have hx : x s = X t := by simp [x, s, restrictScalar]
  rw [hx] at hf hb
  exact abs_le.2 ⟨by linarith, hf⟩


/-- The same physical-floor estimate with any nonnegative reference start. -/
theorem floor_distance_bound_from (H : ℝ≥0) (X K Z W : ℝ≥0 → ℝ)
    (hXc : Continuous X) (hKc : Continuous K) (hZc : Continuous Z) (hWc : Continuous W)
    (hX : ∀ t ≤ H, X t = X 0 + (Z t - Z 0) + (K t - K 0))
    (hXp : ∀ t ≤ H, 0 ≤ X t)
    (hKm : MonotoneOn K (Icc 0 H))
    (hKf : ∀ a b, a ≤ b → b ≤ H → (∀ t ∈ Icc a b, 0 < X t) → K a = K b)
    {z₀ δ : ℝ} (hz₀ : 0 ≤ z₀) (hδ : 0 ≤ δ) (hinit : |X 0 - z₀| ≤ δ)
    (hdriver : ∀ t ≤ H, |(Z t - Z 0) - (W t - W 0)| ≤ δ)
    (t : ℝ≥0) (ht : t ≤ H) :
    |X t - reflectedBrownianPath z₀ W hWc t| ≤ 2 * δ := by
  let x := restrictScalar H X hXc
  let z := restrictScalar H Z hZc
  let w := restrictScalar H W hWc
  let k := restrictScalar H (fun s ↦ K s - K 0) (hKc.sub continuous_const)
  have htime (s : HorizonTime (H : ℝ)) : s.val.toNNReal ≤ H :=
    Real.toNNReal_le_iff_le_coe.2 s.property.2
  have hdyn : ScalarDynamics H.coe_nonneg x z (fun _ ↦ 0) := by
    refine ⟨intervalIntegrable_const, ⟨k, ?_, ?_, ?_, ?_⟩, ?_⟩
    · simp [k, restrictScalar]
    · intro a b hab
      exact sub_le_sub_right
        (hKm ⟨bot_le, htime a⟩ ⟨bot_le, htime b⟩ (Real.toNNReal_le_toNNReal hab)) _
    · intro a b hab hpos
      have he := hKf a.val.toNNReal b.val.toNNReal (Real.toNNReal_le_toNNReal hab)
        (htime b) (fun s hs ↦ by
          let v : HorizonTime (H : ℝ) := ⟨s, s.coe_nonneg, hs.2.trans (htime b)⟩
          have hv : v ∈ Icc a b := by
            constructor
            · change a.val ≤ (s : ℝ)
              exact (Real.toNNReal_le_iff_le_coe).1 hs.1
            · change (s : ℝ) ≤ b.val
              exact (Real.le_toNNReal_iff_coe_le b.property.1).1 hs.2
          simpa [x, restrictScalar, v] using hpos v hv)
      change K a.val.toNNReal - K 0 = K b.val.toNNReal - K 0
      rw [he]
    · intro s
      simpa [x, z, k, restrictScalar, add_assoc] using hX _ (htime s)
    · intro s
      exact hXp _ (htime s)
  have hy := scalarOU_dynamics H.coe_nonneg 0 0 hz₀ w
  have hy' : ScalarDynamics H.coe_nonneg (scalarOU H.coe_nonneg 0 0 z₀ w) w
      (fun _ ↦ 0) := by simpa only [NNReal.coe_zero, zero_mul] using hy
  have h0 : scalarOU H.coe_nonneg 0 0 z₀ w ⟨0, le_rfl, H.coe_nonneg⟩ = z₀ :=
    scalarOU_initial H.coe_nonneg 0 0 hz₀ w
  let s : HorizonTime (H : ℝ) := ⟨t, t.coe_nonneg, ht⟩
  have hdr (u : HorizonTime (H : ℝ)) :
      |(z u - z ⟨0, le_rfl, H.coe_nonneg⟩) -
        (w u - w ⟨0, le_rfl, H.coe_nonneg⟩)| ≤ δ := by
    simpa [z, w, restrictScalar] using hdriver _ (htime u)
  have hf := scalar_dissipative_comparison H.coe_nonneg x _ z w (fun _ ↦ 0)
    (fun _ ↦ 0) hdyn hy' s hδ
    (by
      simp only [h0, x, restrictScalar, ContinuousMap.coe_mk, Real.toNNReal_zero]
      linarith [(abs_le.1 hinit).2])
    (fun u _ ↦ hdr u) (fun _ _ _ ↦ le_rfl)
  have hb := scalar_dissipative_comparison H.coe_nonneg _ x w z (fun _ ↦ 0)
    (fun _ ↦ 0) hy' hdyn s hδ
    (by
      simp only [h0]
      simp only [x, restrictScalar, ContinuousMap.coe_mk, Real.toNNReal_zero]
      linarith [(abs_le.1 hinit).1])
    (fun u _ ↦ by simpa only [abs_sub_comm] using hdr u) (fun _ _ _ ↦ le_rfl)
  rw [reflectedBrownianPath, globalScalar_on_horizon 0 0 hz₀ W hWc H t ht]
  have hx : x s = X t := by simp [x, s, restrictScalar]
  rw [hx] at hf hb
  exact abs_le.2 ⟨by linarith, hf⟩

end
end MindFormal.A699Shared
