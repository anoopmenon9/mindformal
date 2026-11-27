import MindFormal.Tools.A699Shared.HeldGeometry
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A699Shared
noncomputable section
open Set MeasureTheory
open scoped NNReal

theorem targetResponse_nonneg (ν : ℝ≥0) {d t : ℝ} (hd : 0 ≤ d) (ht : 0 ≤ t) :
    0 ≤ targetResponse ν d t := by
  apply mul_nonneg hd
  exact sub_nonneg.mpr (Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ν.coe_nonneg) ht))

theorem targetResponse_pos {ν : ℝ≥0} (hν : 0 < ν) {d t : ℝ} (hd : 0 < d) (ht : 0 < t) :
    0 < targetResponse ν d t := by
  apply mul_pos hd
  apply sub_pos.mpr
  apply Real.exp_lt_one_iff.mpr
  have hn : (0 : ℝ) < ν := hν
  exact mul_neg_of_neg_of_pos (neg_neg_of_pos hn) ht

/-- For any two strictly ordered targets, positive rate/horizon and
nonnegative subthreshold start, constructs one continuous zero-start
driver with a strict margin below the bar for the lower target and above
the bar at the deadline for the higher target. The reference trajectories
and their common driver are computed, including the activity floor. -/
theorem held_separating_control {H start α T S : ℝ} (hH : 0 < H)
    {ν : ℝ≥0} (hν : 0 < ν) (hs : 0 ≤ start) (ha : start < α) (hTS : T < S) :
    ∃ (v : C(HorizonTime H, ℝ)) (q : ℝ), 0 < q ∧
      v ⟨0, le_rfl, hH.le⟩ = 0 ∧
      (∀ t, scalarOU hH.le ν T start v t ≤ α - q) ∧
      α + q ≤ scalarOU hH.le ν S start v ⟨H, hH.le, le_rfl⟩ := by
  let d := S - T
  let R := targetResponse ν d H
  have hd : 0 < d := sub_pos.mpr hTS
  have hR : 0 < R := targetResponse_pos hν hd hH
  let q := min ((α - start) / 2) (R / 2)
  have hq : 0 < q := lt_min (by linarith) (by linarith)
  have hqa : q ≤ (α - start) / 2 := min_le_left _ _
  have hqR : q ≤ R / 2 := min_le_right _ _
  let c := (α - q - start) / H
  have hc : 0 ≤ c := div_nonneg (by linarith) hH.le
  let f : ℝ → ℝ := fun t ↦ start + c * t
  have hf : Continuous f := by fun_prop
  have hf0 : f 0 = start := by simp [f]
  have hfH : f H = α - q := by
    dsimp [f, c]
    field_simp
    ring
  have hfp (t : ℝ) (ht : t ∈ Icc 0 H) : 0 ≤ f t :=
    add_nonneg hs (mul_nonneg hc ht.1)
  have hfb (t : ℝ) (ht : t ∈ Icc 0 H) : f t ≤ α - q := by
    rw [← hfH]
    exact add_le_add_right (mul_le_mul_of_nonneg_left ht.2 hc) start
  let y : ℝ → ℝ := fun t ↦ f t + targetResponse ν d t
  have hy : Continuous y := hf.add (targetResponse_continuous ν d)
  have hyp (t : ℝ) (ht : t ∈ Icc 0 H) : 0 ≤ y t :=
    add_nonneg (hfp t ht) (targetResponse_nonneg ν hd.le ht.1)
  have hy0 : y 0 = start := by simp only [y, targetResponse_zero, add_zero, hf0]
  let v := trajectoryPath (H := H) (trajectoryDriver ν T f) (trajectoryDriver_continuous ν T hf)
  have hx : trajectoryPath f hf = scalarOU hH.le ν T start v :=
    held_scalar_eq hH.le ν T hs _ v (trajectory_dynamics hH.le ν T hf hfp) hf0
  have he : trajectoryDriver ν S y = trajectoryDriver ν T f := by
    have hSd : S = T + d := by dsimp [d]; ring
    rw [hSd]
    exact trajectoryDriver_targetResponse ν T d hf
  have hv : trajectoryPath (H := H) (trajectoryDriver ν S y)
      (trajectoryDriver_continuous ν S hy) = v := by
    ext t
    exact congrFun he t
  have hyd := trajectory_dynamics hH.le ν S hy hyp
  rw [hv] at hyd
  have hye : trajectoryPath y hy = scalarOU hH.le ν S start v :=
    held_scalar_eq hH.le ν S hs _ v hyd hy0
  refine ⟨v, q, hq, trajectoryDriver_zero ν T f, ?_, ?_⟩
  · intro t
    rw [← hx]
    exact hfb t t.property
  · rw [← hye]
    change α + q ≤ f H + R
    rw [hfH]
    linarith

end
end MindFormal.A699Shared
