import MindFormal.Tools.A699Shared.ScalarRemoval
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

/-! G21, deterministic floor-equation algebra for removing a drift until
the first hit: driver shift, positive rescaling, and the first-hit
equivalence of a path whose forcing is nonpositive and vanishes below the
level with the driftless reflection of the same driver. -/

namespace MindFormal.A735HeldSurvival
noncomputable section
open Set MeasureTheory MindFormal.A699Shared
open scoped NNReal

variable {H : ℝ} {hH : 0 ≤ H}

/-- Moving part of the forcing into the driver keeps the same path and regulator. -/
theorem scalarDynamics_driver_shift {x w v : C(HorizonTime H, ℝ)} {f g : ℝ → ℝ}
    (hx : ScalarDynamics hH x w f) (hg : IntervalIntegrable g volume 0 H)
    (hv : ∀ t, v t - v ⟨0, le_rfl, hH⟩ =
      w t - w ⟨0, le_rfl, hH⟩ + ∫ s in (0 : ℝ)..(t : ℝ), (f s - g s)) :
    ScalarDynamics hH x v g := by
  obtain ⟨k, hk0, hkm, hkf, hke⟩ := hx.regulator
  refine ⟨hg, ⟨k, hk0, hkm, hkf, fun t ↦ ?_⟩, hx.nonnegative⟩
  have hsub : uIcc (0 : ℝ) (t : ℝ) ⊆ uIcc 0 H := by
    simpa only [uIcc_of_le hH, uIcc_of_le t.property.1] using
      Icc_subset_Icc le_rfl t.property.2
  have hvt := hv t
  rw [intervalIntegral.integral_sub (hx.integrable.mono_set hsub) (hg.mono_set hsub)] at hvt
  have he := hke t
  linarith

/-- A positive rescaling of a floor solution solves the rescaled equation. -/
theorem scalarDynamics_smul {x w : C(HorizonTime H, ℝ)} {f : ℝ → ℝ}
    (hx : ScalarDynamics hH x w f) {a : ℝ} (ha : 0 < a) :
    ScalarDynamics hH (a • x) (a • w) (fun s ↦ a * f s) := by
  obtain ⟨k, hk0, hkm, hkf, hke⟩ := hx.regulator
  refine ⟨hx.integrable.const_mul a, ⟨a • k, ?_, ?_, ?_, ?_⟩, ?_⟩
  · simp [hk0]
  · intro s t hst
    simp only [ContinuousMap.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (hkm hst) ha.le
  · intro s t hst hp
    simp only [ContinuousMap.smul_apply, smul_eq_mul]
    rw [hkf s t hst fun u hu ↦ ?_]
    have := hp u hu
    simp only [ContinuousMap.smul_apply, smul_eq_mul] at this
    exact pos_of_mul_pos_right this ha.le
  · intro t
    simp only [ContinuousMap.smul_apply, smul_eq_mul]
    rw [intervalIntegral.integral_const_mul, hke t]
    ring
  · intro t
    simp only [ContinuousMap.smul_apply, smul_eq_mul]
    exact mul_nonneg ha.le (hx.nonnegative t)

/-- First-hit equivalence: a floor solution whose forcing is nonpositive and
vanishes at or below level `L` reaches `L` by any time exactly when the
driftless reflection of the same driver does. -/
theorem hit_equiv_of_forcing {x v : C(HorizonTime H, ℝ)} {f : ℝ → ℝ} {L : ℝ}
    (hx : ScalarDynamics hH x v f) (hx0 : x ⟨0, le_rfl, hH⟩ = 0)
    (hneg : ∀ s : HorizonTime H, f s ≤ 0)
    (hzero : ∀ s : HorizonTime H, x s ≤ L → f s = 0) (T : HorizonTime H) :
    (∃ t ≤ T, L ≤ x t) ↔ (∃ t ≤ T, L ≤ scalarOU hH 0 0 0 v t) := by
  let y := scalarOU hH 0 0 0 v
  have hy := scalarOU_dynamics hH 0 0 (le_refl 0) v
  have hy0 : y ⟨0, le_rfl, hH⟩ = 0 := scalarOU_initial hH 0 0 (le_refl 0) v
  have hle : ∀ t, x t ≤ y t := fun t ↦
    scalar_same_innovation_order hH x y v f _ hx hy t (by rw [hx0, hy0])
      (fun s _ _ ↦ by simp only [NNReal.coe_zero, zero_mul]; exact hneg s)
  have hge : ∀ t, (∀ s ≤ t, x s ≤ L) → y t ≤ x t := fun t hb ↦
    scalar_same_innovation_order hH y x v _ f hy hx t (by rw [hx0, hy0])
      (fun s hs _ ↦ by rw [hzero s (hb s hs)]; simp)
  constructor
  · rintro ⟨t, ht, hL⟩
    exact ⟨t, ht, hL.trans (hle t)⟩
  · rintro ⟨t, ht, hL⟩
    by_contra hn
    push Not at hn
    have hb : ∀ s ≤ t, x s ≤ L := fun s hs ↦ (hn s (hs.trans ht)).le
    have := hge t hb
    linarith [hn t ht]

end
end MindFormal.A735HeldSurvival
