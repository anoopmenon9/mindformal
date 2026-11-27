import MindFormal.Tools.CalibrationTransfer.LinearTube
set_option linter.style.header false

namespace MindFormal.CalibrationTransfer
noncomputable section
open Set MeasureTheory
open scoped BigOperators

/-- Changing a drift outside the actual horizon changes neither equation
nor integrability. The linear target is recovered from the actual writer. -/
theorem NormalDynamics.linearize_exists {H ν : ℝ} {hH : 0 ≤ H} {lo hi : Option ℝ}
    {x w : C(HorizonTime H, ℝ)} {f : ℝ → ℝ}
    (hx : NormalDynamics hH lo hi x w f) (T : ℝ → ℝ)
    (he : ∀ s : HorizonTime H, f s = ν * (T s - x s)) :
    Nonempty (NormalDynamics hH lo hi x w (fun s ↦ ν * (T s - x.IccExtend hH s))) := by
  have hh : EqOn f (fun s ↦ ν * (T s - x.IccExtend hH s)) (uIcc 0 H) := by
    rw [uIcc_of_le hH]
    intro s hs
    simpa only [ContinuousMap.coe_IccExtend, Set.IccExtend_of_mem hH x hs] using he ⟨s, hs⟩
  refine ⟨⟨hx.lower, hx.upper, hx.lower_mono, hx.upper_mono, hx.lower_bound,
    hx.upper_bound, hx.lower_absent, hx.upper_absent, hx.lower_flat, hx.upper_flat,
    hx.integrable.congr (hh.mono uIoc_subset_uIcc), ?_⟩⟩
  intro t
  have hI : (∫ s in (0 : ℝ)..(t : ℝ), f s) =
      ∫ s in (0 : ℝ)..(t : ℝ), ν * (T s - x.IccExtend hH s) := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le t.property.1]
    exact hh.mono (by
      rw [uIcc_of_le hH]
      exact Icc_subset_Icc le_rfl t.property.2)
  rw [hx.equation, hI]

/-- The linearized equation has the identical native normal pushes. -/
noncomputable def NormalDynamics.linearize {H ν : ℝ} {hH : 0 ≤ H} {lo hi : Option ℝ}
    {x w : C(HorizonTime H, ℝ)} {f : ℝ → ℝ}
    (hx : NormalDynamics hH lo hi x w f) (T : ℝ → ℝ)
    (he : ∀ s : HorizonTime H, f s = ν * (T s - x s)) :
    NormalDynamics hH lo hi x w (fun s ↦ ν * (T s - x.IccExtend hH s)) :=
  Classical.choice (hx.linearize_exists T he)

theorem NormalDynamics.target_integrable {H ν : ℝ} {hH : 0 ≤ H} {lo hi : Option ℝ}
    {x w : C(HorizonTime H, ℝ)} {f : ℝ → ℝ}
    (hx : NormalDynamics hH lo hi x w f) (hν : ν ≠ 0) (T : ℝ → ℝ)
    (he : ∀ s : HorizonTime H, f s = ν * (T s - x s)) :
    IntervalIntegrable T volume 0 H := by
  have hi := (hx.integrable.const_mul ν⁻¹).add
    ((x.IccExtend hH).continuous.intervalIntegrable 0 H)
  apply hi.congr
  rw [uIoc_of_le hH]
  intro s hs
  have hs' : s ∈ Icc 0 H := ⟨hs.1.le, hs.2⟩
  have hh := he ⟨s, hs'⟩
  simp only [ContinuousMap.coe_IccExtend, Set.IccExtend_of_mem hH x hs']
  dsimp only at hh
  rw [hh]
  field_simp
  ring

/-- The partitioned, discounted full target bill, including entering error. -/
def transferBill (ν d0 : ℝ) (cut : ℕ → ℝ) (d : ℕ → ℝ) (K : ℕ) (t : ℝ) : ℝ :=
  Real.exp (-ν * t) * d0 + ∑ k ∈ Finset.range K,
    comparisonWeight ν t (cut k) (cut (k + 1)) * d k

/-- Same-domain reflected comparison, at every time. Cell allowances are
coefficient consequences; a successful comparison is not an input. -/
theorem partition_tube {H ν b d0 : ℝ} (hH : 0 ≤ H) (hν : 0 < ν)
    (lo hi : Option ℝ) (x y w : C(HorizonTime H, ℝ)) (T Tb : ℝ → ℝ)
    (hx : NormalDynamics hH lo hi x w
      (fun s ↦ ν * (T s - x.IccExtend hH s)))
    (hy : NormalDynamics hH lo hi y 0
      (fun s ↦ ν * (Tb s - y.IccExtend hH s)))
    (hT : IntervalIntegrable T volume 0 H) (hTb : IntervalIntegrable Tb volume 0 H)
    (hb : 0 ≤ b) (hd0 : 0 ≤ d0)
    (hstart : |x ⟨0, le_rfl, hH⟩ - y ⟨0, le_rfl, hH⟩| ≤ d0)
    (cut : ℕ → ℝ) (K : ℕ) (ha : Monotone cut) (ha0 : cut 0 = 0) (haK : cut K = H)
    (d : ℕ → ℝ)
    (he : ∀ k < K, ∀ s ∈ Ioo (cut k) (cut (k + 1)), |T s - Tb s| ≤ d k)
    (t : HorizonTime H) (hw : ∀ s, s ≤ t → |w s - w ⟨0, le_rfl, hH⟩| ≤ b) :
    |x t - y t| ≤ transferBill ν d0 cut d K t + 4 * b := by
  have htube := linear_tube hH hν lo hi x y w T Tb hx hy hT hTb hb hd0 hstart t hw
  have hconv := piecewiseComparison_error (x0 := d0) (xb0 := 0) (d0 := d0) hν t.property
    cut K ha ha0 haK (fun _ ↦ 0) d (hT.sub hTb).abs
    (by simpa only [sub_zero, abs_of_nonneg hd0] using (le_rfl : d0 ≤ d0)) (by
      intro k hk s hs
      simpa only [sub_zero, abs_abs] using he k hk s hs)
  simp only [piecewiseComparison, mul_zero, Finset.sum_const_zero, add_zero, sub_zero] at hconv
  have hupper := (le_abs_self _).trans hconv
  change expConv ν d0 (fun s ↦ |T s - Tb s|) t ≤ transferBill ν d0 cut d K t at hupper
  linarith only [htube, hupper, hb]

/-- The deterministic boundary discrepancy is retained when displaying an
unreflected reference. It is independent of the original noise. -/
theorem add_boundary {x y z E : ℝ} (h : |x - y| ≤ E) :
    |x - z| ≤ E + |y - z| :=
  (abs_sub_le x y z).trans (add_le_add h le_rfl)

/-- Fixed-unit read error, two-sided calibration interval and signed
margins. The thin-margin case makes no direction assertion. -/
theorem read_transfer {x r p E χ : ℝ} (hχ : 0 < χ) (h : |x - r| ≤ E) :
    |x / χ - r / χ| ≤ E / χ ∧
      max (|r / χ - p| - E / χ) 0 ≤ |x / χ - p| ∧
      |x / χ - p| ≤ |r / χ - p| + E / χ ∧
      (E / χ < r / χ - p → p < x / χ) ∧
      (E / χ < p - r / χ → x / χ < p) := by
  have hd : |x / χ - r / χ| ≤ E / χ := by
    rw [← sub_div, abs_div, abs_of_pos hχ]
    exact div_le_div_of_nonneg_right h hχ.le
  have ht := abs_sub_le (x / χ) (r / χ) p
  have hr := abs_sub_le (r / χ) (x / χ) p
  rw [abs_sub_comm (r / χ) (x / χ)] at hr
  refine ⟨hd, max_le (by linarith only [hr, hd]) (abs_nonneg _),
    by linarith only [ht, hd], ?_, ?_⟩
  · intro hm
    linarith only [(abs_le.mp hd).1, hm]
  · intro hm
    linarith only [(abs_le.mp hd).2, hm]


end
end MindFormal.CalibrationTransfer
