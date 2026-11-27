import MindFormal.Tools.ExponentialDose
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.SpecificCodomains.WithLp
set_option linter.style.header false

namespace MindFormal
noncomputable section
open Set MeasureTheory
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The norm of forcing charged with the realized propagation weight. -/
def forcingBill (μ : ℝ → ℝ) (F : ℝ → V) (t : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..t, doseKernel μ t s * ‖F s‖

omit [NormedSpace ℝ V] in
theorem forcingBill_nonneg (μ : ℝ → ℝ) (F : ℝ → V) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ forcingBill μ F t :=
  intervalIntegral.integral_nonneg ht fun s _ ↦
    mul_nonneg (doseKernel_pos μ t s).le (norm_nonneg _)

/-- PV20.1.3's sharp by-parts noise bound, for a vector in any normed
space. The only noise hold is a pathwise supremum bound; the dose can depend
on the entire noise path. -/
theorem damped_noise_bound {μ : ℝ → ℝ} {ξ : ℝ → V} {t b : ℝ} (ht : 0 ≤ t)
    (hμ : IntervalIntegrable μ volume 0 t) (hμ0 : ∀ s ∈ Icc 0 t, 0 ≤ μ s)
    (hξ : ContinuousOn ξ (Icc 0 t)) (hb : ∀ s ∈ Icc 0 t, ‖ξ s‖ ≤ b) :
    ‖ξ t - ∫ s in (0 : ℝ)..t, (doseKernel μ t s * μ s) • ξ s‖ ≤
      (2 - doseRetention μ t) * b := by
  have hi := (doseKernel_loss_integrable hμ).smul_continuousOn
    (by simpa only [uIcc_of_le ht] using hξ)
  have him := (doseKernel_loss_integrable hμ).mul_const b
  have hI : ‖∫ s in (0 : ℝ)..t, (doseKernel μ t s * μ s) • ξ s‖ ≤
      (1 - doseRetention μ t) * b := by
    calc
      _ ≤ ∫ s in (0 : ℝ)..t, ‖(doseKernel μ t s * μ s) • ξ s‖ :=
        intervalIntegral.norm_integral_le_integral_norm ht
      _ ≤ ∫ s in (0 : ℝ)..t, (doseKernel μ t s * μ s) * b := by
        apply intervalIntegral.integral_mono_on ht hi.norm him
        intro s hs
        have hn := mul_nonneg (doseKernel_pos μ t s).le (hμ0 s hs)
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hn]
        exact mul_le_mul_of_nonneg_left (hb s hs) hn
      _ = _ := by rw [intervalIntegral.integral_mul_const, doseKernel_loss_mass hμ]
  calc
    _ ≤ ‖ξ t‖ + ‖∫ s in (0 : ℝ)..t, (doseKernel μ t s * μ s) • ξ s‖ := norm_sub_le _ _
    _ ≤ b + (1 - doseRetention μ t) * b := add_le_add (hb t ⟨ht,le_rfl⟩) hI
    _ = _ := by ring

/-- PV20.1.3, the vector bound for a proved variation identity. The run
adapter supplies that identity; loss is nonnegative and integrable, and the
continuous cumulative noise is bounded on the interval. -/
theorem damped_vector_bound {μ : ℝ → ℝ} {F ξ : ℝ → V} {u u0 : V} {t b : ℝ}
    (ht : 0 ≤ t) (hμ : IntervalIntegrable μ volume 0 t)
    (hμ0 : ∀ s ∈ Icc 0 t, 0 ≤ μ s)
    (hξ : ContinuousOn ξ (Icc 0 t)) (hb : ∀ s ∈ Icc 0 t, ‖ξ s‖ ≤ b)
    (heq : u = doseRetention μ t • u0 + (∫ s in (0 : ℝ)..t, doseKernel μ t s • F s) +
      (ξ t - ∫ s in (0 : ℝ)..t, (doseKernel μ t s * μ s) • ξ s)) :
    ‖u‖ ≤ doseRetention μ t * ‖u0‖ + forcingBill μ F t + 2 * b := by
  have hN := damped_noise_bound ht hμ hμ0 hξ hb
  have hI : ‖∫ s in (0 : ℝ)..t, doseKernel μ t s • F s‖ ≤ forcingBill μ F t := by
    simpa only [forcingBill, norm_smul, Real.norm_eq_abs,
      abs_of_pos (doseKernel_pos μ t _)] using
      (intervalIntegral.norm_integral_le_integral_norm (f := fun s ↦ doseKernel μ t s • F s) ht)
  have hb0 : 0 ≤ b := (norm_nonneg (ξ 0)).trans (hb 0 ⟨le_rfl,ht⟩)
  have hr : 0 < doseRetention μ t := Real.exp_pos _
  rw [heq]
  calc
    _ ≤ ‖doseRetention μ t • u0‖ + ‖∫ s in (0 : ℝ)..t, doseKernel μ t s • F s‖ +
        ‖ξ t - ∫ s in (0 : ℝ)..t, (doseKernel μ t s * μ s) • ξ s‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ doseRetention μ t * ‖u0‖ + forcingBill μ F t +
        (2 - doseRetention μ t) * b := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr]
      exact add_le_add (add_le_add le_rfl hI) hN
    _ ≤ _ := by nlinarith [mul_nonneg hr.le hb0]

omit [NormedSpace ℝ V] in
/-- PV20.1.4's forcing bill: forcing at most loss times a constant has
bill at most that constant times one minus the retained fraction. -/
theorem forcingBill_le_loss {μ : ℝ → ℝ} {F : ℝ → V} {t ℓ : ℝ} (ht : 0 ≤ t)
    (hμ : IntervalIntegrable μ volume 0 t) (hF : IntervalIntegrable F volume 0 t)
    (hf : ∀ s ∈ Icc 0 t, ‖F s‖ ≤ μ s * ℓ) :
    forcingBill μ F t ≤ ℓ * (1 - doseRetention μ t) := by
  calc
    _ ≤ ∫ s in (0 : ℝ)..t, (doseKernel μ t s * μ s) * ℓ := by
      apply intervalIntegral.integral_mono_on ht
        (hF.norm.continuousOn_mul (doseKernel_continuousOn hμ))
        ((doseKernel_loss_integrable hμ).mul_const ℓ)
      intro s hs
      simpa only [mul_assoc] using
        mul_le_mul_of_nonneg_left (hf s hs) (doseKernel_pos μ t s).le
    _ = _ := by rw [intervalIntegral.integral_mul_const, doseKernel_loss_mass hμ, mul_comm]

omit [NormedSpace ℝ V] in
/-- PV20.1.6's necessary dose, including the positive-part convention. -/
theorem forcingBill_necessary {μ : ℝ → ℝ} {F : ℝ → V} {t need retained b actual : ℝ}
    (ht : 0 ≤ t) (hneed : need ≤ actual)
    (hbound : actual ≤ retained + forcingBill μ F t + 2 * b) :
    max 0 (need - retained - 2 * b) ≤ forcingBill μ F t :=
  max_le (forcingBill_nonneg μ F ht) (by linarith)

omit [NormedAddCommGroup V] [NormedSpace ℝ V] in
/-- Finite Euclidean integrability follows from coordinate integrability. -/
theorem intervalIntegrable_euclidean {D : Type*} [Fintype D] {f : ℝ → D → ℝ} {a b : ℝ}
    (hf : ∀ d, IntervalIntegrable (fun s ↦ f s d) volume a b) :
    IntervalIntegrable (fun s ↦ WithLp.toLp 2 (f s)) volume a b := by
  let L := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : D ↦ ℝ)).symm.toContinuousLinearMap
  exact ⟨L.integrable_comp (Integrable.of_eval fun d ↦ (hf d).1),
    L.integrable_comp (Integrable.of_eval fun d ↦ (hf d).2)⟩

omit [NormedAddCommGroup V] [NormedSpace ℝ V] in
/-- Every subspace has an orthonormal coordinate representation of its
orthogonal projection, with exactly the same Euclidean norm. This also covers
the zero-dimensional complement. -/
theorem orthogonal_projection_coordinates {C D : Type*} [Fintype C] [Fintype D]
    (S : Submodule ℝ (EuclideanSpace ℝ C))
    (b : OrthonormalBasis D ℝ Sᗮ) (z : EuclideanSpace ℝ C) :
    ‖WithLp.toLp 2 (fun d ↦ ∑ j, (b d).val j * z j)‖ = ‖Sᗮ.orthogonalProjectionOnto z‖ := by
  have he : WithLp.toLp 2 (fun d ↦ ∑ j, (b d).val j * z j) =
      b.repr (Sᗮ.orthogonalProjectionOnto z) := by
    ext d
    rw [OrthonormalBasis.repr_apply_apply,
      Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left]
    simp [PiLp.inner_apply, RCLike.inner_apply, mul_comm]
  rw [he, b.repr.norm_map]

omit [NormedAddCommGroup V] [NormedSpace ℝ V] in
/-- The coordinate representation is available for every subspace. -/
theorem orthogonal_projection_coordinates_exists {C : Type*} [Fintype C]
    (S : Submodule ℝ (EuclideanSpace ℝ C)) :
    ∃ b : OrthonormalBasis (Fin (Module.finrank ℝ Sᗮ)) ℝ Sᗮ,
      ∀ z : EuclideanSpace ℝ C,
        ‖WithLp.toLp 2 (fun d ↦ ∑ j, (b d).val j * z j)‖ =
          ‖Sᗮ.orthogonalProjectionOnto z‖ :=
  ⟨stdOrthonormalBasis ℝ Sᗮ, orthogonal_projection_coordinates S _⟩

omit [NormedAddCommGroup V] [NormedSpace ℝ V] in
/-- Coordinate allowances give their Euclidean, rather than rowwise-sum, allowance. -/
theorem euclidean_norm_le_allowances {D : Type*} [Fintype D]
    (z : EuclideanSpace ℝ D) (b : D → ℝ) (hb : ∀ d, |z d| ≤ b d) :
    ‖z‖ ≤ Real.sqrt (∑ d, b d ^ 2) := by
  rw [EuclideanSpace.norm_eq]
  apply Real.sqrt_le_sqrt
  apply Finset.sum_le_sum
  intro d _
  rw [Real.norm_eq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (hb d) 2

/-- Time actually spent at or above a fixed awareness bar, including
interrupted visits and the equality case. -/
def awarenessResidence (x : ℝ → ℝ) (α t : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..t, {s | α ≤ x s}.indicator (fun _ ↦ (1 : ℝ)) s

theorem residence_integrable {x : ℝ → ℝ} (hx : Continuous x) (α t : ℝ) :
    IntervalIntegrable ({s | α ≤ x s}.indicator (fun _ ↦ (1 : ℝ))) volume 0 t := by
  have hm : MeasurableSet {s | α ≤ x s} := isClosed_le continuous_const hx |>.measurableSet
  exact ⟨(intervalIntegrable_const :
    IntervalIntegrable (fun _ : ℝ ↦ (1 : ℝ)) volume 0 t).1.indicator hm,
    (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ ↦ (1 : ℝ)) volume 0 t).2.indicator hm⟩

theorem awarenessResidence_nonneg (x : ℝ → ℝ) (α : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ awarenessResidence x α t := by
  apply intervalIntegral.integral_nonneg ht
  intro s _
  exact Set.indicator_nonneg (fun _ _ ↦ zero_le_one) s

/-- The activity-weighted loss dominates the clock of actual residence. -/
theorem residence_dose_lower {μ x : ℝ → ℝ} {α c t : ℝ} (ht : 0 ≤ t)
    (hμ : IntervalIntegrable μ volume 0 t) (hx : Continuous x)
    (hμ0 : ∀ s ∈ Icc 0 t, 0 ≤ μ s)
    (hbar : ∀ s ∈ Icc 0 t, α ≤ x s → c ≤ μ s) :
    c * awarenessResidence x α t ≤ ∫ s in (0 : ℝ)..t, μ s := by
  classical
  rw [awarenessResidence, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_mono_on ht ((residence_integrable hx α t).const_mul c) hμ
  intro s hs
  by_cases h : α ≤ x s
  · simpa [Set.indicator, h] using hbar s hs h
  · simpa [Set.indicator, h] using hμ0 s hs

/-- Inverting the retained-contrast ceiling, with a positive initial
contrast and a strictly positive gap above the additive bills. -/
theorem retention_survival {c o initial need bills actual : ℝ} (hc : 0 < c)
    (hi : 0 < initial) (hg : bills < need) (hn : need ≤ actual)
    (hb : actual ≤ Real.exp (-c * o) * initial + bills) :
    o ≤ Real.log (initial / (need - bills)) / c := by
  have hgap : 0 < need - bills := sub_pos.mpr hg
  have hmul : (need - bills) * Real.exp (c * o) ≤ initial := by
    have h := mul_le_mul_of_nonneg_right (show need - bills ≤ Real.exp (-c * o) * initial by
      linarith) (Real.exp_pos (c * o)).le
    have he : Real.exp (-c * o) * Real.exp (c * o) = 1 := by
      rw [← Real.exp_add, show -c * o + c * o = 0 by ring, Real.exp_zero]
    calc
      _ ≤ (Real.exp (-c * o) * initial) * Real.exp (c * o) := h
      _ = initial := by calc
        _ = (Real.exp (-c * o) * Real.exp (c * o)) * initial := by ring
        _ = initial := by rw [he, one_mul]
  have he : Real.exp (c * o) ≤ initial / (need - bills) :=
    (le_div_iff₀ hgap).mpr (by simpa only [mul_comm] using hmul)
  have hl := (Real.le_log_iff_exp_le (div_pos hi hgap)).mpr he
  exact (le_div_iff₀ hc).mpr (by nlinarith)

/-- A negative logarithmic residence ceiling precludes survival even at
zero residence. The statement includes its nonnegative residence premise. -/
theorem retention_negative_log {c o initial need bills actual : ℝ} (hc : 0 < c)
    (ho : 0 ≤ o) (hi : 0 < initial) (hg : bills < need)
    (hlog : Real.log (initial / (need - bills)) < 0)
    (hb : actual ≤ Real.exp (-c * o) * initial + bills) : actual < need := by
  by_contra hn
  have h := retention_survival hc hi hg (le_of_not_gt hn) hb
  exact (not_lt_of_ge ho) (h.trans_lt (div_neg_of_neg_of_pos hlog hc))

/-- Zero initial contrast is handled without a logarithm. -/
theorem retention_zero_initial {c o need bills actual : ℝ} (hg : bills < need)
    (hb : actual ≤ Real.exp (-c * o) * 0 + bills) : actual < need := by
  simp only [mul_zero, zero_add] at hb
  exact hb.trans_lt hg

end
end MindFormal
