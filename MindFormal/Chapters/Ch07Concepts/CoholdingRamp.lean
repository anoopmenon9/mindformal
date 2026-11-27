import MindFormal.Chapters.Ch07Concepts.RowSolutions
import MindFormal.Tools.StepConvolution
import MindFormal.Tools.ExponentialDose
set_option linter.style.header false

/-! CT1 C5. A ramp from the plain start, its carried D4 trace, and the
scalar quadrature for the complete unfed relation row. These constructions
are deterministic proposed paths, not a stochastic acquisition theorem. -/

namespace MindFormal.ConceptPreparation
noncomputable section
open Set MeasureTheory
open scoped BigOperators

/-- The actual time-varying scalar row quadrature, from zero. -/
def rowScalar (γ F : ℝ → ℝ) (t : ℝ) : ℝ :=
  Real.exp (-(∫ v in (0 : ℝ)..t, γ v)) *
    ∫ s in (0 : ℝ)..t, Real.exp (∫ v in (0 : ℝ)..s, γ v) * F s

theorem rowScalar_zero (γ F : ℝ → ℝ) : rowScalar γ F 0 = 0 := by
  simp [rowScalar]

/-- Continuity of each compact primitive follows directly from FTC. -/
theorem continuous_primitive {f : ℝ → ℝ} (hf : Continuous f) :
    Continuous (fun t ↦ ∫ s in (0 : ℝ)..t, f s) := by
  exact continuous_iff_continuousAt.mpr
    (fun t ↦ (hf.integral_hasStrictDerivAt 0 t).hasDerivAt.continuousAt)

theorem rowScalar_continuous {γ F : ℝ → ℝ} (hγ : Continuous γ) (hF : Continuous F) :
    Continuous (rowScalar γ F) := by
  exact (Real.continuous_exp.comp (continuous_primitive hγ).neg).mul
    (continuous_primitive ((Real.continuous_exp.comp (continuous_primitive hγ)).mul hF))

/-- C5 is proved to solve its moving-coefficient scalar equation; the
relation row is not assigned a terminal weight or a fitted path. -/
theorem rowScalar_hasDerivAt {γ F : ℝ → ℝ} (hγ : Continuous γ) (hF : Continuous F)
    (t : ℝ) : HasDerivAt (rowScalar γ F) (F t - γ t * rowScalar γ F t) t := by
  have hG := (hγ.integral_hasStrictDerivAt 0 t).hasDerivAt
  have hc := (Real.continuous_exp.comp (continuous_primitive hγ)).mul hF
  have hE := hc.integral_hasStrictDerivAt 0 t
  apply ((hG.neg.exp).mul hE.hasDerivAt).congr_deriv
  dsimp only [rowScalar, Pi.neg_apply, Pi.mul_apply, Function.comp_apply]
  have he : Real.exp (-(∫ v in (0 : ℝ)..t, γ v)) *
      Real.exp (∫ v in (0 : ℝ)..t, γ v) = 1 := by
    rw [← Real.exp_add]
    simp
  calc
    _ = -(γ t * (Real.exp (-(∫ v in (0 : ℝ)..t, γ v)) *
        ∫ s in (0 : ℝ)..t, Real.exp (∫ v in (0 : ℝ)..s, γ v) * F s)) +
        (Real.exp (-(∫ v in (0 : ℝ)..t, γ v)) *
          Real.exp (∫ v in (0 : ℝ)..t, γ v)) * F t := by ring
    _ = _ := by rw [he]; ring

/-- The quadrature is absolutely continuous on each declared finite
calendar. Both exponential propagation and forcing primitive are constructed. -/
theorem rowScalar_ac {γ F : ℝ → ℝ} (hγ : Continuous γ) (hF : Continuous F) (H : ℝ) :
    AbsolutelyContinuousOnInterval (rowScalar γ F) 0 H := by
  have hI : IntervalIntegrable
      (fun s ↦ Real.exp (∫ v in (0 : ℝ)..s, γ v) * F s) volume 0 H :=
    ((Real.continuous_exp.comp (continuous_primitive hγ)).mul hF).intervalIntegrable 0 H
  exact (doseRetention_ac (hγ.intervalIntegrable 0 H)).mul
    (hI.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc)

theorem rowScalar_nonneg {γ F : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hF : ∀ s ∈ Icc 0 t, 0 ≤ F s) : 0 ≤ rowScalar γ F t := by
  apply mul_nonneg (Real.exp_pos _).le
  exact intervalIntegral.integral_nonneg ht
    (fun s hs ↦ mul_nonneg (Real.exp_pos _).le (hF s hs))

theorem rowScalar_pos {γ F : ℝ → ℝ} (hγ : Continuous γ) (hF : Continuous F)
    {t : ℝ} (ht : 0 < t) (hp : ∀ s ∈ Ioo 0 t, 0 < F s) :
    0 < rowScalar γ F t := by
  apply mul_pos (Real.exp_pos _)
  exact intervalIntegral.intervalIntegral_pos_of_pos_on
    (((Real.continuous_exp.comp (continuous_primitive hγ)).mul hF).intervalIntegrable 0 t)
    (fun s hs ↦ mul_pos (Real.exp_pos _) (hp s hs)) ht

/-- The C5 integrand form, including the complete accumulated loss
between the source time and the terminal time. -/
theorem rowScalar_quadrature (γ F : ℝ → ℝ) (t : ℝ) :
    rowScalar γ F t = ∫ s in (0 : ℝ)..t,
      F s * Real.exp (-(∫ v in (0 : ℝ)..t, γ v) + ∫ v in (0 : ℝ)..s, γ v) := by
  rw [rowScalar, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro s hs
  dsimp only
  rw [Real.exp_add]
  ring

/-- Activity starts at zero and reaches the prescribed level continuously.
Negative-time values are used only to define ordinary real derivatives. -/
def ramp (t₀ t : ℝ) : ℝ := min (t / t₀) 1

theorem ramp_zero (t₀ : ℝ) : ramp t₀ 0 = 0 := by simp [ramp]

@[fun_prop] theorem ramp_continuous (t₀ : ℝ) : Continuous (ramp t₀) := by
  unfold ramp
  fun_prop

theorem ramp_bounds {t₀ t : ℝ} (ht₀ : 0 < t₀) (ht : 0 ≤ t) :
    0 ≤ ramp t₀ t ∧ ramp t₀ t ≤ 1 := by
  exact ⟨le_min (div_nonneg ht ht₀.le) zero_le_one, min_le_right _ _⟩

theorem ramp_pos {t₀ t : ℝ} (ht₀ : 0 < t₀) (ht : 0 < t) :
    0 < ramp t₀ t := lt_min (div_pos ht ht₀) zero_lt_one

theorem ramp_settled {t₀ t : ℝ} (ht₀ : 0 < t₀) (ht : t₀ ≤ t) :
    ramp t₀ t = 1 := by
  exact min_eq_right ((le_div_iff₀ ht₀).mpr (by simpa using ht))

theorem ramp_linear {t₀ t : ℝ} (ht₀ : 0 < t₀) (ht : t ≤ t₀) :
    ramp t₀ t = t / t₀ := by
  exact min_eq_left ((div_le_iff₀ ht₀).mpr (by simpa using ht))

theorem ramp_lipschitz (t₀ : ℝ) :
    LipschitzWith ‖t₀⁻¹‖₊ (ramp t₀) := by
  have h : LipschitzWith ‖t₀⁻¹‖₊ (fun t : ℝ ↦ t / t₀) := by
    apply lipschitzWith_iff_norm_sub_le.mpr
    intro x y
    rw [← sub_div, norm_div]
    simp only [coe_nnnorm, norm_inv, div_eq_mul_inv]
    exact le_of_eq (mul_comm _ _)
  exact h.min_const 1

theorem ramp_ac (t₀ H : ℝ) : AbsolutelyContinuousOnInterval (ramp t₀) 0 H :=
  (ramp_lipschitz t₀).lipschitzOnWith.absolutelyContinuousOnInterval

/-- D4 is carried from its actual zero trace, with no settling/reset axiom. -/
def rampTrace (lam t₀ : ℝ) : ℝ → ℝ :=
  rowScalar (fun _ ↦ lam) (fun t ↦ lam * ramp t₀ t)

theorem rampTrace_zero (lam t₀ : ℝ) : rampTrace lam t₀ 0 = 0 := rowScalar_zero _ _

@[fun_prop] theorem rampTrace_continuous (lam t₀ : ℝ) : Continuous (rampTrace lam t₀) :=
  rowScalar_continuous continuous_const (continuous_const.mul (ramp_continuous t₀))

theorem rampTrace_hasDerivAt (lam t₀ t : ℝ) :
    HasDerivAt (rampTrace lam t₀) (lam * (ramp t₀ t - rampTrace lam t₀ t)) t := by
  have hd := rowScalar_hasDerivAt (γ := fun _ ↦ lam) (F := fun t ↦ lam * ramp t₀ t)
    continuous_const (continuous_const.mul (ramp_continuous t₀)) t
  exact hd.congr_deriv (by dsimp only [rampTrace]; ring)

theorem rampTrace_ac (lam t₀ H : ℝ) :
    AbsolutelyContinuousOnInterval (rampTrace lam t₀) 0 H :=
  rowScalar_ac continuous_const (continuous_const.mul (ramp_continuous t₀)) H

theorem rampTrace_eq_expConv (lam t₀ t : ℝ) :
    rampTrace lam t₀ t = expConv lam 0 (ramp t₀) t := by
  simp only [rampTrace, rowScalar, intervalIntegral.integral_const, sub_zero,
    smul_eq_mul, expConv, zero_add]
  have hi : (∫ s in (0 : ℝ)..t, Real.exp (s * lam) * (lam * ramp t₀ s)) =
      lam * ∫ s in (0 : ℝ)..t, Real.exp (lam * s) * ramp t₀ s := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro s hs
    dsimp only
    rw [mul_comm s lam]
    ring
  rw [hi, show -(t * lam) = -lam * t by ring]

theorem rampTrace_bounds {lam t₀ t : ℝ} (hlam : 0 < lam) (ht₀ : 0 < t₀) (ht : 0 ≤ t) :
    0 ≤ rampTrace lam t₀ t ∧ rampTrace lam t₀ t ≤ 1 := by
  rw [rampTrace_eq_expConv]
  simpa only [max_eq_right zero_le_one] using
    expConv_bounds hlam ht (le_refl (0 : ℝ))
      ((ramp_continuous t₀).intervalIntegrable 0 t)
      (fun s hs ↦ (ramp_bounds ht₀ hs.1).1)
      (fun s hs ↦ (ramp_bounds ht₀ hs.1).2)

theorem rampTrace_pos {lam t₀ t : ℝ} (hlam : 0 < lam) (ht₀ : 0 < t₀) (ht : 0 < t) :
    0 < rampTrace lam t₀ t :=
  rowScalar_pos continuous_const (continuous_const.mul (ramp_continuous t₀)) ht
    (fun s hs ↦ mul_pos hlam (ramp_pos (t := s) ht₀ hs.1))

variable {N : ℕ}

/-- C5's exact receiver loss, including the prediction writer. -/
def rampLoss (m β lam t₀ : ℝ) (a : Fin N → ℝ) (i : Fin N) (t : ℝ) : ℝ :=
  m * ramp t₀ t * ((1 - β) * (∑ j, a j ^ 2) * rampTrace lam t₀ t + β * a i)

/-- C5's exact receiver forcing, including its zero or nonzero world drive. -/
def rampSource (m β lam t₀ : ℝ) (a U : Fin N → ℝ) (i : Fin N) (t : ℝ) : ℝ :=
  m * rampTrace lam t₀ t * ((1 - β) * U i + β * a i * ramp t₀ t)

/-- The complete relation row from the plain zero matrix. -/
def rampRow (m β lam t₀ : ℝ) (a U : Fin N → ℝ) (i : Fin N) (t : ℝ) : Fin N → ℝ :=
  fun j ↦ a j * rowScalar (rampLoss m β lam t₀ a i) (rampSource m β lam t₀ a U i) t

theorem rampLoss_continuous (m β lam t₀ : ℝ) (a : Fin N → ℝ) (i : Fin N) :
    Continuous (rampLoss m β lam t₀ a i) := by
  unfold rampLoss
  fun_prop

theorem rampSource_continuous (m β lam t₀ : ℝ) (a U : Fin N → ℝ) (i : Fin N) :
    Continuous (rampSource m β lam t₀ a U i) := by
  unfold rampSource
  fun_prop

theorem rampRow_zero (m β lam t₀ : ℝ) (a U : Fin N → ℝ) (i : Fin N) :
    rampRow m β lam t₀ a U i 0 = 0 := by
  ext j
  simp [rampRow, rowScalar_zero]

theorem rampRow_continuous (m β lam t₀ : ℝ) (a U : Fin N → ℝ) (i j : Fin N) :
    Continuous (fun t ↦ rampRow m β lam t₀ a U i t j) :=
  continuous_const.mul (rowScalar_continuous (rampLoss_continuous m β lam t₀ a i)
    (rampSource_continuous m β lam t₀ a U i))

theorem rampRow_ac (m β lam t₀ H : ℝ) (a U : Fin N → ℝ) (i j : Fin N) :
    AbsolutelyContinuousOnInterval (fun t ↦ rampRow m β lam t₀ a U i t j) 0 H := by
  exact (rowScalar_ac (rampLoss_continuous m β lam t₀ a i)
    (rampSource_continuous m β lam t₀ a U i) H).const_mul (a j)

/-- The complete prediction sum, with the diagonal and every other
coactive coordinate, is calculated before reducing the row equation. -/
theorem rampRow_prediction (m β lam t₀ : ℝ) (a U : Fin N → ℝ)
    (i : Fin N) (t : ℝ) :
    (∑ j, rampRow m β lam t₀ a U i t j * (a j * ramp t₀ t)) =
      rowScalar (rampLoss m β lam t₀ a i) (rampSource m β lam t₀ a U i) t *
        ramp t₀ t * ∑ j, a j ^ 2 := by
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  unfold rampRow
  ring

/-- Full II on C5, at every finite real time: prediction and binding
are both present, and no off-diagonal or signed coordinate is removed. -/
theorem rampRow_hasDerivAt (m β lam t₀ : ℝ) (a U : Fin N → ℝ)
    (i j : Fin N) (t : ℝ) :
    HasDerivAt (fun t ↦ rampRow m β lam t₀ a U i t j)
      (m * ((1 - β) * (a j * rampTrace lam t₀ t) *
          (U i - ∑ l, rampRow m β lam t₀ a U i t l * (a l * ramp t₀ t)) +
        β * (a i * ramp t₀ t) *
          (a j * rampTrace lam t₀ t - rampRow m β lam t₀ a U i t j))) t := by
  have hd := (rowScalar_hasDerivAt (rampLoss_continuous m β lam t₀ a i)
    (rampSource_continuous m β lam t₀ a U i) t).const_mul (a j)
  apply hd.congr_deriv
  rw [rampRow_prediction]
  dsimp only [rampRow, rampLoss, rampSource]
  ring

theorem rampSource_pos {m β lam t₀ : ℝ} {a U : Fin N → ℝ} {i : Fin N}
    (hm : 0 < m) (hβ : 0 < β) (hβ₁ : β < 1) (hlam : 0 < lam)
    (ht₀ : 0 < t₀) (hai : 0 < a i) (hUi : 0 ≤ U i) {t : ℝ} (ht : 0 < t) :
    0 < rampSource m β lam t₀ a U i t := by
  have hp : 0 < β * a i * ramp t₀ t :=
    mul_pos (mul_pos hβ hai) (ramp_pos ht₀ ht)
  have hu : 0 ≤ (1 - β) * U i := mul_nonneg (sub_pos.mpr hβ₁).le hUi
  exact mul_pos (mul_pos hm (rampTrace_pos hlam ht₀ ht)) (add_pos_of_nonneg_of_pos hu hp)

/-- From the zero incoming and outgoing bank, every bidirectional
coactive link becomes strictly positive after any positive ramp time.
This is the proposed complete-row fact; native errors and read margins
must still be charged before calling it an acquired whole. -/
theorem rampRow_pos {m β lam t₀ : ℝ} {a U : Fin N → ℝ} {i j : Fin N}
    (hm : 0 < m) (hβ : 0 < β) (hβ₁ : β < 1) (hlam : 0 < lam)
    (ht₀ : 0 < t₀) (hai : 0 < a i) (haj : 0 < a j) (hUi : 0 ≤ U i)
    {t : ℝ} (ht : 0 < t) : 0 < rampRow m β lam t₀ a U i t j := by
  apply mul_pos haj
  apply rowScalar_pos (rampLoss_continuous m β lam t₀ a i)
    (rampSource_continuous m β lam t₀ a U i) ht
  intro s hs
  exact rampSource_pos hm hβ hβ₁ hlam ht₀ hai hUi hs.1

end
end MindFormal.ConceptPreparation
