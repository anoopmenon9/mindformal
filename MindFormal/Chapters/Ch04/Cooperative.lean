import MindFormal.Chapters.Ch04.LearningWindows
import MindFormal.Equations.Growth
set_option linter.style.header false
set_option linter.style.whitespace false

/-!
04.24 (P4)–(P5) and 04.33 (TC2): the two-coordinate cooperative comparison in its exact
matrix-exponential form. The comparison matrix H=[[-μ₁,γ₁],[γ₂,-μ₂]] has positive off-diagonal
entries, so e^{Hτ} is entrywise nonnegative; for paths in integral form whose integrands satisfy
the lower drift inequalities with base costs ε, (X,U)(t)≥e^{Ht}(X,U)(0)-∫₀^t e^{Hτ}ε dτ. The
activity coordinate of a continuing reference is shown to be in integral form, so the comparison
applies to the reference's examined activity and cue link.
-/

namespace MindFormal
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators

section Matrix

/-- 04.24 (P4a): the comparison matrix's discriminant √((μ₁-μ₂)²+4γ₁γ₂). -/
def coopDisc (μ₁ μ₂ γ₁ γ₂ : ℝ) : ℝ := Real.sqrt ((μ₁ - μ₂) ^ 2 + 4 * γ₁ * γ₂)

/-- 04.24 (P4a): the comparison matrix's smaller eigenvalue. -/
def coopMinus (μ₁ μ₂ γ₁ γ₂ : ℝ) : ℝ := (-(μ₁ + μ₂) - coopDisc μ₁ μ₂ γ₁ γ₂) / 2

/-- 04.24 (P4a): entry (1,1) of e^{Hτ}. -/
def coopExp11 (μ₁ μ₂ γ₁ γ₂ τ : ℝ) : ℝ :=
  ((growthRate μ₁ μ₂ γ₁ γ₂ + μ₂) * Real.exp (growthRate μ₁ μ₂ γ₁ γ₂ * τ) -
    (coopMinus μ₁ μ₂ γ₁ γ₂ + μ₂) * Real.exp (coopMinus μ₁ μ₂ γ₁ γ₂ * τ)) / coopDisc μ₁ μ₂ γ₁ γ₂

/-- 04.24 (P4a): entry (1,2) of e^{Hτ}. -/
def coopExp12 (μ₁ μ₂ γ₁ γ₂ τ : ℝ) : ℝ :=
  (γ₁ * Real.exp (growthRate μ₁ μ₂ γ₁ γ₂ * τ) -
    γ₁ * Real.exp (coopMinus μ₁ μ₂ γ₁ γ₂ * τ)) / coopDisc μ₁ μ₂ γ₁ γ₂

/-- 04.24 (P4a): entry (2,1) of e^{Hτ}. -/
def coopExp21 (μ₁ μ₂ γ₁ γ₂ τ : ℝ) : ℝ :=
  (γ₂ * Real.exp (growthRate μ₁ μ₂ γ₁ γ₂ * τ) -
    γ₂ * Real.exp (coopMinus μ₁ μ₂ γ₁ γ₂ * τ)) / coopDisc μ₁ μ₂ γ₁ γ₂

/-- 04.24 (P4a): entry (2,2) of e^{Hτ}. -/
def coopExp22 (μ₁ μ₂ γ₁ γ₂ τ : ℝ) : ℝ :=
  ((growthRate μ₁ μ₂ γ₁ γ₂ + μ₁) * Real.exp (growthRate μ₁ μ₂ γ₁ γ₂ * τ) -
    (coopMinus μ₁ μ₂ γ₁ γ₂ + μ₁) * Real.exp (coopMinus μ₁ μ₂ γ₁ γ₂ * τ)) / coopDisc μ₁ μ₂ γ₁ γ₂

variable {μ₁ μ₂ γ₁ γ₂ : ℝ}

/-- 04.24 (P4a): the eigenvalue facts: Δ>0, λ₊+λ₋=-(μ₁+μ₂), λ₊-λ₋=Δ, both roots of
(μ₁+λ)(μ₂+λ)=γ₁γ₂, and λ₊+μ₂, λ₊+μ₁ ≥ 0 ≥ λ₋+μ₂, λ₋+μ₁. -/
theorem coop_roots (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂) :
    0 < coopDisc μ₁ μ₂ γ₁ γ₂ ∧
    growthRate μ₁ μ₂ γ₁ γ₂ - coopMinus μ₁ μ₂ γ₁ γ₂ = coopDisc μ₁ μ₂ γ₁ γ₂ ∧
    (μ₁ + growthRate μ₁ μ₂ γ₁ γ₂) * (μ₂ + growthRate μ₁ μ₂ γ₁ γ₂) = γ₁ * γ₂ ∧
    (μ₁ + coopMinus μ₁ μ₂ γ₁ γ₂) * (μ₂ + coopMinus μ₁ μ₂ γ₁ γ₂) = γ₁ * γ₂ ∧
    0 ≤ growthRate μ₁ μ₂ γ₁ γ₂ + μ₂ ∧ 0 ≤ growthRate μ₁ μ₂ γ₁ γ₂ + μ₁ ∧
    coopMinus μ₁ μ₂ γ₁ γ₂ + μ₂ ≤ 0 ∧ coopMinus μ₁ μ₂ γ₁ γ₂ + μ₁ ≤ 0 := by
  have hd : 0 ≤ (μ₁ - μ₂) ^ 2 + 4 * γ₁ * γ₂ := by positivity
  have hsq := Real.sq_sqrt hd
  have hpos : 0 < (μ₁ - μ₂) ^ 2 + 4 * γ₁ * γ₂ := by positivity
  have hΔ : 0 < coopDisc μ₁ μ₂ γ₁ γ₂ := Real.sqrt_pos.mpr hpos
  have habs : |μ₁ - μ₂| ≤ coopDisc μ₁ μ₂ γ₁ γ₂ := by
    unfold coopDisc
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by nlinarith)
  have h1 := le_abs_self (μ₁ - μ₂)
  have h2 := neg_abs_le (μ₁ - μ₂)
  unfold coopMinus growthRate
  unfold coopDisc at hΔ habs ⊢
  set D := Real.sqrt ((μ₁ - μ₂) ^ 2 + 4 * γ₁ * γ₂)
  refine ⟨hΔ, by ring, by nlinarith, by nlinarith, by linarith, by linarith, by linarith,
    by linarith⟩

/-- 04.24 (P4a): a two-exponential combination (Ae^{pτ}-Be^{qτ})/Δ has derivative
(Ape^{pτ}-Bqe^{qτ})/Δ. -/
theorem expPair_hasDerivAt (A B p q Δ τ : ℝ) :
    HasDerivAt (fun τ ↦ (A * Real.exp (p * τ) - B * Real.exp (q * τ)) / Δ)
      ((A * p * Real.exp (p * τ) - B * q * Real.exp (q * τ)) / Δ) τ := by
  have hp : HasDerivAt (fun τ ↦ Real.exp (p * τ)) (Real.exp (p * τ) * p) τ :=
    ((hasDerivAt_id τ).const_mul p).exp.congr_deriv (by simp)
  have hq : HasDerivAt (fun τ ↦ Real.exp (q * τ)) (Real.exp (q * τ) * q) τ :=
    ((hasDerivAt_id τ).const_mul q).exp.congr_deriv (by simp)
  convert ((hp.const_mul A).sub (hq.const_mul B)).div_const Δ using 1
  ring

/-- 04.24 (P4a): the entries solve E'=EH: e₁₁'=-μ₁e₁₁+γ₂e₁₂, e₁₂'=γ₁e₁₁-μ₂e₁₂,
e₂₁'=-μ₁e₂₁+γ₂e₂₂, e₂₂'=γ₁e₂₁-μ₂e₂₂. -/
theorem coopExp_hasDerivAt (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂) (τ : ℝ) :
    HasDerivAt (coopExp11 μ₁ μ₂ γ₁ γ₂)
      (-μ₁ * coopExp11 μ₁ μ₂ γ₁ γ₂ τ + γ₂ * coopExp12 μ₁ μ₂ γ₁ γ₂ τ) τ ∧
    HasDerivAt (coopExp12 μ₁ μ₂ γ₁ γ₂)
      (γ₁ * coopExp11 μ₁ μ₂ γ₁ γ₂ τ - μ₂ * coopExp12 μ₁ μ₂ γ₁ γ₂ τ) τ ∧
    HasDerivAt (coopExp21 μ₁ μ₂ γ₁ γ₂)
      (-μ₁ * coopExp21 μ₁ μ₂ γ₁ γ₂ τ + γ₂ * coopExp22 μ₁ μ₂ γ₁ γ₂ τ) τ ∧
    HasDerivAt (coopExp22 μ₁ μ₂ γ₁ γ₂)
      (γ₁ * coopExp21 μ₁ μ₂ γ₁ γ₂ τ - μ₂ * coopExp22 μ₁ μ₂ γ₁ γ₂ τ) τ := by
  obtain ⟨hΔ, -, hcp, hcm, -⟩ := coop_roots (μ₁ := μ₁) (μ₂ := μ₂) hγ₁ hγ₂
  have hΔ0 := hΔ.ne'
  set p := growthRate μ₁ μ₂ γ₁ γ₂
  set q := coopMinus μ₁ μ₂ γ₁ γ₂
  set Δ := coopDisc μ₁ μ₂ γ₁ γ₂
  have e11 : coopExp11 μ₁ μ₂ γ₁ γ₂ =
      fun τ ↦ ((p + μ₂) * Real.exp (p * τ) - (q + μ₂) * Real.exp (q * τ)) / Δ := rfl
  have e12 : coopExp12 μ₁ μ₂ γ₁ γ₂ =
      fun τ ↦ (γ₁ * Real.exp (p * τ) - γ₁ * Real.exp (q * τ)) / Δ := rfl
  have e21 : coopExp21 μ₁ μ₂ γ₁ γ₂ =
      fun τ ↦ (γ₂ * Real.exp (p * τ) - γ₂ * Real.exp (q * τ)) / Δ := rfl
  have e22 : coopExp22 μ₁ μ₂ γ₁ γ₂ =
      fun τ ↦ ((p + μ₁) * Real.exp (p * τ) - (q + μ₁) * Real.exp (q * τ)) / Δ := rfl
  set ep := Real.exp (p * τ)
  set eq := Real.exp (q * τ)
  rw [e11, e12, e21, e22]
  refine ⟨(expPair_hasDerivAt _ _ p q Δ τ).congr_deriv ?_,
    (expPair_hasDerivAt _ _ p q Δ τ).congr_deriv ?_,
    (expPair_hasDerivAt _ _ p q Δ τ).congr_deriv ?_,
    (expPair_hasDerivAt _ _ p q Δ τ).congr_deriv ?_⟩
  · have key : (p + μ₂) * p * ep - (q + μ₂) * q * eq =
        -μ₁ * ((p + μ₂) * ep - (q + μ₂) * eq) + γ₂ * (γ₁ * ep - γ₁ * eq) := by
      linear_combination ep * hcp - eq * hcm
    simp only []
    rw [key]
    ring
  · simp only []
    ring
  · simp only []
    ring
  · have key : (p + μ₁) * p * ep - (q + μ₁) * q * eq =
        γ₁ * (γ₂ * ep - γ₂ * eq) - μ₂ * ((p + μ₁) * ep - (q + μ₁) * eq) := by
      linear_combination ep * hcp - eq * hcm
    simp only []
    rw [key]
    ring

/-- 04.24 (P4a): e^{Hτ} is entrywise nonnegative for τ≥0 (positive off-diagonal entries). -/
theorem coopExp_nonneg (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂) {τ : ℝ} (hτ : 0 ≤ τ) :
    0 ≤ coopExp11 μ₁ μ₂ γ₁ γ₂ τ ∧ 0 ≤ coopExp12 μ₁ μ₂ γ₁ γ₂ τ ∧
    0 ≤ coopExp21 μ₁ μ₂ γ₁ γ₂ τ ∧ 0 ≤ coopExp22 μ₁ μ₂ γ₁ γ₂ τ := by
  obtain ⟨hΔ, hdiff, -, -, hp2, hp1, hm2, hm1⟩ := coop_roots (μ₁ := μ₁) (μ₂ := μ₂) hγ₁ hγ₂
  have hpq : coopMinus μ₁ μ₂ γ₁ γ₂ * τ ≤ growthRate μ₁ μ₂ γ₁ γ₂ * τ :=
    mul_le_mul_of_nonneg_right (by linarith) hτ
  have he := Real.exp_le_exp.mpr hpq
  have ep := Real.exp_pos (growthRate μ₁ μ₂ γ₁ γ₂ * τ)
  have eq := Real.exp_pos (coopMinus μ₁ μ₂ γ₁ γ₂ * τ)
  unfold coopExp11 coopExp12 coopExp21 coopExp22
  refine ⟨div_nonneg ?_ hΔ.le, div_nonneg ?_ hΔ.le, div_nonneg ?_ hΔ.le, div_nonneg ?_ hΔ.le⟩
  · nlinarith
  · nlinarith
  · nlinarith
  · nlinarith

/-- 04.24 (P4a): at τ=0 the entries are those of the identity. -/
theorem coopExp_zero (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂) :
    coopExp11 μ₁ μ₂ γ₁ γ₂ 0 = 1 ∧ coopExp12 μ₁ μ₂ γ₁ γ₂ 0 = 0 ∧
    coopExp21 μ₁ μ₂ γ₁ γ₂ 0 = 0 ∧ coopExp22 μ₁ μ₂ γ₁ γ₂ 0 = 1 := by
  obtain ⟨hΔ, hdiff, -⟩ := coop_roots (μ₁ := μ₁) (μ₂ := μ₂) hγ₁ hγ₂
  unfold coopExp11 coopExp12 coopExp21 coopExp22
  simp only [mul_zero, Real.exp_zero, mul_one, sub_self, zero_div]
  refine ⟨?_, trivial, trivial, ?_⟩ <;> rw [div_eq_one_iff_eq hΔ.ne'] <;> linarith

/-- 04.24 (P5): the printed direction (v,1), v=γ₁/(μ₁+λ₊), is an eigenvector of e^{Hτ}
with eigenvalue e^{λ₊τ}. -/
theorem coopExp_eigen (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂) (τ : ℝ) :
    coopExp11 μ₁ μ₂ γ₁ γ₂ τ * growthDirection μ₁ μ₂ γ₁ γ₂ + coopExp12 μ₁ μ₂ γ₁ γ₂ τ =
      Real.exp (growthRate μ₁ μ₂ γ₁ γ₂ * τ) * growthDirection μ₁ μ₂ γ₁ γ₂ ∧
    coopExp21 μ₁ μ₂ γ₁ γ₂ τ * growthDirection μ₁ μ₂ γ₁ γ₂ + coopExp22 μ₁ μ₂ γ₁ γ₂ τ =
      Real.exp (growthRate μ₁ μ₂ γ₁ γ₂ * τ) := by
  obtain ⟨hΔ, hdiff, hcp, hcm, hp2, hp1, -⟩ := coop_roots (μ₁ := μ₁) (μ₂ := μ₂) hγ₁ hγ₂
  have hden : 0 < μ₁ + growthRate μ₁ μ₂ γ₁ γ₂ := by
    rcases (lt_or_eq_of_le hp1) with h | h
    · linarith
    · exfalso
      have : (μ₁ + growthRate μ₁ μ₂ γ₁ γ₂) = 0 := by linarith
      rw [this, zero_mul] at hcp
      nlinarith
  have hsum : growthRate μ₁ μ₂ γ₁ γ₂ + coopMinus μ₁ μ₂ γ₁ γ₂ = -(μ₁ + μ₂) := by
    unfold growthRate coopMinus coopDisc; ring
  have hΔ0 := hΔ.ne'
  have hd0 := hden.ne'
  set p := growthRate μ₁ μ₂ γ₁ γ₂
  set q := coopMinus μ₁ μ₂ γ₁ γ₂
  set Δ := coopDisc μ₁ μ₂ γ₁ γ₂
  set ep := Real.exp (p * τ)
  set eq := Real.exp (q * τ)
  have hv : growthDirection μ₁ μ₂ γ₁ γ₂ = γ₁ / (μ₁ + p) := rfl
  have e11 : coopExp11 μ₁ μ₂ γ₁ γ₂ τ = ((p + μ₂) * ep - (q + μ₂) * eq) / Δ := rfl
  have e12 : coopExp12 μ₁ μ₂ γ₁ γ₂ τ = (γ₁ * ep - γ₁ * eq) / Δ := rfl
  have e21 : coopExp21 μ₁ μ₂ γ₁ γ₂ τ = (γ₂ * ep - γ₂ * eq) / Δ := rfl
  have e22 : coopExp22 μ₁ μ₂ γ₁ γ₂ τ = ((p + μ₁) * ep - (q + μ₁) * eq) / Δ := rfl
  rw [e11, e12, e21, e22, hv]
  constructor
  · have h : ((p + μ₂) * ep - (q + μ₂) * eq) / Δ * (γ₁ / (μ₁ + p)) + (γ₁ * ep - γ₁ * eq) / Δ -
        ep * (γ₁ / (μ₁ + p)) = γ₁ * (((p + μ₂) * ep - (q + μ₂) * eq) + (μ₁ + p) * (ep - eq) -
          Δ * ep) / (Δ * (μ₁ + p)) := by
      field_simp
    have hz : ((p + μ₂) * ep - (q + μ₂) * eq) + (μ₁ + p) * (ep - eq) - Δ * ep = 0 := by
      linear_combination (ep - eq) * hsum + ep * hdiff
    rw [hz, mul_zero, zero_div, sub_eq_zero] at h
    exact h
  · have h : (γ₂ * ep - γ₂ * eq) / Δ * (γ₁ / (μ₁ + p)) + ((p + μ₁) * ep - (q + μ₁) * eq) / Δ -
        ep = (γ₁ * γ₂ * (ep - eq) + (μ₁ + p) * ((p + μ₁) * ep - (q + μ₁) * eq) -
          (μ₁ + p) * Δ * ep) / (Δ * (μ₁ + p)) := by
      field_simp
    have hz : γ₁ * γ₂ * (ep - eq) + (μ₁ + p) * ((p + μ₁) * ep - (q + μ₁) * eq) -
        (μ₁ + p) * Δ * ep = 0 := by
      linear_combination ((μ₁ + p) * (ep - eq)) * hsum + ((μ₁ + p) * ep) * hdiff -
        (ep - eq) * hcp
    rw [hz, zero_div, sub_eq_zero] at h
    exact h

end Matrix

/-- 04.24 (P4a): integration by parts of a C¹ weight g against a path in integral form
Z(s)=Z₀+∫_{t₀}^s D on [t₀,t₁]. -/
theorem integral_by_parts_weight {t0 t1 Z0 : ℝ} (g g' D : ℝ → ℝ)
    (hg : ∀ s, HasDerivAt g (g' s) s) (hg' : Continuous g')
    (hD : IntervalIntegrable D volume t0 t1) :
    g t1 * (Z0 + ∫ u in t0..t1, D u) - g t0 * Z0 =
      ∫ s in t0..t1, (g' s * (Z0 + ∫ u in t0..s, D u) + g s * D s) := by
  have hderiv : deriv g = g' := funext fun s ↦ (hg s).deriv
  have hC1 : ContDiff ℝ 1 g := contDiff_one_iff_deriv.mpr
    ⟨fun s ↦ (hg s).differentiableAt, hderiv ▸ hg'⟩
  have hgac : AbsolutelyContinuousOnInterval g t0 t1 :=
    hC1.contDiffOn.absolutelyContinuousOnInterval
  set Z : ℝ → ℝ := fun s ↦ Z0 + ∫ u in t0..s, D u with hZ
  have hZac : AbsolutelyContinuousOnInterval Z t0 t1 := by
    have h0 : AbsolutelyContinuousOnInterval (fun _ : ℝ ↦ Z0) t0 t1 :=
      (LipschitzWith.const Z0).lipschitzOnWith.absolutelyContinuousOnInterval
    exact h0.add (hD.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc)
  have hprod := hgac.integral_deriv_mul_eq_sub hZac
  have hZ0 : Z t0 = Z0 := by simp [hZ]
  rw [hZ0] at hprod
  rw [← hprod]
  apply intervalIntegral.integral_congr_ae
  filter_upwards [hD.ae_hasDerivAt_integral] with x hx hxI
  have hxc : x ∈ uIcc t0 t1 := uIoc_subset_uIcc hxI
  have hdZ : HasDerivAt Z (D x) x := (hx hxc t0 left_mem_uIcc).const_add Z0
  rw [hdZ.deriv, hderiv]

/-- 04.24 (P4a): two-coordinate cooperative comparison on [t₀,t₁]. If X and U are in integral
form with integrands DX≥-μ₁X+γ₁U-εx and DU≥γ₂X-μ₂U-εw there (γ₁,γ₂>0), then
(X,U)(t₁)≥e^{H(t₁-t₀)}(X,U)(t₀)-∫₀^{t₁-t₀}e^{Hτ}(εx,εw)dτ, entry by entry. -/
theorem cooperative_comparison {μ₁ μ₂ γ₁ γ₂ ex ew t0 t1 X0 U0 : ℝ} (hγ₁ : 0 < γ₁)
    (hγ₂ : 0 < γ₂) (h01 : t0 ≤ t1) (X U DX DU : ℝ → ℝ)
    (hDX : IntervalIntegrable DX volume t0 t1) (hDU : IntervalIntegrable DU volume t0 t1)
    (hXi : ∀ s ∈ Icc t0 t1, X s = X0 + ∫ u in t0..s, DX u)
    (hUi : ∀ s ∈ Icc t0 t1, U s = U0 + ∫ u in t0..s, DU u)
    (hX : ∀ s ∈ Icc t0 t1, -μ₁ * X s + γ₁ * U s - ex ≤ DX s)
    (hU : ∀ s ∈ Icc t0 t1, γ₂ * X s - μ₂ * U s - ew ≤ DU s) :
    coopExp11 μ₁ μ₂ γ₁ γ₂ (t1 - t0) * X0 + coopExp12 μ₁ μ₂ γ₁ γ₂ (t1 - t0) * U0 -
        ∫ τ in (0:ℝ)..(t1 - t0), (coopExp11 μ₁ μ₂ γ₁ γ₂ τ * ex + coopExp12 μ₁ μ₂ γ₁ γ₂ τ * ew) ≤
      X t1 ∧
    coopExp21 μ₁ μ₂ γ₁ γ₂ (t1 - t0) * X0 + coopExp22 μ₁ μ₂ γ₁ γ₂ (t1 - t0) * U0 -
        ∫ τ in (0:ℝ)..(t1 - t0), (coopExp21 μ₁ μ₂ γ₁ γ₂ τ * ex + coopExp22 μ₁ μ₂ γ₁ γ₂ τ * ew) ≤
      U t1 := by
  have hd := fun τ ↦ coopExp_hasDerivAt (μ₁ := μ₁) (μ₂ := μ₂) hγ₁ hγ₂ τ
  have hz := coopExp_zero (μ₁ := μ₁) (μ₂ := μ₂) hγ₁ hγ₂
  have hc11 : Continuous (coopExp11 μ₁ μ₂ γ₁ γ₂) :=
    continuous_iff_continuousAt.mpr fun τ ↦ (hd τ).1.continuousAt
  have hc12 : Continuous (coopExp12 μ₁ μ₂ γ₁ γ₂) :=
    continuous_iff_continuousAt.mpr fun τ ↦ (hd τ).2.1.continuousAt
  have hc21 : Continuous (coopExp21 μ₁ μ₂ γ₁ γ₂) :=
    continuous_iff_continuousAt.mpr fun τ ↦ (hd τ).2.2.1.continuousAt
  have hc22 : Continuous (coopExp22 μ₁ μ₂ γ₁ γ₂) :=
    continuous_iff_continuousAt.mpr fun τ ↦ (hd τ).2.2.2.continuousAt
  have hsub : Continuous (fun s : ℝ ↦ t1 - s) := continuous_const.sub continuous_id
  have hneg (s : ℝ) : HasDerivAt (fun s : ℝ ↦ t1 - s) (-1) s := by
    simpa using (hasDerivAt_id s).const_sub t1
  -- the primitive forms are continuous on [t0,t1] and equal X, U there
  have hPX : ContinuousOn (fun s ↦ X0 + ∫ u in t0..s, DX u) (uIcc t0 t1) :=
    continuousOn_const.add (intervalIntegral.continuousOn_primitive_interval' hDX left_mem_uIcc)
  have hPU : ContinuousOn (fun s ↦ U0 + ∫ u in t0..s, DU u) (uIcc t0 t1) :=
    continuousOn_const.add (intervalIntegral.continuousOn_primitive_interval' hDU left_mem_uIcc)
  have hI : uIcc t0 t1 = Icc t0 t1 := uIcc_of_le h01
  -- one row of the comparison, for weights a (applied to X) and b (applied to U)
  have row : ∀ (a b a' b' : ℝ → ℝ) (ea eb : ℝ),
      (∀ τ, HasDerivAt a (a' τ) τ) → (∀ τ, HasDerivAt b (b' τ) τ) →
      Continuous a' → Continuous b' → Continuous a → Continuous b →
      (∀ τ, 0 ≤ τ → 0 ≤ a τ) → (∀ τ, 0 ≤ τ → 0 ≤ b τ) →
      (∀ τ, a' τ = -μ₁ * a τ + γ₂ * b τ) → (∀ τ, b' τ = γ₁ * a τ - μ₂ * b τ) →
      a (t1 - t0) * X0 + b (t1 - t0) * U0 - ∫ τ in (0:ℝ)..(t1 - t0), (a τ * ex + b τ * ew) ≤
        a 0 * X t1 + b 0 * U t1 := by
    intro a b a' b' ea eb ha hb ha' hb' hac hbc ha0 hb0 hda hdb
    have hga : ∀ s, HasDerivAt (fun s ↦ a (t1 - s)) (-a' (t1 - s)) s := fun s ↦
      ((ha (t1 - s)).comp s (hneg s)).congr_deriv (by ring)
    have hgb : ∀ s, HasDerivAt (fun s ↦ b (t1 - s)) (-b' (t1 - s)) s := fun s ↦
      ((hb (t1 - s)).comp s (hneg s)).congr_deriv (by ring)
    have pX := integral_by_parts_weight (Z0 := X0) (fun s ↦ a (t1 - s))
      (fun s ↦ -a' (t1 - s)) DX hga (ha'.comp hsub).neg hDX
    have pU := integral_by_parts_weight (Z0 := U0) (fun s ↦ b (t1 - s))
      (fun s ↦ -b' (t1 - s)) DU hgb (hb'.comp hsub).neg hDU
    simp only [sub_self] at pX pU
    rw [← hXi t1 ⟨h01, le_rfl⟩] at pX
    rw [← hUi t1 ⟨h01, le_rfl⟩] at pU
    have hiX : IntervalIntegrable (fun s ↦ -a' (t1 - s) * (X0 + ∫ u in t0..s, DX u) +
        a (t1 - s) * DX s) volume t0 t1 :=
      (((ha'.comp hsub).neg.continuousOn.mul hPX).intervalIntegrable).add
        (hDX.continuousOn_mul (hac.comp hsub).continuousOn)
    have hiU : IntervalIntegrable (fun s ↦ -b' (t1 - s) * (U0 + ∫ u in t0..s, DU u) +
        b (t1 - s) * DU s) volume t0 t1 :=
      (((hb'.comp hsub).neg.continuousOn.mul hPU).intervalIntegrable).add
        (hDU.continuousOn_mul (hbc.comp hsub).continuousOn)
    have hlow : IntervalIntegrable (fun s ↦ -(a (t1 - s) * ex + b (t1 - s) * ew)) volume t0 t1 :=
      ((((hac.comp hsub).mul continuous_const).add ((hbc.comp hsub).mul continuous_const)).neg
        ).intervalIntegrable _ _
    have hmono := intervalIntegral.integral_mono_on h01 hlow (hiX.add hiU) (by
      intro s hs
      have hxs := hXi s hs
      have hus := hUi s hs
      have h1 := hX s hs
      have h2 := hU s hs
      have hτ : 0 ≤ t1 - s := by linarith [hs.2]
      have hA := ha0 _ hτ
      have hB := hb0 _ hτ
      rw [← hxs, ← hus, hda, hdb]
      nlinarith [mul_le_mul_of_nonneg_left h1 hA, mul_le_mul_of_nonneg_left h2 hB])
    rw [intervalIntegral.integral_add hiX hiU] at hmono
    have hcv : ∫ s in t0..t1, -(a (t1 - s) * ex + b (t1 - s) * ew) =
        -∫ τ in (0:ℝ)..(t1 - t0), (a τ * ex + b τ * ew) := by
      rw [intervalIntegral.integral_neg,
        intervalIntegral.integral_comp_sub_left (fun τ ↦ a τ * ex + b τ * ew) t1]
      simp
    rw [hcv] at hmono
    linarith
  have r1 := row (coopExp11 μ₁ μ₂ γ₁ γ₂) (coopExp12 μ₁ μ₂ γ₁ γ₂)
    (fun τ ↦ -μ₁ * coopExp11 μ₁ μ₂ γ₁ γ₂ τ + γ₂ * coopExp12 μ₁ μ₂ γ₁ γ₂ τ)
    (fun τ ↦ γ₁ * coopExp11 μ₁ μ₂ γ₁ γ₂ τ - μ₂ * coopExp12 μ₁ μ₂ γ₁ γ₂ τ) ex ew
    (fun τ ↦ (hd τ).1) (fun τ ↦ (hd τ).2.1)
    ((continuous_const.mul hc11).add (continuous_const.mul hc12))
    ((continuous_const.mul hc11).sub (continuous_const.mul hc12)) hc11 hc12
    (fun τ hτ ↦ (coopExp_nonneg hγ₁ hγ₂ hτ).1) (fun τ hτ ↦ (coopExp_nonneg hγ₁ hγ₂ hτ).2.1)
    (fun _ ↦ rfl) (fun _ ↦ rfl)
  have r2 := row (coopExp21 μ₁ μ₂ γ₁ γ₂) (coopExp22 μ₁ μ₂ γ₁ γ₂)
    (fun τ ↦ -μ₁ * coopExp21 μ₁ μ₂ γ₁ γ₂ τ + γ₂ * coopExp22 μ₁ μ₂ γ₁ γ₂ τ)
    (fun τ ↦ γ₁ * coopExp21 μ₁ μ₂ γ₁ γ₂ τ - μ₂ * coopExp22 μ₁ μ₂ γ₁ γ₂ τ) ex ew
    (fun τ ↦ (hd τ).2.2.1) (fun τ ↦ (hd τ).2.2.2)
    ((continuous_const.mul hc21).add (continuous_const.mul hc22))
    ((continuous_const.mul hc21).sub (continuous_const.mul hc22)) hc21 hc22
    (fun τ hτ ↦ (coopExp_nonneg hγ₁ hγ₂ hτ).2.2.1)
    (fun τ hτ ↦ (coopExp_nonneg hγ₁ hγ₂ hτ).2.2.2)
    (fun _ ↦ rfl) (fun _ ↦ rfl)
  rw [hz.1, hz.2.1] at r1
  rw [hz.2.2.1, hz.2.2.2] at r2
  constructor <;> linarith

/-- 04.24 (P4a): the cooperative comparison with time-varying costs: if the integrands are
DX≥-μ₁X+γ₁U-εx(s) and DU≥γ₂X-μ₂U-εw(s) with εx, εw integrable (for instance base costs plus the
complete drift costs of intervening modes), then
(X,U)(t₁)≥e^{H(t₁-t₀)}(X,U)(t₀)-∫_{t₀}^{t₁}e^{H(t₁-s)}(εx,εw)(s)ds, entry by entry. -/
theorem cooperative_comparison_var {μ₁ μ₂ γ₁ γ₂ t0 t1 X0 U0 : ℝ} (hγ₁ : 0 < γ₁)
    (hγ₂ : 0 < γ₂) (h01 : t0 ≤ t1) (X U DX DU ex ew : ℝ → ℝ)
    (hex : IntervalIntegrable ex volume t0 t1) (hew : IntervalIntegrable ew volume t0 t1)
    (hDX : IntervalIntegrable DX volume t0 t1) (hDU : IntervalIntegrable DU volume t0 t1)
    (hXi : ∀ s ∈ Icc t0 t1, X s = X0 + ∫ u in t0..s, DX u)
    (hUi : ∀ s ∈ Icc t0 t1, U s = U0 + ∫ u in t0..s, DU u)
    (hX : ∀ s ∈ Icc t0 t1, -μ₁ * X s + γ₁ * U s - ex s ≤ DX s)
    (hU : ∀ s ∈ Icc t0 t1, γ₂ * X s - μ₂ * U s - ew s ≤ DU s) :
    coopExp11 μ₁ μ₂ γ₁ γ₂ (t1 - t0) * X0 + coopExp12 μ₁ μ₂ γ₁ γ₂ (t1 - t0) * U0 -
        ∫ s in t0..t1, (coopExp11 μ₁ μ₂ γ₁ γ₂ (t1 - s) * ex s +
          coopExp12 μ₁ μ₂ γ₁ γ₂ (t1 - s) * ew s) ≤ X t1 ∧
    coopExp21 μ₁ μ₂ γ₁ γ₂ (t1 - t0) * X0 + coopExp22 μ₁ μ₂ γ₁ γ₂ (t1 - t0) * U0 -
        ∫ s in t0..t1, (coopExp21 μ₁ μ₂ γ₁ γ₂ (t1 - s) * ex s +
          coopExp22 μ₁ μ₂ γ₁ γ₂ (t1 - s) * ew s) ≤ U t1 := by
  have hd := fun τ ↦ coopExp_hasDerivAt (μ₁ := μ₁) (μ₂ := μ₂) hγ₁ hγ₂ τ
  have hz := coopExp_zero (μ₁ := μ₁) (μ₂ := μ₂) hγ₁ hγ₂
  have hc11 : Continuous (coopExp11 μ₁ μ₂ γ₁ γ₂) :=
    continuous_iff_continuousAt.mpr fun τ ↦ (hd τ).1.continuousAt
  have hc12 : Continuous (coopExp12 μ₁ μ₂ γ₁ γ₂) :=
    continuous_iff_continuousAt.mpr fun τ ↦ (hd τ).2.1.continuousAt
  have hc21 : Continuous (coopExp21 μ₁ μ₂ γ₁ γ₂) :=
    continuous_iff_continuousAt.mpr fun τ ↦ (hd τ).2.2.1.continuousAt
  have hc22 : Continuous (coopExp22 μ₁ μ₂ γ₁ γ₂) :=
    continuous_iff_continuousAt.mpr fun τ ↦ (hd τ).2.2.2.continuousAt
  have hsub : Continuous (fun s : ℝ ↦ t1 - s) := continuous_const.sub continuous_id
  have hneg (s : ℝ) : HasDerivAt (fun s : ℝ ↦ t1 - s) (-1) s := by
    simpa using (hasDerivAt_id s).const_sub t1
  -- the primitive forms are continuous on [t0,t1] and equal X, U there
  have hPX : ContinuousOn (fun s ↦ X0 + ∫ u in t0..s, DX u) (uIcc t0 t1) :=
    continuousOn_const.add (intervalIntegral.continuousOn_primitive_interval' hDX left_mem_uIcc)
  have hPU : ContinuousOn (fun s ↦ U0 + ∫ u in t0..s, DU u) (uIcc t0 t1) :=
    continuousOn_const.add (intervalIntegral.continuousOn_primitive_interval' hDU left_mem_uIcc)
  have hI : uIcc t0 t1 = Icc t0 t1 := uIcc_of_le h01
  -- one row of the comparison, for weights a (applied to X) and b (applied to U)
  have row : ∀ (a b a' b' : ℝ → ℝ),
      (∀ τ, HasDerivAt a (a' τ) τ) → (∀ τ, HasDerivAt b (b' τ) τ) →
      Continuous a' → Continuous b' → Continuous a → Continuous b →
      (∀ τ, 0 ≤ τ → 0 ≤ a τ) → (∀ τ, 0 ≤ τ → 0 ≤ b τ) →
      (∀ τ, a' τ = -μ₁ * a τ + γ₂ * b τ) → (∀ τ, b' τ = γ₁ * a τ - μ₂ * b τ) →
      a (t1 - t0) * X0 + b (t1 - t0) * U0 - ∫ s in t0..t1, (a (t1 - s) * ex s + b (t1 - s) * ew s) ≤
        a 0 * X t1 + b 0 * U t1 := by
    intro a b a' b' ha hb ha' hb' hac hbc ha0 hb0 hda hdb
    have hga : ∀ s, HasDerivAt (fun s ↦ a (t1 - s)) (-a' (t1 - s)) s := fun s ↦
      ((ha (t1 - s)).comp s (hneg s)).congr_deriv (by ring)
    have hgb : ∀ s, HasDerivAt (fun s ↦ b (t1 - s)) (-b' (t1 - s)) s := fun s ↦
      ((hb (t1 - s)).comp s (hneg s)).congr_deriv (by ring)
    have pX := integral_by_parts_weight (Z0 := X0) (fun s ↦ a (t1 - s))
      (fun s ↦ -a' (t1 - s)) DX hga (ha'.comp hsub).neg hDX
    have pU := integral_by_parts_weight (Z0 := U0) (fun s ↦ b (t1 - s))
      (fun s ↦ -b' (t1 - s)) DU hgb (hb'.comp hsub).neg hDU
    simp only [sub_self] at pX pU
    rw [← hXi t1 ⟨h01, le_rfl⟩] at pX
    rw [← hUi t1 ⟨h01, le_rfl⟩] at pU
    have hiX : IntervalIntegrable (fun s ↦ -a' (t1 - s) * (X0 + ∫ u in t0..s, DX u) +
        a (t1 - s) * DX s) volume t0 t1 :=
      (((ha'.comp hsub).neg.continuousOn.mul hPX).intervalIntegrable).add
        (hDX.continuousOn_mul (hac.comp hsub).continuousOn)
    have hiU : IntervalIntegrable (fun s ↦ -b' (t1 - s) * (U0 + ∫ u in t0..s, DU u) +
        b (t1 - s) * DU s) volume t0 t1 :=
      (((hb'.comp hsub).neg.continuousOn.mul hPU).intervalIntegrable).add
        (hDU.continuousOn_mul (hbc.comp hsub).continuousOn)
    have hlow : IntervalIntegrable (fun s ↦ -(a (t1 - s) * ex s + b (t1 - s) * ew s)) volume
        t0 t1 :=
      ((hex.continuousOn_mul (hac.comp hsub).continuousOn).add
        (hew.continuousOn_mul (hbc.comp hsub).continuousOn)).neg
    have hmono := intervalIntegral.integral_mono_on h01 hlow (hiX.add hiU) (by
      intro s hs
      have hxs := hXi s hs
      have hus := hUi s hs
      have h1 := hX s hs
      have h2 := hU s hs
      have hτ : 0 ≤ t1 - s := by linarith [hs.2]
      have hA := ha0 _ hτ
      have hB := hb0 _ hτ
      rw [← hxs, ← hus, hda, hdb]
      nlinarith [mul_le_mul_of_nonneg_left h1 hA, mul_le_mul_of_nonneg_left h2 hB])
    rw [intervalIntegral.integral_add hiX hiU, intervalIntegral.integral_neg] at hmono
    linarith
  have r1 := row (coopExp11 μ₁ μ₂ γ₁ γ₂) (coopExp12 μ₁ μ₂ γ₁ γ₂)
    (fun τ ↦ -μ₁ * coopExp11 μ₁ μ₂ γ₁ γ₂ τ + γ₂ * coopExp12 μ₁ μ₂ γ₁ γ₂ τ)
    (fun τ ↦ γ₁ * coopExp11 μ₁ μ₂ γ₁ γ₂ τ - μ₂ * coopExp12 μ₁ μ₂ γ₁ γ₂ τ)
    (fun τ ↦ (hd τ).1) (fun τ ↦ (hd τ).2.1)
    ((continuous_const.mul hc11).add (continuous_const.mul hc12))
    ((continuous_const.mul hc11).sub (continuous_const.mul hc12)) hc11 hc12
    (fun τ hτ ↦ (coopExp_nonneg hγ₁ hγ₂ hτ).1) (fun τ hτ ↦ (coopExp_nonneg hγ₁ hγ₂ hτ).2.1)
    (fun _ ↦ rfl) (fun _ ↦ rfl)
  have r2 := row (coopExp21 μ₁ μ₂ γ₁ γ₂) (coopExp22 μ₁ μ₂ γ₁ γ₂)
    (fun τ ↦ -μ₁ * coopExp21 μ₁ μ₂ γ₁ γ₂ τ + γ₂ * coopExp22 μ₁ μ₂ γ₁ γ₂ τ)
    (fun τ ↦ γ₁ * coopExp21 μ₁ μ₂ γ₁ γ₂ τ - μ₂ * coopExp22 μ₁ μ₂ γ₁ γ₂ τ)
    (fun τ ↦ (hd τ).2.2.1) (fun τ ↦ (hd τ).2.2.2)
    ((continuous_const.mul hc21).add (continuous_const.mul hc22))
    ((continuous_const.mul hc21).sub (continuous_const.mul hc22)) hc21 hc22
    (fun τ hτ ↦ (coopExp_nonneg hγ₁ hγ₂ hτ).2.2.1)
    (fun τ hτ ↦ (coopExp_nonneg hγ₁ hγ₂ hτ).2.2.2)
    (fun _ ↦ rfl) (fun _ ↦ rfl)
  rw [hz.1, hz.2.1] at r1
  rw [hz.2.2.1, hz.2.2.2] at r2
  constructor <;> linarith


variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]
  {𝒩 : NoiseCase Ω (CoordinateIndex (Fin N) n T Λ) J}

/-- 04.24 (P4): on the continuing reference of draw z the activity of i over [t₀,t]⊆[0,H] is
its value at t₀ plus the integral of its complete I drift ν(T-x): the floor never acts. -/
theorem learningRun_activity_change (C : LearningRun Ω N n T Λ J 𝒩) (z : Ω) (i : Fin N)
    {t0 t : ℝ} (h0 : 0 ≤ t0) (ht : t0 ≤ t) (hH : t ≤ C.horizon) :
    C.refAct z i t = C.refAct z i t0 + ∫ s in t0..t, C.refDrift z s (.inr (.inl i)) := by
  have hTint := (learningReference_target_integrable (C.reference z) i).mono_set (by
    rw [uIcc_of_le ht, uIcc_of_le C.horizon.coe_nonneg]
    exact Icc_subset_Icc h0 hH)
  let ν := C.data.toPhysicalNoiseData.data.activity.ν
  let D : ℝ → ℝ := fun u ↦ ν * Real.exp (ν * (u - t0)) * (C.reference z).target i u
  have hD : IntervalIntegrable D volume t0 t :=
    hTint.continuousOn_mul ((continuous_const.mul (Real.continuous_exp.comp
      (continuous_const.mul (continuous_id.sub continuous_const)))).continuousOn)
  let g : ℝ → ℝ := fun s ↦ Real.exp (-ν * (s - t0))
  have hg : ∀ s, HasDerivAt g (-ν * g s) s := fun s ↦
    (((hasDerivAt_id s).sub_const t0).const_mul (-ν)).exp.congr_deriv (by simp [g]; ring)
  have hgc : Continuous (fun s ↦ -ν * g s) :=
    continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul
      (continuous_id.sub continuous_const)))
  have hshape (s : ℝ) (hs : s ∈ Icc t0 t) :
      C.refAct z i s = g s * (C.refAct z i t0 + ∫ u in t0..s, D u) := by
    have h := learningReference_activity_shift (C.reference z) i h0 hs.1 (hs.2.trans hH)
    have hI : g s * ∫ u in t0..s, D u =
        ν * ∫ u in t0..s, Real.exp (-ν * (s - u)) * (C.reference z).target i u := by
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr
      intro u _
      simp only [g, D]
      rw [show -ν * (s - u) = -ν * (s - t0) + ν * (u - t0) by ring, Real.exp_add]
      ring
    unfold LearningRun.refAct LearningRun.refCoordinate
    rw [mul_add, hI, h]
  have hp := integral_by_parts_weight (Z0 := C.refAct z i t0) (t0 := t0) (t1 := t) g
    (fun s ↦ -ν * g s) D hg hgc hD
  have hg0 : g t0 = 1 := by simp [g]
  rw [hg0, one_mul, ← hshape t ⟨ht, le_rfl⟩] at hp
  have hcongr : (∫ s in t0..t, C.refDrift z s (.inr (.inl i))) =
      ∫ s in t0..t, (-ν * g s * (C.refAct z i t0 + ∫ u in t0..s, D u) + g s * D s) := by
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le ht] at hs
    dsimp only
    have hsh := hshape s hs
    have hdrift : C.refDrift z s (.inr (.inl i)) =
        ν * ((C.reference z).target i s - C.refAct z i s) := rfl
    rw [hdrift, mul_assoc (-ν), ← hsh]
    have he : g s * Real.exp (ν * (s - t0)) = 1 := by
      simp only [g]; rw [← Real.exp_add]; simp
    simp only [D]
    linear_combination (-(ν * (C.reference z).target i s)) * he
  rw [hcongr]
  linarith

/-- 04.24 (P4a), 04.33 (TC2): on the continuing reference of draw z over [t₀,t₁]⊆[0,H], if the
examined content i's complete I drift is at least -μ₁X+γ₁U-εx and its cue link (i,j)'s
complete II drift at least γ₂X-μ₂U-εw, X=x_i-x*, U=W_ij-W*, then
(X,U)(t₁)≥e^{H(t₁-t₀)}(X,U)(t₀)-∫₀^{t₁-t₀}e^{Hτ}ε dτ entry by entry. -/
theorem learningRun_growth (C : LearningRun Ω N n T Λ J 𝒩) (z : Ω) (i j : Fin N)
    {t0 t1 xs ws μ₁ μ₂ γ₁ γ₂ ex ew : ℝ} (h0 : 0 ≤ t0) (h01 : t0 ≤ t1) (h1 : t1 ≤ C.horizon)
    (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂)
    (P4x : ∀ s ∈ Icc t0 t1, -μ₁ * (C.refAct z i s - xs) +
      γ₁ * (C.refCoordinate z (.inl (i, j)) s - ws) - ex ≤ C.refDrift z s (.inr (.inl i)))
    (P4w : ∀ s ∈ Icc t0 t1, γ₂ * (C.refAct z i s - xs) -
      μ₂ * (C.refCoordinate z (.inl (i, j)) s - ws) - ew ≤ C.refDrift z s (.inl (i, j))) :
    coopExp11 μ₁ μ₂ γ₁ γ₂ (t1 - t0) * (C.refAct z i t0 - xs) +
        coopExp12 μ₁ μ₂ γ₁ γ₂ (t1 - t0) * (C.refCoordinate z (.inl (i, j)) t0 - ws) -
        ∫ τ in (0:ℝ)..(t1 - t0), (coopExp11 μ₁ μ₂ γ₁ γ₂ τ * ex + coopExp12 μ₁ μ₂ γ₁ γ₂ τ * ew) ≤
      C.refAct z i t1 - xs ∧
    coopExp21 μ₁ μ₂ γ₁ γ₂ (t1 - t0) * (C.refAct z i t0 - xs) +
        coopExp22 μ₁ μ₂ γ₁ γ₂ (t1 - t0) * (C.refCoordinate z (.inl (i, j)) t0 - ws) -
        ∫ τ in (0:ℝ)..(t1 - t0), (coopExp21 μ₁ μ₂ γ₁ γ₂ τ * ex + coopExp22 μ₁ μ₂ γ₁ γ₂ τ * ew) ≤
      C.refCoordinate z (.inl (i, j)) t1 - ws := by
  have hH := C.horizon.coe_nonneg
  have hsub : uIcc t0 t1 ⊆ uIcc 0 (C.horizon : ℝ) := by
    rw [uIcc_of_le h01, uIcc_of_le hH]; exact Icc_subset_Icc h0 h1
  let projx : MindState (Fin N) n T Λ →L[ℝ] ℝ := ContinuousLinearMap.proj (.inr (.inl i))
  let projw : MindState (Fin N) n T Λ →L[ℝ] ℝ := ContinuousLinearMap.proj (.inl (i, j))
  have hDX0 : IntervalIntegrable (fun s ↦ C.refDrift z s (.inr (.inl i))) volume 0 C.horizon :=
    ⟨projx.integrable_comp (C.reference z).integrable.1,
      projx.integrable_comp (C.reference z).integrable.2⟩
  have hDU0 : IntervalIntegrable (fun s ↦ C.refDrift z s (.inl (i, j))) volume 0 C.horizon :=
    ⟨projw.integrable_comp (C.reference z).integrable.1,
      projw.integrable_comp (C.reference z).integrable.2⟩
  have hDX := hDX0.mono_set hsub
  have hDU := hDU0.mono_set hsub
  exact cooperative_comparison hγ₁ hγ₂ h01 (fun s ↦ C.refAct z i s - xs)
    (fun s ↦ C.refCoordinate z (.inl (i, j)) s - ws) _ _ hDX hDU
    (fun s hs ↦ by
      rw [learningRun_activity_change C z i h0 hs.1 (hs.2.trans h1)]; ring)
    (fun s hs ↦ by
      have := learningRun_relation_change C z i j h0 hs.1 (hs.2.trans h1)
      linarith)
    P4x P4w

end
end MindFormal
