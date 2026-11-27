import MindFormal.Run.WritingVariation
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

set_option linter.style.header false
set_option linter.style.whitespace false

/-! The exact full-II rows of 04.33 (TC7). These are coefficient and reference
calculations, not a native stop/continue construction. -/
namespace MindFormal.OmissionTests
noncomputable section
open scoped BigOperators
open Set

variable {C : Type*} [Fintype C]

/-- TC7's squared activity mass, with every content included. -/
def squareMass (x : C → ℝ) : ℝ := ∑ j, x j ^ 2

/-- TC7's equilibrium relation row, including its diagonal. -/
def equilibriumRow (β : ℝ) (x : C → ℝ) (e xi : ℝ) (j : C) : ℝ :=
  x j * ((1 - β) * e + β * xi) / ((1 - β) * squareMass x + β * xi)

/-- TC7's row with a compensated perturbation. -/
def compensatedRow (m β : ℝ) (x : C → ℝ) (e xi : ℝ) (δ : C → ℝ)
    (t : ℝ) (j : C) : ℝ :=
  equilibriumRow β x e xi j + δ j * Real.exp (-m * β * xi * t)

/-- A cue deficit and its one compensating context column, as printed in TC7. -/
def twoColumnDeficit [DecidableEq C] (x : C → ℝ) (cue context : C) (D : ℝ)
    (j : C) : ℝ :=
  (if j = cue then -D else 0) + (if j = context then D * x cue / x context else 0)

/-- TC7: both columns cancel exactly in the full prediction sum. -/
theorem twoColumnDeficit_cancels [DecidableEq C] (x : C → ℝ) (cue context : C)
    (D : ℝ) (hd : x context ≠ 0) :
    ∑ j, twoColumnDeficit x cue context D j * x j = 0 := by
  simp only [twoColumnDeficit, add_mul, Finset.sum_add_distrib,
    ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  field_simp
  ring

omit [Fintype C] in
/-- TC7: the distinct cue column is the declared negative deficit. -/
theorem twoColumnDeficit_cue [DecidableEq C] (x : C → ℝ) {cue context : C}
    (hne : cue ≠ context) (D : ℝ) :
    twoColumnDeficit x cue context D cue = -D := by
  simp [twoColumnDeficit, hne]

/-- TC7: the equilibrium's complete prediction, retaining every column. -/
theorem equilibriumRow_prediction (β : ℝ) (x : C → ℝ) (e xi : ℝ) :
    ∑ j, equilibriumRow β x e xi j * x j =
      squareMass x * ((1 - β) * e + β * xi) /
        ((1 - β) * squareMass x + β * xi) := by
  simp only [equilibriumRow, div_mul_eq_mul_div, ← Finset.sum_div]
  congr 1
  rw [squareMass, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- TC7: its weighted perturbation is zero at every time, not only initially. -/
theorem compensatedRow_prediction (m β : ℝ) (x : C → ℝ) (e xi : ℝ)
    (δ : C → ℝ) (hδ : ∑ j, δ j * x j = 0) (t : ℝ) :
    ∑ j, compensatedRow m β x e xi δ t j * x j =
      squareMass x * ((1 - β) * e + β * xi) /
        ((1 - β) * squareMass x + β * xi) := by
  have hpert : (∑ j, δ j * Real.exp (-m * β * xi * t) * x j) = 0 := by
    calc
      _ = (∑ j, δ j * x j) * Real.exp (-m * β * xi * t) := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
      _ = 0 := by rw [hδ, zero_mul]
  simp only [compensatedRow, add_mul, Finset.sum_add_distrib,
    equilibriumRow_prediction, hpert, add_zero]

/-- TC7: the prediction residual's exact value. -/
theorem compensatedRow_residual (m β : ℝ) (x : C → ℝ) (e xi : ℝ)
    (δ : C → ℝ) (hδ : ∑ j, δ j * x j = 0)
    (hden : (1 - β) * squareMass x + β * xi ≠ 0) (t : ℝ) :
    e - ∑ j, compensatedRow m β x e xi δ t j * x j =
      β * xi * (e - squareMass x) / ((1 - β) * squareMass x + β * xi) := by
  rw [compensatedRow_prediction m β x e xi δ hδ]
  apply (eq_div_iff hden).2
  rw [sub_mul, div_mul_cancel₀ _ hden]
  ring

/-- TC7: both writers, with presence equal to the stated activity levels,
produce exactly the derivative of the compensated row. -/
theorem compensatedRow_full_writer (m β : ℝ) (x : C → ℝ) (e xi : ℝ)
    (δ : C → ℝ) (hδ : ∑ j, δ j * x j = 0)
    (hden : (1 - β) * squareMass x + β * xi ≠ 0) (t : ℝ) (j : C) :
    ((1 - β) * x j * (e - ∑ k, compensatedRow m β x e xi δ t k * x k) +
      β * xi * (x j - compensatedRow m β x e xi δ t j)) * m =
        -m * β * xi * δ j * Real.exp (-m * β * xi * t) := by
  rw [compensatedRow_residual m β x e xi δ hδ hden]
  unfold compensatedRow equilibriumRow
  field_simp [hden]
  ring

/-- TC7: the displayed closed form solves that full writer; no writer is frozen. -/
theorem compensatedRow_derivative (m β : ℝ) (x : C → ℝ) (e xi : ℝ)
    (δ : C → ℝ) (t : ℝ) (j : C) :
    HasDerivAt (fun s ↦ compensatedRow m β x e xi δ s j)
      (-m * β * xi * δ j * Real.exp (-m * β * xi * t)) t := by
  have h := (((hasDerivAt_id t).const_mul (-m * β * xi)).exp.const_mul (δ j)).const_add
    (equilibriumRow β x e xi j)
  convert h using 1
  · rfl
  · simp only [id_eq]
    ring

/-- TC7: a negative cue deficit yields the printed positive increment. -/
theorem compensatedRow_increment (m β : ℝ) (x : C → ℝ) (e xi : ℝ)
    (δ : C → ℝ) (j : C) {D : ℝ} (hj : δ j = -D) (t : ℝ) :
    compensatedRow m β x e xi δ t j - compensatedRow m β x e xi δ 0 j =
      D * (1 - Real.exp (-m * β * xi * t)) := by
  simp only [compensatedRow, hj, mul_zero, Real.exp_zero, mul_one]
  ring

/-- TC7: strictly positive finite-time binding with a negative prediction residual
is compatible with the complete II writer. -/
theorem compensatedRow_positive_increment (m β : ℝ) (x : C → ℝ) (e xi : ℝ)
    (δ : C → ℝ) (j : C) {D t : ℝ} (hm : 0 < m) (hβ : 0 < β)
    (hxi : 0 < xi) (hD : 0 < D) (ht : 0 < t) (hj : δ j = -D) :
    0 < compensatedRow m β x e xi δ t j - compensatedRow m β x e xi δ 0 j := by
  rw [compensatedRow_increment m β x e xi δ j hj]
  apply mul_pos hD
  have := Real.exp_lt_one_iff.mpr (show -m * β * xi * t < 0 by
    nlinarith [mul_pos (mul_pos (mul_pos hm hβ) hxi) ht])
  linarith

/-- TC7: every valid lower/upper derivative comparison fails the strict TC1
product test when the exact derivatives already obey the opposite product order. -/
theorem no_supercritical_lower_comparison {a b c d μ₁ μ₂ γ₁ γ₂ : ℝ}
    (ha : 0 ≤ a) (hd : 0 ≤ d) (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂)
    (hμ₁ : a ≤ μ₁) (hμ₂ : d ≤ μ₂) (hb : γ₁ ≤ b) (hc : γ₂ ≤ c)
    (hproduct : b * c ≤ a * d) : ¬ μ₁ * μ₂ < γ₁ * γ₂ := by
  have hg : γ₁ * γ₂ ≤ b * c := mul_le_mul hb hc hγ₂.le (hγ₁.le.trans hb)
  have hm : a * d ≤ μ₁ * μ₂ := mul_le_mul hμ₁ hμ₂ hd (ha.trans hμ₁)
  linarith

end
end MindFormal.OmissionTests
