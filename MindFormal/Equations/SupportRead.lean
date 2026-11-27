import MindFormal.Equations.Basic
set_option linter.style.header false

/-! Exact readings of one complete support vector. These formulas keep the
whole pool and do not hold any writer, pulse, value or returned input fixed. -/
namespace MindFormal.SupportRead
noncomputable section
open scoped BigOperators
variable {C : Type*} [Fintype C]

/-- Signed excess of support over the amount needed at a declared bar. -/
def excess (σ g : ℝ) (J : C → ℝ) (bar : ℝ) (i : C) : ℝ :=
  J i - (g + bar) * pool σ J

/-- AS1.1: the zero-target branch survives subtraction of the bar; the
complete support excess is divided by the same positive pool. -/
theorem clipped_excess (σ g : ℝ) (J : C → ℝ) (bar : ℝ) (i : C)
    (hp : pool σ J ≠ 0) :
    normalizedTarget σ g J i - bar = max (excess σ g J bar i / pool σ J) (-bar) := by
  unfold normalizedTarget excess
  have he : (J i - (g + bar) * pool σ J) / pool σ J = J i / pool σ J - g - bar := by
    field_simp
    ring
  rw [he]
  simpa using (max_sub_sub_right (J i / pool σ J - g) 0 bar).symm

omit [Fintype C] in
/-- J3: a fixed positive activity unit calibrates each reported coordinate
exactly when activity equals that unit times the declared event probability. -/
theorem calibration_iff {χ : ℝ} (hχ : 0 < χ) (x π : C → ℝ) :
    (∀ i, x i / χ = π i) ↔ ∀ i, x i = χ * π i := by
  simp only [div_eq_iff hχ.ne', mul_comm]

/-- J3: for nonnegative activities, the external member-sum instrument has
unit mass precisely at total activity χ. Finite additivity is the sum's;
this does not identify a separately named union thought with that sum. -/
theorem unit_mass_iff {χ : ℝ} (hχ : 0 < χ) (x : C → ℝ) :
    (∑ i, x i / χ) = 1 ↔ (∑ i, x i) = χ := by
  rw [← Finset.sum_div, div_eq_one_iff_eq hχ.ne']

/-- J4: exact settled calibration keeps the inactive branch for a zero
probability. A positive probability requires exactly its share plus g. -/
theorem settled_calibration_iff {χ p σ g : ℝ} (hχ : 0 < χ) (hp : 0 ≤ p)
    (J : C → ℝ) (i : C) :
    normalizedTarget σ g J i / χ = p ↔
      (if p = 0 then J i / pool σ J ≤ g else J i / pool σ J = g + χ * p) := by
  rw [div_eq_iff hχ.ne']
  unfold normalizedTarget
  by_cases hp0 : p = 0
  · simp [hp0]
  · rw [ite_eq_right hp0]
    have hpos : 0 < p * χ := mul_pos (lt_of_le_of_ne hp (Ne.symm hp0)) hχ
    constructor
    · intro h
      have ha : 0 < J i / pool σ J - g := by
        by_contra hn
        rw [max_eq_right (le_of_not_gt hn)] at h
        linarith
      rw [max_eq_left ha.le] at h
      nlinarith
    · intro h
      rw [max_eq_left (by nlinarith)]
      nlinarith

/-- J5: with m strictly positive calibrated alternatives and positive
unreported load, the total pool and capacity price follow by summing the
complete support requirements. No acquisition is asserted. -/
theorem positive_calibration_pool {χ g L P : ℝ} (hL : 0 < L) (hP : 0 < P)
    (π J : C → ℝ) (hπ : ∑ i, π i = 1)
    (hJ : ∀ i, J i = P * (g + χ * π i)) (htotal : P = L + ∑ i, J i) :
    χ + (Fintype.card C : ℝ) * g < 1 ∧
      P = L / (1 - (Fintype.card C : ℝ) * g - χ) := by
  have hs : (∑ i, J i) = P * ((Fintype.card C : ℝ) * g + χ) := by
    simp_rw [hJ]
    rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, hπ]
    simp
  rw [hs] at htotal
  have hden : 0 < 1 - (Fintype.card C : ℝ) * g - χ := by
    nlinarith
  refine ⟨by linarith, (eq_div_iff hden.ne').mpr ?_⟩
  nlinarith

/-- J6: starting from calibrated active supports, a later active read
matches the desired posterior exactly at the displayed signed write.
The target posterior is supplied by the declared joint information. -/
theorem posterior_write_iff {P P' χ g π π' J J' : ℝ}
    (hP' : P' ≠ 0) (hχ : χ ≠ 0) (hcal : J = P * (g + χ * π)) :
    (J' / P' - g) / χ = π' ↔
      J' - J = (g + χ * π) * (P' - P) + χ * P' * (π' - π) := by
  rw [div_eq_iff hχ, sub_eq_iff_eq_add, div_eq_iff hP']
  constructor <;> intro h <;> nlinarith

/-- J8, AS1.4, TX1.5: the complete pool's signed price in a finite
support change. This is an identity, so simultaneous returns are retained. -/
theorem share_change (J P dJ dP : ℝ) (hp : P ≠ 0) (hp' : P + dP ≠ 0) :
    (J + dJ) / (P + dP) - J / P = (P * dJ - J * dP) / (P * (P + dP)) := by
  field_simp
  ring

/-- RP1: rescaling every support and the background by the same positive
factor preserves every target. This is the support-scale algebra; transport
of a complete instance and its native records is a separate statement. -/
theorem scale_target {a : ℝ} (ha : a ≠ 0) (σ g : ℝ) (J : C → ℝ) (i : C) :
    normalizedTarget (a * σ) g (fun j ↦ a * J j) i = normalizedTarget σ g J i := by
  have hp : pool (a * σ) (fun j ↦ a * J j) = a * pool σ J := by
    simp [pool, Finset.mul_sum, mul_add]
  simp only [normalizedTarget, hp, mul_div_mul_left _ _ ha]

end
end MindFormal.SupportRead
