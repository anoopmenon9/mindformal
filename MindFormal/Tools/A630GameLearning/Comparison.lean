import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic

set_option linter.style.header false
set_option linter.style.longLine false

namespace MindFormal.A630GameLearning.Comparison
noncomputable section
open Set MeasureTheory
open scoped BigOperators

def presence (z : ℝ) : Fin 4 → ℝ := ![1/5-z, 1/5+z, 1/10, 1/10]
def squareSum (z : ℝ) : ℝ := 1/10 + 2*z^2
def rate (b : Fin 2) : ℝ := if b = 0 then 1 else 2
def delivered (b : Fin 2) : ℝ := if b = 0 then 1 else 1/8
def entering (i : Fin 4) (b : Fin 2) : ℝ := if i = 0 ∧ b = 0 then 1/20 else 0
def enteringProjection (z : ℝ) (b : Fin 2) : ℝ :=
  if b = 0 then presence z 0 / 20 else 0
def bank (z t : ℝ) (i : Fin 4) (b : Fin 2) : ℝ :=
  entering i b + presence z i * ((delivered b - enteringProjection z b) / squareSum z) *
    (1 - Real.exp (-rate b * squareSum z * t))
def dose (z t : ℝ) : ℝ :=
  ((1-presence z 0/20)*(1-Real.exp (-squareSum z*t)) -
    (1/8)*(1-Real.exp (-2*squareSum z*t))) / squareSum z
def gap (z : ℝ) : ℝ := -1/20 + 2*z*dose z 1
def integrand (z t : ℝ) : ℝ :=
  (99/100+z/20)*Real.exp (-squareSum z*t) - (1/4)*Real.exp (-2*squareSum z*t)

theorem squareSum_pos (z : ℝ) : 0 < squareSum z := by
  dsimp [squareSum]
  positivity

theorem squareSum_eq (z : ℝ) : (∑ i, presence z i ^ 2) = squareSum z := by
  norm_num [presence, Fin.sum_univ_succ, squareSum]
  ring

theorem enteringProjection_eq (z : ℝ) (b : Fin 2) :
    (∑ i, presence z i * entering i b) = enteringProjection z b := by
  fin_cases b <;> norm_num [entering, enteringProjection, presence, Fin.sum_univ_succ]
  ring

theorem bank_zero (z : ℝ) (i : Fin 4) (b : Fin 2) : bank z 0 i b = entering i b := by
  simp [bank]

theorem bank_projection (z t : ℝ) (b : Fin 2) :
    (∑ i, presence z i * bank z t i b) =
      enteringProjection z b + (delivered b - enteringProjection z b) *
        (1 - Real.exp (-rate b * squareSum z * t)) := by
  calc
    _ = (∑ i, presence z i * entering i b) +
        (∑ i, presence z i ^ 2) * ((delivered b - enteringProjection z b) / squareSum z) *
          (1 - Real.exp (-rate b * squareSum z * t)) := by
      simp only [bank, mul_add, Finset.sum_add_distrib, Finset.sum_mul]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = _ := by rw [enteringProjection_eq, squareSum_eq]; field_simp [(squareSum_pos z).ne']

/-- The complete four-content unsigned comparison solves III at both
element rates. The comparison itself is not asserted to be admitted. -/
theorem bank_III (z t : ℝ) (i : Fin 4) (b : Fin 2) :
    HasDerivAt (fun s ↦ bank z s i b)
      (rate b * presence z i * (delivered b - ∑ j, presence z j * bank z t j b)) t := by
  have he := (((hasDerivAt_id t).const_mul (-rate b * squareSum z)).exp)
  have h := (hasDerivAt_const t (entering i b)).add
    (((hasDerivAt_const t 1).sub he).const_mul
      (presence z i * ((delivered b - enteringProjection z b) / squareSum z)))
  convert h using 1
  · funext s
    simp only [bank, Pi.add_apply, Pi.sub_apply, id_eq]
  · rw [bank_projection]
    simp only [id_eq]
    field_simp [(squareSum_pos z).ne']
    ring

/-- G3 includes both primary carriers in the forecast. -/
theorem signed_bank (z t : ℝ) (i : Fin 4) :
    bank z t i 0 - bank z t i 1 = (if i = 0 then 1/20 else 0) + presence z i * dose z t := by
  by_cases h : i = 0 <;>
    (simp [bank, delivered, rate, enteringProjection, dose, entering, h]; ring)

/-- G4 is the actual signed comparison of the two output rivals. -/
theorem score_gap (z : ℝ) :
    (bank z 1 1 0 - bank z 1 1 1) - (bank z 1 0 0 - bank z 1 0 1) = gap z := by
  rw [signed_bank, signed_bank]
  norm_num [presence, gap]
  ring

theorem exp_bounds :
    112/1000 < 1-Real.exp (-(12/100 : ℝ)) ∧
    1-Real.exp (-(12/100 : ℝ)) < 114/1000 ∧
    212/1000 < 1-Real.exp (-(24/100 : ℝ)) ∧
    1-Real.exp (-(24/100 : ℝ)) < 214/1000 := by
  have h₁ := Real.exp_bound (x := -(12/100 : ℝ)) (n := 4) (by norm_num) (by norm_num)
  have h₂ := Real.exp_bound (x := -(24/100 : ℝ)) (n := 4) (by norm_num) (by norm_num)
  norm_num [Finset.sum_range_succ, Nat.factorial] at h₁ h₂
  rcases abs_le.mp h₁ with ⟨h₁a,h₁b⟩
  rcases abs_le.mp h₂ with ⟨h₂a,h₂b⟩
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

theorem endpoint_doses :
    7/10 < dose (1/10) 1 ∧ dose (1/10) 1 < 73/100 ∧
    69/100 < dose (-1/10) 1 ∧ dose (-1/10) 1 < 72/100 := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := exp_bounds
  norm_num [dose, presence, squareSum]
  constructor
  · linarith
  constructor
  · linarith
  constructor <;> linarith

theorem endpoint_gaps : 9/100 < gap (1/10) ∧ gap (-1/10) < -(188/1000) := by
  obtain ⟨h₁,_,h₂,_⟩ := endpoint_doses
  dsimp [gap]
  constructor <;> linarith

end
end MindFormal.A630GameLearning.Comparison
