import MindFormal.Tools.A617Judgment.EpisodeMomentEquations
set_option linter.style.header false

/-! The closed finite matrices in NC1 (N2), identified with the actual
polynomial averages computed by the centered inverse. -/
namespace MindFormal.A617Judgment.Episodes
noncomputable section
open Matrix Finset
open scoped BigOperators
variable {I : Type*} [Fintype I] [DecidableEq I]

/-- World/trace moment K. -/
def crossMoment (G : Generator I) (d : I → ℝ) (ν rate A : ℝ) : Matrix I I ℝ :=
  fun i j ↦ A*d i*(G.resolvent rate*G.resolvent ν) i j
/-- Activity second moment V. -/
def activityMoment (G : Generator I) (d : I → ℝ) (ν A : ℝ) : Matrix I I ℝ :=
  fun i j ↦ A^2/2*(d i*G.resolvent ν i j+d j*G.resolvent ν j i)
/-- Trace/activity cross moment H. -/
def traceMoment (G : Generator I) (d : I → ℝ) (ν rate A : ℝ) : Matrix I I ℝ :=
  fun i j ↦ (rate*activityMoment G d ν A i j+ν*A*crossMoment G d ν rate A i j)/(rate+ν)

theorem crossMoment_matrix (G : Generator I) (d : I → ℝ) (ν rate A : ℝ) :
    crossMoment G d ν rate A = A • (diagonal d*G.resolvent rate*G.resolvent ν) := by
  ext i j
  simp only [crossMoment,Matrix.smul_apply,smul_eq_mul,Matrix.mul_assoc,Matrix.diagonal_mul]
  ring

theorem activityMoment_matrix (G : Generator I) (d : I → ℝ) (ν A : ℝ) :
    activityMoment G d ν A = (A^2/2) •
      (diagonal d*G.resolvent ν+(G.resolvent ν)ᵀ*diagonal d) := by
  ext i j
  simp [activityMoment,Matrix.diagonal_mul,Matrix.mul_diagonal,mul_comm]

theorem traceMoment_matrix (G : Generator I) (d : I → ℝ) (ν rate A : ℝ) :
    traceMoment G d ν rate A = (rate+ν)⁻¹ •
      (rate • activityMoment G d ν A+(ν*A) • crossMoment G d ν rate A) := by
  ext i j
  simp [traceMoment,div_eq_mul_inv,mul_comm]

namespace Quadratic

theorem average_r_indicator_cross (G : Generator I) (d : I → ℝ) {ν rate A : ℝ}
    (hν : 0 < ν) (hrate : 0 < rate) (i j : I) :
    average G d ν rate A (rPolynomial i (Pi.single j 1)) = crossMoment G d ν rate A i j :=
  average_r_indicator G d hν hrate i j

theorem average_xx (G : Generator I) (d : I → ℝ) (hd : d ᵥ* G.Q = 0)
    {ν rate A : ℝ} (hν : 0 < ν) (hrate : 0 < rate) (i j : I) :
    average G d ν rate A (xxPolynomial i j 1) = activityMoment G d ν A i j := by
  have he := xx_balance G d hd (A := A) hν hrate i j
  rw [average_x_indicator,average_x_indicator] at he
  apply mul_left_cancel₀ (ne_of_gt (mul_pos (by norm_num : (0 : ℝ) < 2) hν))
  dsimp [activityMoment]
  linear_combination he

theorem average_rx (G : Generator I) (d : I → ℝ) (hd : d ᵥ* G.Q = 0)
    {ν rate A : ℝ} (hν : 0 < ν) (hrate : 0 < rate) (i j : I) :
    average G d ν rate A (rxPolynomial i j 1) = traceMoment G d ν rate A i j := by
  have he := rx_balance G d hd (A := A) hν hrate i j
  rw [average_xx G d hd hν hrate,average_r_indicator_cross G d hν hrate] at he
  dsimp only [traceMoment]
  apply (eq_div_iff (ne_of_gt (add_pos hrate hν))).mpr
  simpa only [mul_comm] using he

theorem average_rr (G : Generator I) (d : I → ℝ) (hd : d ᵥ* G.Q = 0)
    {ν rate A : ℝ} (hν : 0 < ν) (hrate : 0 < rate) (i j : I) :
    average G d ν rate A (rrPolynomial i j 1) =
      (traceMoment G d ν rate A i j+traceMoment G d ν rate A j i)/2 := by
  have he := rr_balance G d hd (A := A) hν hrate i j
  rw [average_rx G d hd hν hrate,average_rx G d hd hν hrate] at he
  apply mul_left_cancel₀ (ne_of_gt hrate)
  linear_combination he/2

end Quadratic
end
end MindFormal.A617Judgment.Episodes
