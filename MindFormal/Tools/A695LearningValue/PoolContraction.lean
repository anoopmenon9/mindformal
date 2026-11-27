import MindFormal.Tools.A695LearningValue.FixedContraction
import Mathlib

set_option linter.style.header false
set_option linter.style.longLine false

namespace MindFormal.A695LearningValue
noncomputable section
open Set

/-- Aggregate activity, shared-associate activity, and tested source. -/
def pool3 (A : ℝ) (z : Fin 3 → ℝ) : ℝ := 1 + A + 11 / 10 + 2 * z 0

def associate3 (A k : ℝ) (z : Fin 3 → ℝ) : ℝ :=
  max ((k * z 0 + (2 - k) * z 1) / pool3 A z - (3 / 50) * k) 0

def target3 (A k : ℝ) (z : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![(A + 11 / 10) / pool3 A z - 3 / 25 + associate3 A k z,
    associate3 A k z, A / pool3 A z - 3 / 50]

def region3 (A k : ℝ) : Set (Fin 3 → ℝ) :=
  {z | 0 ≤ z 0 ∧ z 1 ∈ Icc 0 k ∧ 7 / 2 ≤ pool3 A z}

/-- The associate target has a positive two-coordinate divided difference.
This retains the denominator's dependence on the entire aggregate pool. -/
theorem associate3_lipschitz {A k : ℝ} (hA : 19 / 20 ≤ A)
    (hk0 : 0 ≤ k) (hk2 : k ≤ 2) (hk : k = 0 ∨ 1 ≤ k)
    {z w : Fin 3 → ℝ} (hz : z ∈ region3 A k) (hw : w ∈ region3 A k) :
    |associate3 A k z - associate3 A k w| ≤ (4 / 7) * ‖z - w‖ := by
  let P := pool3 A z
  let Q := pool3 A w
  let base := 1 + A + 11 / 10
  have hP : 0 < P := by dsimp [P]; linarith [hz.2.2]
  have hQ : 0 < Q := by dsimp [Q]; linarith [hw.2.2]
  have hPQ : 0 < P * Q := mul_pos hP hQ
  have hb : 3 ≤ base := by dsimp [base]; linarith
  have hbQ : base ≤ Q := by dsimp [base, Q, pool3]; linarith [hw.1]
  have hk' : 0 ≤ 2 - k := sub_nonneg.mpr hk2
  have hn0 : 0 ≤ k * base - 2 * (2 - k) * w 1 := by
    rcases hk with rfl | hk
    · have he : w 1 = 0 := le_antisymm hw.2.1.2 hw.2.1.1
      simp [he]
    · have hmul := mul_le_mul_of_nonneg_right (show 2 - k ≤ 1 by linarith) hw.2.1.1
      have hb' := mul_le_mul_of_nonneg_left hb hk0
      nlinarith [hw.2.1.2]
  have hnQ : k * base - 2 * (2 - k) * w 1 ≤ k * Q := by
    have hh := mul_le_mul_of_nonneg_left hbQ hk0
    have hh' := mul_nonneg hk' hw.2.1.1
    nlinarith
  let a := (k * base - 2 * (2 - k) * w 1) / (P * Q)
  let b := (2 - k) / P
  have ha0 : 0 ≤ a := div_nonneg hn0 hPQ.le
  have hb0 : 0 ≤ b := div_nonneg hk' hP.le
  have ha : a ≤ k / P := by
    calc
      a ≤ k * Q / (P * Q) := div_le_div_of_nonneg_right hnQ hPQ.le
      _ = k / P := by field
  have hab : a + b ≤ 4 / 7 := by
    calc
      a + b ≤ k / P + (2 - k) / P := add_le_add ha le_rfl
      _ = 2 / P := by ring
      _ ≤ 4 / 7 := (div_le_iff₀ hP).mpr (by dsimp [P]; linarith [hz.2.2])
  have he : (k * z 0 + (2 - k) * z 1) / P - (k * w 0 + (2 - k) * w 1) / Q =
      a * (z 0 - w 0) + b * (z 1 - w 1) := by
    dsimp only [a, b]
    field_simp
    dsimp [P, Q, pool3, base]
    ring
  have hcoord (i : Fin 3) : |z i - w i| ≤ ‖z - w‖ := by
    simpa only [Real.norm_eq_abs, Pi.sub_apply] using norm_le_pi_norm (z - w) i
  calc
    _ ≤ |((k * z 0 + (2 - k) * z 1) / P - (3 / 50) * k) -
        ((k * w 0 + (2 - k) * w 1) / Q - (3 / 50) * k)| :=
      abs_max_sub_max_le_abs _ _ 0
    _ = |a * (z 0 - w 0) + b * (z 1 - w 1)| := by rw [sub_sub_sub_cancel_right, he]
    _ ≤ |a * (z 0 - w 0)| + |b * (z 1 - w 1)| := abs_add_le _ _
    _ = a * |z 0 - w 0| + b * |z 1 - w 1| := by
      rw [abs_mul, abs_mul, abs_of_nonneg ha0, abs_of_nonneg hb0]
    _ ≤ a * ‖z - w‖ + b * ‖z - w‖ := add_le_add
      (mul_le_mul_of_nonneg_left (hcoord 0) ha0) (mul_le_mul_of_nonneg_left (hcoord 1) hb0)
    _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_right hab (norm_nonneg (z - w))]

theorem pool3_constant_lipschitz {A c : ℝ} (hc0 : 0 ≤ c) (hc : c ≤ 217 / 100)
    {z w : Fin 3 → ℝ} (hz : 7 / 2 ≤ pool3 A z) (hw : 7 / 2 ≤ pool3 A w) :
    |c / pool3 A z - c / pool3 A w| ≤ (434 / 1225) * ‖z - w‖ := by
  have hP : 0 < pool3 A z := by linarith
  have hQ : 0 < pool3 A w := by linarith
  have hPQ : 0 < pool3 A z * pool3 A w := mul_pos hP hQ
  have hprod : 49 / 4 ≤ pool3 A z * pool3 A w := by nlinarith
  have hratio : 2 * c / (pool3 A z * pool3 A w) ≤ 434 / 1225 :=
    (div_le_iff₀ hPQ).mpr (by nlinarith)
  have he : c / pool3 A z - c / pool3 A w =
      -(2 * c / (pool3 A z * pool3 A w)) * (z 0 - w 0) := by
    field_simp
    dsimp [pool3]
    ring
  rw [he, abs_mul, abs_neg, abs_of_nonneg (div_nonneg (by linarith) hPQ.le)]
  have hcoord : |z 0 - w 0| ≤ ‖z - w‖ := by
    simpa only [Real.norm_eq_abs, Pi.sub_apply] using norm_le_pi_norm (z - w) 0
  exact mul_le_mul hratio hcoord (abs_nonneg _) (by norm_num)

/-- The target map's .93 bound gives a .07 contraction for its full ODE.
The reached pool and the equilibrium pool both satisfy this same estimate. -/
theorem target3_lipschitz {A k : ℝ} (hA : A ∈ Icc (19 / 20 : ℝ) (107 / 100))
    (hk0 : 0 ≤ k) (hk2 : k ≤ 2) (hk : k = 0 ∨ 1 ≤ k)
    {z w : Fin 3 → ℝ} (hz : z ∈ region3 A k) (hw : w ∈ region3 A k) :
    ‖target3 A k z - target3 A k w‖ ≤ (93 / 100) * ‖z - w‖ := by
  have hs := associate3_lipschitz hA.1 hk0 hk2 hk hz hw
  have hx := pool3_constant_lipschitz (c := A + 11 / 10) (by linarith [hA.1])
    (by linarith [hA.2]) hz.2.2 hw.2.2
  have ht := pool3_constant_lipschitz (c := A) (by linarith [hA.1])
    (by linarith [hA.2]) hz.2.2 hw.2.2
  apply (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ (93 / 100 : ℝ) * ‖z - w‖)).mpr
  intro i
  rw [Real.norm_eq_abs]
  fin_cases i
  · have he : (target3 A k z - target3 A k w) 0 =
        ((A + 11 / 10) / pool3 A z - (A + 11 / 10) / pool3 A w) +
          (associate3 A k z - associate3 A k w) := by simp [target3]; ring
    change |(target3 A k z - target3 A k w) 0| ≤ _
    rw [he]
    exact (abs_add_le _ _).trans (by nlinarith [norm_nonneg (z - w)])
  · change |associate3 A k z - associate3 A k w| ≤ _
    nlinarith [norm_nonneg (z - w)]
  · change |(A / pool3 A z - 3 / 50) - (A / pool3 A w - 3 / 50)| ≤ _
    rw [sub_sub_sub_cancel_right]
    nlinarith [norm_nonneg (z - w)]

end
end MindFormal.A695LearningValue
