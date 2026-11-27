import Mathlib

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A641Practice
noncomputable section

/-- a is the number of presented factors times their common held link;
U is floor plus all held supports other than the consequence itself. -/
def queryRaw (U a g z : ℝ) : ℝ :=
  (-(U+a*g)+Real.sqrt ((U-a*g)^2+4*a*z))/2

theorem query_discriminant {U a g z : ℝ} (hU : 0 < U) (ha : 0 ≤ a)
    (hg : 0 ≤ g) (hz : g*U < z) : 0 ≤ (U-a*g)^2+4*a*z := by
  have hz0 : 0 < z := lt_of_le_of_lt (mul_nonneg hg hU.le) hz
  positivity

theorem query_raw_nonnegative {U a g z : ℝ} (hU : 0 < U) (ha : 0 ≤ a)
    (hg : 0 ≤ g) (hz : g*U < z) : 0 ≤ queryRaw U a g z := by
  have hd := query_discriminant hU ha hg hz
  have hs := Real.sq_sqrt hd
  have hsn := Real.sqrt_nonneg ((U-a*g)^2+4*a*z)
  have hm : 0 ≤ a*(z-g*U) := mul_nonneg ha (sub_pos.mpr hz).le
  have ht : 0 < U+a*g := by positivity
  dsimp only [queryRaw]
  nlinarith

theorem query_raw_polynomial {U a g z : ℝ} (hU : 0 < U) (ha : 0 ≤ a)
    (hg : 0 ≤ g) (hz : g*U < z) :
    (queryRaw U a g z)^2+(U+a*g)*queryRaw U a g z+a*(g*U-z)=0 := by
  have hs := Real.sq_sqrt (query_discriminant hU ha hg hz)
  dsimp only [queryRaw]
  nlinarith only [hs]

theorem query_raw_fixed {U a g z : ℝ} (hU : 0 < U) (ha : 0 ≤ a)
    (hg : 0 ≤ g) (hz : g*U < z) :
    queryRaw U a g z = a*max (z/(U+queryRaw U a g z)-g) 0 ∧
    0 ≤ z/(U+queryRaw U a g z)-g := by
  have hn := query_raw_nonnegative hU ha hg hz
  have hp := query_raw_polynomial hU ha hg hz
  have hd : 0 < U+queryRaw U a g z := by linarith
  have he : queryRaw U a g z = a*(z/(U+queryRaw U a g z)-g) := by
    field_simp [hd.ne']
    nlinarith only [hp]
  have hx : 0 ≤ z/(U+queryRaw U a g z)-g := by
    by_cases ha0 : a=0
    · have hq : queryRaw U a g z=0 := by simpa only [ha0, zero_mul] using he
      rw [hq, add_zero, sub_nonneg, le_div_iff₀ hU]
      exact hz.le
    · have hap : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
      nlinarith only [he, hn, hap]
  exact ⟨by rw [max_eq_left hx]; exact he, hx⟩

theorem query_response_antitone {U a g z : ℝ} (hU : 0 < U) (ha : 0 ≤ a)
    (hz : 0 ≤ z) {q r : ℝ} (hq : 0 ≤ q) (hqr : q ≤ r) :
    a*max (z/(U+r)-g) 0 ≤ a*max (z/(U+q)-g) 0 := by
  apply mul_le_mul_of_nonneg_left _ ha
  apply max_le_max_right 0
  exact sub_le_sub_right (div_le_div_of_nonneg_left hz (by linarith) (by linarith)) g

theorem query_fixed_unique {U a g z : ℝ} (hU : 0 < U) (ha : 0 ≤ a)
    (hg : 0 ≤ g) (hz : g*U < z) {q : ℝ} (hq : 0 ≤ q)
    (he : q = a*max (z/(U+q)-g) 0) : q = queryRaw U a g z := by
  have hn := query_raw_nonnegative hU ha hg hz
  have hr := (query_raw_fixed hU ha hg hz).1
  have hz0 : 0 ≤ z := (mul_nonneg hg hU.le).trans hz.le
  rcases lt_trichotomy q (queryRaw U a g z) with h|h|h
  · have hd := query_response_antitone (g := g) hU ha hz0 hq h.le
    rw [← hr, ← he] at hd
    linarith
  · exact h
  · have hd := query_response_antitone (g := g) hU ha hz0 hn h.le
    rw [← he, ← hr] at hd
    linarith

theorem query_clipped_fixed {U a g z : ℝ} (hU : 0 < U)
    (hg : 0 ≤ g) (hz : z ≤ g*U) {q : ℝ} (hq : 0 ≤ q)
    (he : q = a*max (z/(U+q)-g) 0) : q=0 := by
  have hd : 0 < U+q := by linarith
  have hs : z/(U+q)-g ≤ 0 := by
    rw [sub_nonpos, div_le_iff₀ hd]
    nlinarith
  rw [max_eq_right hs, mul_zero] at he
  exact he

/-- Full-pool support at the bar, including the consequence's own raw
input in its denominator. The fixed-point condition is a support balance,
not an assumption that the requested bar is attained. -/
theorem query_support_test {U a g z α q : ℝ} (hU : 0 < U) (ha : 0 ≤ a)
    (hg : 0 ≤ g) (hz : 0 ≤ z) (hα : 0 < α) (hθ : g+α < 1)
    (hq : 0 ≤ q) (he : q = a*max (z/(U+q)-g) 0) :
    α < max (q/(U+q)-g) 0 ↔
      0 < a*max ((1-(g+α))*z/U-g) 0-(g+α)*U/(1-(g+α)) := by
  let star := (g+α)*U/(1-(g+α))
  have hs : 0 ≤ star := div_nonneg (mul_nonneg (by linarith) hU.le) (by linarith)
  have hd : 0 < U+q := by linarith
  have hbar : α < max (q/(U+q)-g) 0 ↔ star < q := by
    rw [lt_max_iff, or_iff_left (not_lt.mpr hα.le)]
    have ht : 0 < 1-(g+α) := by linarith
    dsimp only [star]
    rw [div_lt_iff₀ ht]
    have heq : α < q/(U+q)-g ↔ g+α < q/(U+q) := by constructor <;> intro h <;> linarith
    rw [heq, lt_div_iff₀ hd]
    constructor <;> intro h <;> nlinarith
  have hstar : z/(U+star) = (1-(g+α))*z/U := by
    dsimp only [star]
    field_simp [hU.ne', (show 1-(g+α) ≠ 0 by linarith)]
    ring
  rw [hbar]
  change star < q ↔ 0 < a*max ((1-(g+α))*z/U-g) 0-star
  constructor
  · intro h
    have ht := query_response_antitone (g := g) hU ha hz hs h.le
    rw [← he, hstar] at ht
    linarith
  · intro h
    by_contra hn
    have ht := query_response_antitone (g := g) hU ha hz hq (not_lt.mp hn)
    rw [← he, hstar] at ht
    linarith

def queryRequirement (L z g θ J : ℝ) : ℝ :=
  θ*(L+J*z)^2/((1-θ)*J*((1-θ)*z-g*(L+J*z)))

def queryTurning (L z g θ : ℝ) : ℝ :=
  L*((1-θ)*z-g*L)/(z*((1-θ)*z+g*L))

end
end MindFormal.A641Practice
