import MindFormal.Example.PageReductions.FadingWord
import Mathlib.Algebra.Order.Field.GeomSum
set_option linter.style.header false

/-! A4's printed separation bound, with the full finite two-rate tail. -/
namespace MindFormal.PageReductions.Fading
noncomputable section
open Set
open scoped BigOperators

def kernel (L r v : ℝ) (a : ℕ) : ℝ :=
  L*((3/4)*(1/4:ℝ)^a-r*(1-v)*v^a)

theorem correction_bound {r v : ℝ} (hr : 0 ≤ r) (hr8 : r ≤ 1 / 8)
    (hv : 0 ≤ v) (hv4 : v ≤ 1 / 4) (a : ℕ) :
    0 ≤ r*(1-v)*v^a ∧ r*(1-v)*v^a ≤ (1/8)*(1/4:ℝ)^a := by
  have hv1 : 0 ≤ 1-v := by linarith
  have hrv : r*(1-v) ≤ 1/8 := by nlinarith [mul_nonneg hr hv]
  exact ⟨by positivity, mul_le_mul hrv (pow_le_pow_left₀ hv hv4 a)
    (pow_nonneg hv a) (by norm_num)⟩

theorem kernel_bounds {L r v : ℝ} (hL : 1 ≤ L) (hr : 0 ≤ r) (hr8 : r ≤ 1 / 8)
    (hv : 0 ≤ v) (hv4 : v ≤ 1 / 4) (a : ℕ) :
    0 ≤ kernel L r v a ∧ kernel L r v a ≤ L*(3/4)*(1/4:ℝ)^a := by
  have hc := correction_bound hr hr8 hv hv4 a
  have hq : 0 ≤ (1/4:ℝ)^a := by positivity
  have hL0 : 0 ≤ L := by linarith
  unfold kernel
  constructor
  · exact mul_nonneg hL0 (by linarith [hc.2])
  · nlinarith [mul_nonneg hL0 hc.1]

theorem kernel_tail {L r v : ℝ} (hL : 1 ≤ L) (hr : 0 ≤ r) (hr8 : r ≤ 1 / 8)
    (hv : 0 ≤ v) (hv4 : v ≤ 1 / 4) (a n : ℕ) :
    ∑ j ∈ Finset.Ico (a+1) n, kernel L r v j ≤ L*(1/4:ℝ)^(a+1) := by
  have hh : (∑ j ∈ Finset.Ico (a+1) n, (1/4:ℝ)^j) ≤
      (1/4:ℝ)^(a+1)/(1-1/4) := geom_sum_Ico_le_of_lt_one (by norm_num) (by norm_num)
  calc
    _ ≤ ∑ j ∈ Finset.Ico (a+1) n, L*(3/4)*(1/4:ℝ)^j :=
      Finset.sum_le_sum fun j _ ↦ (kernel_bounds hL hr hr8 hv hv4 j).2
    _ = L*(3/4)*(∑ j ∈ Finset.Ico (a+1) n, (1/4:ℝ)^j) := by rw [Finset.mul_sum]
    _ ≤ L*(3/4)*((1/4:ℝ)^(a+1)/(1-1/4)) :=
      mul_le_mul_of_nonneg_left hh (by linarith)
    _ = _ := by ring

/-- The most recent differing digit exceeds twice the entire older tail
by at least q^a/8. This retains the fast activity component in every weight. -/
theorem kernel_dominance {L r v : ℝ} (hL : 1 ≤ L) (hr : 0 ≤ r) (hr8 : r ≤ 1 / 8)
    (hv : 0 ≤ v) (hv4 : v ≤ 1 / 4) (a n : ℕ) :
    (1/4:ℝ)^a/8 ≤ kernel L r v a-2*∑ j ∈ Finset.Ico (a+1) n, kernel L r v j := by
  have hc := correction_bound hr hr8 hv hv4 a
  have htail := kernel_tail hL hr hr8 hv hv4 a n
  rw [pow_succ] at htail
  have hL0 : 0 ≤ L := by linarith
  have hh := mul_le_mul_of_nonneg_left hc.2 hL0
  have hq := mul_le_mul_of_nonneg_right hL (show 0 ≤ (1/4:ℝ)^a from by positivity)
  change (1/4:ℝ)^a/8 ≤ L*((3/4)*(1/4:ℝ)^a-r*(1-v)*v^a)-
    2*∑ j ∈ Finset.Ico (a+1) n, kernel L r v j
  nlinarith only [hh, htail, hq]

def digitCode (A : ℕ → ℝ) (n : ℕ) (d : ℕ → Fin 3) : ℝ :=
  (1/10)*∑ j ∈ Finset.range n, (d j).val*A j

/-- A4's finite geometric separation for all different ternary histories. -/
theorem digit_separation {L r v : ℝ} (hL : 1 ≤ L) (hr : 0 ≤ r) (hr8 : r ≤ 1 / 8)
    (hv : 0 ≤ v) (hv4 : v ≤ 1 / 4) (n : ℕ) (d e : ℕ → Fin 3)
    (hne : ∃ j < n, d j ≠ e j) :
    (1/80)*(1/4:ℝ)^(n-1) ≤ |digitCode (kernel L r v) n d-digitCode (kernel L r v) n e| := by
  let a := Nat.find hne
  have ha : a < n ∧ d a ≠ e a := Nat.find_spec hne
  have hbefore : ∀ j < a, d j = e j := by
    intro j hj
    by_contra h
    exact Nat.find_min hne hj ⟨hj.trans ha.1,h⟩
  let δ := fun j ↦ ((d j).val:ℝ)-(e j).val
  let A := kernel L r v
  have hA (j : ℕ) : 0 ≤ A j := (kernel_bounds hL hr hr8 hv hv4 j).1
  have hδ (j : ℕ) : |δ j| ≤ 2 := by
    dsimp [δ]
    have hd : (d j).val ≤ 2 := by omega
    have he : (e j).val ≤ 2 := by omega
    have hd' : ((d j).val:ℝ) ≤ 2 := by exact_mod_cast hd
    have he' : ((e j).val:ℝ) ≤ 2 := by exact_mod_cast he
    exact abs_le.mpr ⟨by linarith [show (0:ℝ) ≤ (d j).val from Nat.cast_nonneg _],
      by linarith [show (0:ℝ) ≤ (e j).val from Nat.cast_nonneg _]⟩
  have hδa : 1 ≤ |δ a| := by
    have hd := ha.2
    have hvals : (d a).val ≠ (e a).val := fun h ↦ hd (Fin.ext h)
    rcases lt_or_gt_of_ne hvals with h | h
    · have hh : ((d a).val:ℝ)+1 ≤ (e a).val := by exact_mod_cast h
      exact (by change 1 ≤ |((d a).val:ℝ)-(e a).val|; rw [abs_of_nonpos (by linarith)]; linarith)
    · have hh : ((e a).val:ℝ)+1 ≤ (d a).val := by exact_mod_cast h
      exact (by change 1 ≤ |((d a).val:ℝ)-(e a).val|; rw [abs_of_nonneg (by linarith)]; linarith)
  have hzero : ∑ j ∈ Finset.range a, δ j*A j = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    simp only [δ, hbefore j (Finset.mem_range.mp hj), sub_self, zero_mul]
  have hsplit : (∑ j ∈ Finset.range n, δ j*A j) =
      δ a*A a+∑ j ∈ Finset.Ico (a+1) n, δ j*A j := by
    rw [← Finset.sum_range_add_sum_Ico _ (Nat.succ_le_of_lt ha.1),
      Finset.sum_range_succ, hzero, zero_add]
  have htail : |∑ j ∈ Finset.Ico (a+1) n, δ j*A j| ≤
      2*∑ j ∈ Finset.Ico (a+1) n, A j := by
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    rw [abs_mul, abs_of_nonneg (hA j)]
    exact mul_le_mul_of_nonneg_right (hδ j) (hA j)
  have hlead : A a ≤ |δ a*A a| := by
    rw [abs_mul, abs_of_nonneg (hA a)]
    nlinarith [mul_le_mul_of_nonneg_right hδa (hA a)]
  have htri := abs_sub (∑ j ∈ Finset.range n, δ j*A j)
    (∑ j ∈ Finset.Ico (a+1) n, δ j*A j)
  rw [hsplit, add_sub_cancel_right] at htri
  have hdom := kernel_dominance hL hr hr8 hv hv4 a n
  have hsum : (1/4:ℝ)^a/8 ≤ |∑ j ∈ Finset.range n, δ j*A j| := by
    rw [hsplit]
    change (1/4:ℝ)^a/8 ≤ A a-2*∑ j ∈ Finset.Ico (a+1) n, A j at hdom
    linarith
  have hpow := pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/4)
    (by norm_num : (1/4:ℝ) ≤ 1) (show a ≤ n-1 by omega)
  have heq : digitCode A n d-digitCode A n e =
      (1/10)*∑ j ∈ Finset.range n, δ j*A j := by
    unfold digitCode
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    dsimp [δ]
    ring
  rw [heq, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 1/10)]
  linarith

end
end MindFormal.PageReductions.Fading
