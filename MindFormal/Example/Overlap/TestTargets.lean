import MindFormal.Example.Overlap.MainBank
import MindFormal.Equations.TargetLipschitz
set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false

/-! Complete activity-target mismatch during a held-matrix comparison.
The actual drive, residue, value writer and native pulse remain live. -/
namespace MindFormal.OverlapSource
noncomputable section
open Set
open scoped BigOperators

def heldRaw (B : Bank) (u x : Fin 18 → ℝ) (i : Fin 18) : ℝ :=
  u i+∑ j, B.matrix i j*x j

def heldTarget (B : Bank) (u x : Fin 18 → ℝ) (i : Fin 18) : ℝ :=
  normalizedTarget 1 gate (fun j ↦ max (heldRaw B u x j) 0) i

theorem prediction_error (B : Bank) {z : State} {y : Fin 18 → ℝ}
    (hz : PhysicalMindState z) (hx : ∀ i, mindActivity z i ≤ 1)
    (hW : ∀ l, |mindRelation z (receiver l) (sender l)-B.weight l| ≤ gamma)
    (i : Fin 18) :
    |prediction z i-∑ j, B.matrix i j*y j| ≤
      n*gamma+n*K*‖mindActivity z-y‖ := by
  have hterm (j : Fin 18) :
      |mindRelation z i j*mindActivity z j-B.matrix i j*y j| ≤
        gamma+K*‖mindActivity z-y‖ := by
    have hw : |mindRelation z i j-B.matrix i j| ≤ gamma := by
      simpa only [Bank.matrix,(edge_decode i j).1,(edge_decode i j).2] using hW (edgeIndex i j)
    have hb : |B.matrix i j| ≤ K := by
      change |B.weight (edgeIndex i j)| ≤ K
      rw [abs_of_nonneg (B.nonnegative _)]
      exact (B.capped _).trans (by norm_num [K])
    have he : |mindActivity z j-y j| ≤ ‖mindActivity z-y‖ := by
      simpa only [Real.norm_eq_abs,Pi.sub_apply] using norm_le_pi_norm (mindActivity z-y) j
    calc
      _ = |(mindRelation z i j-B.matrix i j)*mindActivity z j+
          B.matrix i j*(mindActivity z j-y j)| := by congr 1; ring
      _ ≤ |(mindRelation z i j-B.matrix i j)*mindActivity z j|+
          |B.matrix i j*(mindActivity z j-y j)| := abs_add_le _ _
      _ ≤ gamma*1+K*‖mindActivity z-y‖ := by
        rw [abs_mul,abs_mul,abs_of_nonneg (hz.1 j)]
        exact add_le_add (mul_le_mul hw (hx j) (hz.1 j) gamma_pos.le)
          (mul_le_mul hb he (abs_nonneg _) (by norm_num [K]))
      _ = _ := by ring
  calc
    _ = |∑ j, (mindRelation z i j*mindActivity z j-B.matrix i j*y j)| := by
      rw [Finset.sum_sub_distrib]; rfl
    _ ≤ ∑ j, |mindRelation z i j*mindActivity z j-B.matrix i j*y j| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : Fin 18, (gamma+K*‖mindActivity z-y‖) := Finset.sum_le_sum fun j _ ↦ hterm j
    _ = _ := by norm_num [n]; ring

theorem raw_test_error (B : Bank) {u q : Fin 18 → ℝ} {z : State} {y : Fin 18 → ℝ}
    (hz : PhysicalMindState z) (hx : ∀ i, mindActivity z i ≤ 1)
    (hr : ∀ i, mindTrace z i () ≤ 1) (hq : ∀ i, q i ∈ Icc (0 : ℝ) 1)
    (hW : ∀ l, |mindRelation z (receiver l) (sender l)-B.weight l| ≤ gamma)
    (i : Fin 18) :
    |raw u q z i-heldRaw B u y i| ≤ 3*a+n*gamma+n*K*‖mindActivity z-y‖ := by
  have hd := drive_bounds (u := u i) (hq i) (mindValue z i)
  have hd' : |drive (u i) (q i) (mindValue z i)-u i| ≤ 2*a :=
    abs_le.mpr ⟨by linarith,by linarith⟩
  have hr' : |a*mindTrace z i ()| ≤ a := by
    rw [abs_mul,abs_of_nonneg a_pos.le,abs_of_nonneg (hz.2 i ())]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (hr i) a_pos.le
  have hp := prediction_error B hz hx hW (y := y) i
  calc
    _ = |(drive (u i) (q i) (mindValue z i)-u i)+a*mindTrace z i ()+
        (prediction z i-∑ j, B.matrix i j*y j)| := by unfold raw heldRaw; congr 1; ring
    _ ≤ |drive (u i) (q i) (mindValue z i)-u i|+|a*mindTrace z i ()|+
        |prediction z i-∑ j, B.matrix i j*y j| :=
      (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ 3*a+n*gamma+n*K*‖mindActivity z-y‖ := by linarith

/-- The whole eighteen-content normalizer is paid. No value bound or
particular attention history is assumed. -/
theorem target_test_error (B : Bank) {u q : Fin 18 → ℝ} {z : State} {y : Fin 18 → ℝ}
    (hz : PhysicalMindState z) (hx : ∀ i, mindActivity z i ≤ 1)
    (hr : ∀ i, mindTrace z i () ≤ 1) (hq : ∀ i, q i ∈ Icc (0 : ℝ) 1)
    (hW : ∀ l, |mindRelation z (receiver l) (sender l)-B.weight l| ≤ gamma)
    (i : Fin 18) :
    |fullTarget u q z i-heldTarget B u y i| ≤
      n*(3*a+n*gamma)+n^2*K*‖mindActivity z-y‖ := by
  have hh := normalizedTarget_lipschitz (g := gate) (by norm_num : (0 : ℝ) < 1)
    (fun j ↦ max (raw u q z j) 0) (fun j ↦ max (heldRaw B u y j) 0)
    (fun j ↦ le_max_right _ _) (fun j ↦ le_max_right _ _) i
  change |fullTarget u q z i-heldTarget B u y i| ≤ _ at hh
  simp only [one_div,inv_one,one_mul] at hh
  have hs : (∑ j : Fin 18, |max (raw u q z j) 0-max (heldRaw B u y j) 0|) ≤
      n*(3*a+n*gamma)+n^2*K*‖mindActivity z-y‖ := by
    calc
      _ ≤ ∑ _ : Fin 18, (3*a+n*gamma+n*K*‖mindActivity z-y‖) :=
        Finset.sum_le_sum fun j _ ↦ (abs_max_sub_max_le_abs _ _ 0).trans
          (raw_test_error B hz hx hr hq hW j)
      _ = _ := by norm_num [n]; ring
  exact hh.trans hs

end
end MindFormal.OverlapSource
