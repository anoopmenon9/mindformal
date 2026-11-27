import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A699Shared
noncomputable section
open scoped BigOperators
variable {I : Type*} [Fintype I]

def IsLabelMass (p : I → ℝ) : Prop := (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1

theorem IsLabelMass.le_one {p : I → ℝ} (hp : IsLabelMass p) (i : I) : p i ≤ 1 :=
  (Finset.single_le_sum (fun j _ ↦ hp.1 j) (Finset.mem_univ i)).trans_eq hp.2

theorem two_le_sum (f : I → ℝ) (hf : ∀ i, 0 ≤ f i) (i j : I) (hij : i ≠ j) :
    f i + f j ≤ ∑ k, f k := by
  classical
  have hj : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm,Finset.mem_univ _⟩
  have h := Finset.single_le_sum (fun k _ ↦ hf k) hj
  have hs := Finset.sum_erase_add Finset.univ f (Finset.mem_univ i)
  linarith

theorem IsLabelMass.other {p : I → ℝ} (hp : IsLabelMass p) (i j : I) (hij : i ≠ j) :
    p i ≤ 1-p j := by
  have h := two_le_sum p hp.1 i j hij
  rw [hp.2] at h
  linarith

/-- Protected distinct labels have disagreement at least 1-2ε;
protected equal labels have disagreement at most 2ε. This applies to
the complete probability vector, including the missing label. -/
theorem protected_label_bounds {p q : I → ℝ} (hp : IsLabelMass p) (hq : IsLabelMass q)
    {ε : ℝ} (i j : I) (hpi : 1 - ε ≤ p i) (hqj : 1 - ε ≤ q j) :
    (i ≠ j → 1-2*ε ≤ 1-∑ k, p k*q k) ∧
    (i = j → 1-∑ k, p k*q k ≤ 2*ε) := by
  classical
  constructor
  · intro hij
    have hqi := hq.other i j hij
    have hrest : ∑ k ∈ Finset.univ.erase i, p k*q k ≤
        ∑ k ∈ Finset.univ.erase i, p k :=
      Finset.sum_le_sum fun k _ ↦ by nlinarith [hq.le_one k,hp.1 k]
    have hs := Finset.sum_erase_add Finset.univ (fun k ↦ p k*q k) (Finset.mem_univ i)
    have hps := Finset.sum_erase_add Finset.univ p (Finset.mem_univ i)
    rw [hp.2] at hps
    have hterm : p i*q i ≤ q i := by nlinarith [hp.le_one i,hq.1 i]
    linarith
  · rintro rfl
    have hs := Finset.single_le_sum (fun k _ ↦ mul_nonneg (hp.1 k) (hq.1 k))
      (Finset.mem_univ i)
    have hprod : 0 ≤ (1-p i)*(1-q i) := mul_nonneg
      (sub_nonneg.mpr (hp.le_one i)) (sub_nonneg.mpr (hq.le_one i))
    nlinarith

open Classical in
theorem label_l1_point {p : I → ℝ} (hp : IsLabelMass p) (i : I) :
    ∑ k, |p k - if k = i then 1 else 0| = 2*(1-p i) := by
  classical
  rw [← Finset.sum_erase_add Finset.univ
    (fun k ↦ |p k - if k = i then 1 else 0|) (Finset.mem_univ i)]
  have hrest : ∑ k ∈ Finset.univ.erase i, |p k - if k = i then 1 else 0| =
      ∑ k ∈ Finset.univ.erase i, p k := by
    apply Finset.sum_congr rfl
    intro k hk
    simp only [(Finset.mem_erase.mp hk).1,ite_false,sub_zero,abs_of_nonneg (hp.1 k)]
  rw [hrest]
  simp only [ite_true,abs_of_nonpos (sub_nonpos.mpr (hp.le_one i))]
  have hs := Finset.sum_erase_add Finset.univ p (Finset.mem_univ i)
  rw [hp.2] at hs
  linarith

/-- The excess score separates two protected distinct labels and is
small when both records concentrate on the same label. These are the
CC5 fine-loss bounds before averaging over a shared training history. -/
theorem protected_excess_bounds {p q : I → ℝ} (hp : IsLabelMass p) (hq : IsLabelMass q)
    {ε : ℝ} (hε : 0 ≤ ε) (hε2 : ε ≤ 1 / 2) (i j : I)
    (hpi : 1 - ε ≤ p i) (hqj : 1 - ε ≤ q j) :
    (i ≠ j → (1-2*ε)^2 ≤ (∑ k, (p k-q k)^2)/2) ∧
    (i = j → (∑ k, (p k-q k)^2)/2 ≤ 8*ε^2) := by
  classical
  constructor
  · intro hij
    have hqi := hq.other i j hij
    have hpj := hp.other j i hij.symm
    have hi : (1-2*ε)^2 ≤ (p i-q i)^2 := by nlinarith
    have hj : (1-2*ε)^2 ≤ (p j-q j)^2 := by nlinarith
    have hs := two_le_sum (fun k ↦ (p k-q k)^2) (fun k ↦ sq_nonneg _) i j hij
    linarith
  · rintro rfl
    have htri : ∑ k, |p k-q k| ≤
        (∑ k, |p k-if k=i then 1 else 0|) + (∑ k, |q k-if k=i then 1 else 0|) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro k _
      simpa only [abs_sub_comm (if k=i then 1 else 0) (q k)] using
        abs_sub_le (p k) (if k=i then 1 else 0) (q k)
    rw [label_l1_point hp i,label_l1_point hq i] at htri
    have hl1 : ∑ k, |p k-q k| ≤ 4*ε := by linarith
    have hs := Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ)
      (f := fun k ↦ |p k-q k|) (fun k _ ↦ abs_nonneg _)
    simp only [sq_abs] at hs
    have hnon : 0 ≤ ∑ k, |p k-q k| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    nlinarith

end
end MindFormal.A699Shared
