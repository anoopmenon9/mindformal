import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic

set_option linter.style.header false

namespace MindFormal.A695LearningValue.PriceStatistics
noncomputable section
open scoped BigOperators

variable {L : Type*} [Fintype L]
attribute [local instance] Classical.decEq Classical.propDecidable

/-- The label type includes the no-arrival label. Thus mass is one,
including failures to reach any concept before the common deadline. -/
structure Law (L : Type*) [Fintype L] where
  mass : L → ℝ
  nonnegative : ∀ i, 0 ≤ mass i
  total : ∑ i, mass i = 1

def dot (p q : Law L) : ℝ := ∑ i, p.mass i*q.mass i
def distinction (p q : Law L) : ℝ := 1-dot p q
def excess (p q : Law L) : ℝ := (∑ i, (p.mass i-q.mass i)^2)/2

theorem mass_le_one (p : Law L) (i : L) : p.mass i ≤ 1 := by
  rw [← p.total]
  exact Finset.single_le_sum (fun j _ ↦ p.nonnegative j) (Finset.mem_univ i)

theorem pair_le_sum (f : L → ℝ) (hf : ∀ i, 0 ≤ f i) {a b : L}
    (hab : a ≠ b) : f a+f b ≤ ∑ i, f i := by
  have h := Finset.sum_le_sum_of_subset_of_nonneg
    (show ({a,b} : Finset L) ⊆ Finset.univ from Finset.subset_univ _)
    (fun i _ _ ↦ hf i)
  simpa [Finset.sum_pair hab] using h

theorem other_mass (p : Law L) {a b : L} (hab : a ≠ b) :
    p.mass a ≤ 1-p.mass b := by
  have h := pair_le_sum p.mass p.nonnegative hab
  rw [p.total] at h
  linarith

theorem dot_nonnegative (p q : Law L) : 0 ≤ dot p q :=
  Finset.sum_nonneg fun i _ ↦ mul_nonneg (p.nonnegative i) (q.nonnegative i)

theorem dot_le_one (p q : Law L) : dot p q ≤ 1 := by
  calc
    _ ≤ ∑ i, p.mass i*1 := Finset.sum_le_sum fun i _ ↦
      mul_le_mul_of_nonneg_left (mass_le_one q i) (p.nonnegative i)
    _ = 1 := by simp [p.total]

theorem distinction_difference (p₀ q₀ p₁ q₁ : Law L) :
    distinction p₁ q₁-distinction p₀ q₀=dot p₀ q₀-dot p₁ q₁ := by
  unfold distinction
  ring

theorem distinction_equal_iff (p₀ q₀ p₁ q₁ : Law L) :
    distinction p₁ q₁=distinction p₀ q₀ ↔ dot p₁ q₁=dot p₀ q₀ := by
  unfold distinction
  constructor <;> intro h <;> linarith

theorem excess_zero_iff (p q : Law L) : excess p q=0 ↔ p.mass=q.mass := by
  constructor
  · intro h
    have hs : (∑ i, (p.mass i-q.mass i)^2)=0 := by
      unfold excess at h
      linarith
    funext i
    have hi := Finset.single_le_sum (s:=Finset.univ)
      (f:=fun i ↦ (p.mass i-q.mass i)^2)
      (fun j _ ↦ sq_nonneg _) (Finset.mem_univ i)
    rw [hs] at hi
    nlinarith [sq_nonneg (p.mass i-q.mass i)]
  · intro h
    simp [excess,h]

theorem distinct_labels (p q : Law L) {ε : ℝ} (he : ε ≤ 1 / 2)
    {a b : L} (hab : a ≠ b) (hp : 1 - ε ≤ p.mass a) (hq : 1 - ε ≤ q.mass b) :
    1-2*ε ≤ distinction p q ∧ (1-2*ε)^2 ≤ excess p q := by
  have hqa : q.mass a ≤ ε := by linarith [other_mass q hab]
  have hpb : p.mass b ≤ ε := by linarith [other_mass p hab.symm]
  have hd : dot p q ≤ (1-p.mass a)+q.mass a := by
    unfold dot
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ a)]
    have hs : (∑ i ∈ Finset.univ.erase a, p.mass i*q.mass i) ≤
        ∑ i ∈ Finset.univ.erase a, p.mass i := by
      apply Finset.sum_le_sum
      intro i _
      exact mul_le_of_le_one_right (p.nonnegative i) (mass_le_one q i)
    have ht := Finset.sum_erase_add Finset.univ p.mass (Finset.mem_univ a)
    rw [p.total] at ht
    have ha := mul_le_of_le_one_left (q.nonnegative a) (mass_le_one p a)
    linarith
  have ha : 1-2*ε ≤ p.mass a-q.mass a := by linarith
  have hb : 1-2*ε ≤ q.mass b-p.mass b := by linarith
  have h0 : 0 ≤ 1-2*ε := by linarith
  have hsa : (1-2*ε)^2 ≤ (p.mass a-q.mass a)^2 := by nlinarith
  have hsb : (1-2*ε)^2 ≤ (p.mass b-q.mass b)^2 := by nlinarith
  have hsum := pair_le_sum (fun i ↦ (p.mass i-q.mass i)^2)
    (fun _ ↦ sq_nonneg _) hab
  unfold distinction excess
  constructor <;> linarith

theorem distance_to_atom (p : Law L) (a : L) :
    (∑ i, |p.mass i-(if i=a then 1 else 0)|)=2*(1-p.mass a) := by
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ a)]
  have he : (∑ i ∈ Finset.univ.erase a, |p.mass i-(if i=a then 1 else 0)|)=
      ∑ i ∈ Finset.univ.erase a, p.mass i := by
    apply Finset.sum_congr rfl
    intro i hi
    simp [Finset.ne_of_mem_erase hi,abs_of_nonneg (p.nonnegative i)]
  rw [he]
  simp only [ite_true,abs_of_nonpos (sub_nonpos.mpr (mass_le_one p a))]
  have ht := Finset.sum_erase_add Finset.univ p.mass (Finset.mem_univ a)
  rw [p.total] at ht
  linarith

theorem common_label (p q : Law L) {ε : ℝ} (he0 : 0 ≤ ε) (he1 : ε ≤ 1)
    (a : L) (hp : 1 - ε ≤ p.mass a) (hq : 1 - ε ≤ q.mass a) :
    distinction p q ≤ 2*ε ∧ excess p q ≤ 8*ε^2 := by
  have hd : p.mass a*q.mass a ≤ dot p q :=
    Finset.single_le_sum (fun i _ ↦ mul_nonneg (p.nonnegative i) (q.nonnegative i))
      (Finset.mem_univ a)
  have hprod := mul_le_mul hp hq (by linarith : 0 ≤ 1-ε) (p.nonnegative a)
  have hl1 : (∑ i, |p.mass i-q.mass i|) ≤ 4*ε := by
    calc
      _ ≤ ∑ i, (|p.mass i-(if i=a then 1 else 0)|+
          |q.mass i-(if i=a then 1 else 0)|) := by
        apply Finset.sum_le_sum
        intro i _
        simpa only [abs_sub_comm (q.mass i) (if i=a then 1 else 0)] using
          abs_sub_le (p.mass i) (if i=a then 1 else 0) (q.mass i)
      _ = 2*(1-p.mass a)+2*(1-q.mass a) := by
        rw [Finset.sum_add_distrib,distance_to_atom,distance_to_atom]
      _ ≤ 4*ε := by linarith
  have hs := Finset.sum_sq_le_sq_sum_of_nonneg
    (s:=Finset.univ) (f:=fun i ↦ |p.mass i-q.mass i|) (fun i _ ↦ abs_nonneg _)
  simp only [sq_abs] at hs
  have hnon : 0 ≤ ∑ i, |p.mass i-q.mass i| := Finset.sum_nonneg fun i _ ↦ abs_nonneg _
  unfold distinction excess
  constructor <;> nlinarith

/-- CC2's complete numerator/pool test, on the positive branch. -/
theorem share_difference {P J dP dJ g : ℝ} (hP : 0 < P) (hP' : 0 < P + dP) :
    ((J+dJ)/(P+dP)-g)-(J/P-g)=(P*dJ-J*dP)/(P*(P+dP)) := by
  field_simp [ne_of_gt hP,ne_of_gt hP']
  ring

end
end MindFormal.A695LearningValue.PriceStatistics
