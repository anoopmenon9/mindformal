import MindFormal.Example.A695LearningValue.LearningMass

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695LearningValue.LearningLeading
noncomputable section
open Set MeasureTheory A595Carried A595Carried.Omission
open scoped BigOperators NNReal

variable {N : ℕ}

theorem loss_bound_mass (P : Parameters) (D : Display N) {t K : ℝ}
    (ht : 0 ≤ t) (hK : 0 ≤ K)
    (hw : ∀ i j, |mindRelation ((reference P D).state t) i j| ≤ K) (i j : Fin N) :
    |loss P D i j t| ≤ P.m*K*((∑ l,mindActivity ((reference P D).state t) l)+
      mindActivity ((reference P D).state t) i) := by
  let x := mindActivity ((reference P D).state t)
  let r := fun l ↦ mindTrace ((reference P D).state t) l ()
  let w := mindRelation ((reference P D).state t)
  let S := ∑ l,x l
  let pred := ∑ l,w i l*x l
  have hc := reference_caps P D t ht
  have hS : 0 ≤ S := Finset.sum_nonneg fun l _ ↦ (hc.1 l).1
  have hp : |pred| ≤ K*S := by
    calc
      _ ≤ ∑ l,|w i l*x l| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ l,K*x l := Finset.sum_le_sum fun l _ ↦ by
        rw [abs_mul,abs_of_nonneg (hc.1 l).1]
        exact mul_le_mul_of_nonneg_right (hw i l) (hc.1 l).1
      _ = K*S := by rw [Finset.mul_sum]
  have hr : |r j| ≤ 1 := by
    rw [abs_of_nonneg (hc.2 j).1]
    exact (hc.2 j).2
  have hb0 : 0 ≤ 1-P.β := by linarith [P.β_lt_one]
  have h0 : |(1-P.β)*r j*pred| ≤ K*S := by
    rw [abs_mul,abs_mul,abs_of_nonneg hb0]
    have hh : (1-P.β)*|r j| ≤ 1 := by nlinarith [P.β_pos,abs_nonneg (r j)]
    exact (mul_le_mul_of_nonneg_left hp (mul_nonneg hb0 (abs_nonneg _))).trans
      (mul_le_of_le_one_left (mul_nonneg hK hS) hh)
  have h1 : |P.β*x i*w i j| ≤ K*x i := by
    rw [abs_mul,abs_mul,abs_of_pos P.β_pos,abs_of_nonneg (hc.1 i).1]
    have hh : P.β*x i ≤ x i := by nlinarith [P.β_lt_one,(hc.1 i).1]
    have hb := mul_le_mul hh (hw i j) (abs_nonneg (w i j)) (hc.1 i).1
    nlinarith
  change |P.m*((1-P.β)*r j*pred+P.β*x i*w i j)| ≤ _
  rw [abs_mul,abs_of_pos P.m_pos]
  have hh := mul_le_mul_of_nonneg_left
    ((abs_add_le _ _).trans (add_le_add h0 h1)) P.m_pos.le
  change _ ≤ P.m*K*(S+x i)
  nlinarith

theorem dose_bound_mass (P : Parameters) (D : Display N) {t K : ℝ}
    (ht : 0 ≤ t) (hK : 0 ≤ K)
    (hw : ∀ s ∈ Icc 0 t, ∀ i j,
      |mindRelation ((reference P D).state s) i j| ≤ K) (i j : Fin N) :
    |dose P D i j t-P.m*(baseR D j t*((1-P.β)*D.input t i+P.β*baseX D i t))| ≤
      P.m*(N^2*K+P.m^2)*(D.input t i+
        mindActivity ((reference P D).state t) i+baseR D j t) := by
  let E := (N : ℝ)^2*K+P.m^2
  let x := mindActivity ((reference P D).state t) i
  let r := mindTrace ((reference P D).state t) j ()
  let xb := baseX D i t
  let rb := baseR D j t
  let u := D.input t i
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hx := activity_error P D ht hK hw i
  have hr := trace_error P D ht hK hw j
  have hc := reference_caps P D t ht
  have hb := (base_bounds D j ht).2
  have hβ0 : 0 ≤ 1-P.β := by linarith [P.β_lt_one]
  have hcoef0 : 0 ≤ (1-P.β)*u+P.β*x :=
    add_nonneg (mul_nonneg hβ0 (D.bounds t i).1) (mul_nonneg P.β_pos.le (hc.1 i).1)
  have hcoef : |(1-P.β)*u+P.β*x| ≤ u+x := by
    rw [abs_of_nonneg hcoef0]
    dsimp only [u,x]
    nlinarith [P.β_pos,P.β_lt_one,(D.bounds t i).1,(hc.1 i).1]
  have h0 : |(r-rb)*((1-P.β)*u+P.β*x)| ≤ E*(u+x) := by
    rw [abs_mul]
    exact mul_le_mul hr hcoef (abs_nonneg _) hE
  have h1 : |rb*P.β*(x-xb)| ≤ rb*E := by
    rw [abs_mul,abs_mul,abs_of_nonneg hb.1,abs_of_pos P.β_pos]
    have hbb : rb*P.β ≤ rb := by nlinarith [P.β_lt_one,hb.1]
    exact mul_le_mul hbb hx (abs_nonneg _) hb.1
  have he : r*((1-P.β)*u+P.β*x)-rb*((1-P.β)*u+P.β*xb)=
      (r-rb)*((1-P.β)*u+P.β*x)+rb*P.β*(x-xb) := by ring
  change |P.m*r*((1-P.β)*u+P.β*x)-P.m*(rb*((1-P.β)*u+P.β*xb))| ≤ _
  rw [show P.m*r*((1-P.β)*u+P.β*x)-P.m*(rb*((1-P.β)*u+P.β*xb))=
    P.m*(r*((1-P.β)*u+P.β*x)-rb*((1-P.β)*u+P.β*xb)) by ring,
    abs_mul,abs_of_pos P.m_pos,he]
  have hh := mul_le_mul_of_nonneg_left
    ((abs_add_le _ _).trans (add_le_add h0 h1)) P.m_pos.le
  change _ ≤ P.m*E*(u+x+rb)
  nlinarith

end
end MindFormal.A695LearningValue.LearningLeading
