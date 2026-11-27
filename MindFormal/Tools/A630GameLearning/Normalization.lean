import MindFormal.Tools.A630GameLearning.Coefficients
import MindFormal.Tools.A595Carried.ConvolutionDifference

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A630GameLearning
noncomputable section
open Set MeasureTheory
open scoped BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

theorem held_pool (z : ℝ) : (3/10:ℝ)+∑ i, heldInput z i = 1 := by
  norm_num [heldInput,Comparison.presence,Fin.sum_univ_succ]
  ring

theorem held_target (z : ℝ) (i : Fin 4) : heldInput z i-1/40 = Comparison.presence z i := by
  fin_cases i <;> norm_num [heldInput,Comparison.presence]

theorem fraction_target_bound {z epsilon : ℝ} (hz : z ∈ Icc (-(1/10):ℝ) (1/10))
    (he : 0 ≤ epsilon) (J : Fin 4→ℝ) (hJ : ∀ i, 0 ≤ J i)
    (hclose : ∀ i, |J i-heldInput z i| ≤ 20*epsilon) (i : Fin 4) :
    |max (J i/((3/10:ℝ)+∑ j,J j)-1/40) 0-Comparison.presence z i| ≤ 154*epsilon := by
  let A : ℝ := 3/10+∑ j,J j
  have hA : (3/10:ℝ) ≤ A := by
    dsimp only [A]
    have hsum : 0 ≤ ∑ j,J j := Finset.sum_nonneg fun j _ ↦ hJ j
    linarith
  have hA0 : 0 < A := lt_of_lt_of_le (by norm_num) hA
  have hdiff : |A-1| ≤ 80*epsilon := by
    have hh := (Finset.abs_sum_le_sum_abs (s:=Finset.univ) (f:=fun j ↦ J j-heldInput z j)).trans
      (Finset.sum_le_sum fun j _ ↦ hclose j)
    rw [Finset.sum_sub_distrib] at hh
    have hpool := held_pool z
    norm_num only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hh
    have heq : A-1 = ∑ j,J j-∑ j,heldInput z j := by dsimp [A]; linarith
    rw [heq]
    nlinarith
  have hu := heldInput_bounds hz i
  have hu0 : 0 ≤ heldInput z i := le_trans (by norm_num) hu.1
  have hnum : |J i-heldInput z i*A| ≤ 46*epsilon := by
    have heq : J i-heldInput z i*A = (J i-heldInput z i)+heldInput z i*(1-A) := by ring
    rw [heq]
    have hh := abs_add_le (J i-heldInput z i) (heldInput z i*(1-A))
    rw [abs_mul,abs_of_nonneg hu0,abs_sub_comm 1 A] at hh
    have hm := mul_le_mul_of_nonneg_left hdiff hu0
    have hm2 := mul_le_mul_of_nonneg_right hu.2 (by positivity : 0 ≤ 80*epsilon)
    linarith [hclose i]
  have hfrac : |J i/A-heldInput z i| ≤ 154*epsilon := by
    have heq : J i/A-heldInput z i = (J i-heldInput z i*A)/A := by field_simp
    rw [heq,abs_div,abs_of_pos hA0]
    apply (div_le_iff₀ hA0).mpr
    have hm := mul_le_mul_of_nonneg_left hA (by positivity : 0 ≤ 154*epsilon)
    nlinarith
  have hp := presence_bounds hz i
  have hh := abs_max_sub_max_le_abs (J i/A-1/40) (heldInput z i-1/40) 0
  rw [held_target,max_eq_left (le_trans (by norm_num) hp.1)] at hh
  have heq : (J i/A-1/40)-Comparison.presence z i = J i/A-heldInput z i := by
    rw [← held_target z i]
    ring
  rw [heq] at hh
  exact hh.trans hfrac

theorem convolution_error {p delta t : ℝ} (hd : 0 ≤ delta) (ht : 0 ≤ t)
    (T : ℝ→ℝ) (hi : IntervalIntegrable T volume 0 t)
    (hb : ∀ s ∈ Ioo 0 t, |T s-p| ≤ delta) :
    |expConv 1 p T t-p| ≤ delta := by
  have hh := expConv_sub_le (ν:=1) (x₀:=p) (xb₀:=p) (d₀:=0)
    (T:=T) (Tb:=fun _ ↦ p) (by norm_num) ht hi intervalIntegrable_const (by simp)
  rw [A595Carried.expConv_constant (by norm_num)] at hh
  simp only [zero_add,one_mul] at hh
  have hc : Continuous (fun s : ℝ ↦ Real.exp (-(t-s))) := by fun_prop
  have habs : IntervalIntegrable (fun s ↦ |T s-p|) volume 0 t :=
    (hi.sub intervalIntegrable_const).abs
  have hm := intervalIntegral.integral_mono_on_of_le_Ioo ht
    (habs.continuousOn_mul hc.continuousOn)
    ((hc.mul continuous_const).intervalIntegrable 0 t)
    (fun s hs ↦ mul_le_mul_of_nonneg_left (hb s hs) (Real.exp_pos _).le)
  simp only [Pi.mul_apply] at hm
  rw [intervalIntegral.integral_mul_const] at hm
  have hk := expKernel_integral (ν:=1) (by norm_num) t
  simp only [one_mul,neg_mul] at hk
  have he0 : 0 ≤ Real.exp (-t) := (Real.exp_pos _).le
  have hm2 := mul_nonneg hd he0
  have hbnd : (∫ s in (0:ℝ)..t,Real.exp (-(t-s))*|T s-p|) ≤ delta := by nlinarith
  have hh' : |expConv 1 p T t-p| ≤ ∫ s in (0:ℝ)..t,Real.exp (-(t-s))*|T s-p| := by
    simpa only [neg_mul,one_mul] using hh
  exact hh'.trans hbnd

end
end MindFormal.A630GameLearning
