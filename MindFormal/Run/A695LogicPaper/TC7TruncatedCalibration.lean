import MindFormal.Run.A695LogicPaper.TC7CalibrationErrors

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.A695LogicPaper.TC7
noncomputable section
open Set
open scoped BigOperators

/-- Quiet context coordinates are charged at their actual full row
bound. Only the three active columns require a small retention error. -/
theorem truncated_calibration (W B x y : Fin 6 → ℝ)
    {ε base h e d D ρ : ℝ} (hε : 0<ε) (hD : 0 ≤ D) (hρ : 0 ≤ ρ)
    (hB : ∀ j,|B j| ≤ 4) (hW : ∀ j,|W j| ≤ 8)
    (hactive : ∀ j : Fin 6,j.val<3 → |W j-(B j+if j=2 then h else 0)| ≤ ρ)
    (hx : ∀ j,0 ≤ x j) (hS : ∑ j,x j ≤ 12)
    (hxy : ∀ j,|x j-y j| ≤ 3*D)
    (hquiet : ∀ j : Fin 6,3 ≤ j.val → x j ≤ 3*D)
    (he : |e| ≤ d) (hpositive : 0 ≤ base+ε*h*x 2) :
    |ε*max (base/ε-(∑ j,B j*y j)+e+∑ j,W j*x j) 0-
      (base+ε*h*x 2)| ≤ ε*(d+288*D+12*ρ) := by
  classical
  let V := fun j : Fin 6 ↦ if j.val<3 then W j else B j
  let extra := fun j : Fin 6 ↦ if j.val<3 then 0 else (W j-B j)*x j
  have hv (j : Fin 6) : |V j-(B j+if j=2 then h else 0)| ≤ ρ := by
    by_cases hj : j.val<3
    · simpa only [V,hj,ite_true] using hactive j hj
    · have hj2 : j≠2 := by intro heq; subst j; norm_num at hj
      simp [V,hj,hj2,hρ]
  have hextra (j : Fin 6) : |extra j| ≤ 36*D := by
    by_cases hj : j.val<3
    · simp only [extra,hj,ite_true,abs_zero]
      positivity
    · have hdif : |W j-B j| ≤ 12 := (abs_sub _ _).trans (by linarith [hW j,hB j])
      have hmul := mul_le_mul hdif (hquiet j (by omega)) (hx j) (by norm_num)
      simp only [extra,hj,ite_false,abs_mul,abs_of_nonneg (hx j)]
      nlinarith [hmul]
  have hextraSum : |∑ j,extra j| ≤ 216*D := calc
    _ ≤ ∑ j,|extra j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : Fin 6,36*D := Finset.sum_le_sum (fun j _ ↦ hextra j)
    _ = _ := by norm_num; ring
  have he' : |e+∑ j,extra j| ≤ d+216*D :=
    (abs_add_le _ _).trans (by linarith)
  have hsum : (∑ j,V j*x j)+(∑ j,extra j)=∑ j,W j*x j := by
    rw [←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : j.val<3 <;> simp only [V,extra,hj,ite_true,ite_false]
    · ring
    · ring
  have hc := calibrated_input_error V B x y 2 hε (by norm_num) hρ hB hv
    hx hS hxy he' hpositive
  have hid : base/ε-(∑ j,B j*y j)+(e+∑ j,extra j)+(∑ j,V j*x j)=
      base/ε-(∑ j,B j*y j)+e+∑ j,W j*x j := by linarith
  rw [hid] at hc
  norm_num only [Fintype.card_fin,Nat.cast_ofNat] at hc
  convert hc using 1
  ring

end
end MindFormal.A695LogicPaper.TC7
