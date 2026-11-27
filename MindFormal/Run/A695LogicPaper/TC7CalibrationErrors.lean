import MindFormal.Run.A695LogicPaper.TC7WriteEnvelope

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.A695LogicPaper.TC7
noncomputable section
open Set
open scoped BigOperators

/-- The common input is calibrated at one midpoint row. This bound pays
all native coefficient changes, all activity changes and the actual extra
drive; the signed retained cue increment remains in the conclusion. -/
theorem calibrated_input_error {C : Type*} [Fintype C] [DecidableEq C]
    (W B x y : C → ℝ) (cue : C) {ε base h e M ρ X S d : ℝ}
    (hε : 0<ε) (hM : 0 ≤ M) (hρ : 0 ≤ ρ)
    (hB : ∀ j,|B j| ≤ M)
    (hW : ∀ j,|W j-(B j+if j=cue then h else 0)| ≤ ρ)
    (hx : ∀ j,0 ≤ x j) (hS : ∑ j,x j ≤ S)
    (hxy : ∀ j,|x j-y j| ≤ X) (he : |e| ≤ d)
    (hpositive : 0 ≤ base+ε*h*x cue) :
    |ε*max (base/ε-(∑ j,B j*y j)+e+∑ j,W j*x j) 0-
      (base+ε*h*x cue)| ≤ ε*(d+(Fintype.card C : ℝ)*M*X+ρ*S) := by
  let V := fun j ↦ W j-(B j+if j=cue then h else 0)
  have hV := row_prediction_bound V x hρ hW hx hS
  have hBy : |∑ j,B j*(x j-y j)| ≤ (Fintype.card C : ℝ)*M*X := by
    calc
      _ ≤ ∑ j,|B j*(x j-y j)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j : C,M*X := Finset.sum_le_sum (fun j _ ↦ by
        rw [abs_mul]
        exact mul_le_mul (hB j) (hxy j) (abs_nonneg _) hM)
      _ = _ := by simp; ring
  have hid : ε*(base/ε-(∑ j,B j*y j)+e+∑ j,W j*x j)-
      (base+ε*h*x cue)=ε*(e+(∑ j,B j*(x j-y j))+∑ j,V j*x j) := by
    have hs : (∑ j,V j*x j)=(∑ j,W j*x j)-(∑ j,B j*x j)-h*x cue := by
      simp only [V,sub_mul,add_mul,Finset.sum_sub_distrib,Finset.sum_add_distrib]
      simp
      ring
    rw [hs]
    simp only [mul_sub,Finset.sum_sub_distrib]
    field_simp
    ring
  have habs : |ε*(base/ε-(∑ j,B j*y j)+e+∑ j,W j*x j)-
      (base+ε*h*x cue)| ≤ ε*(d+(Fintype.card C : ℝ)*M*X+ρ*S) := by
    rw [hid,abs_mul,abs_of_pos hε]
    apply mul_le_mul_of_nonneg_left _ hε.le
    exact (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans
      (by linarith [he,hBy,hV]))
  have hscale : ε*max (base/ε-(∑ j,B j*y j)+e+∑ j,W j*x j) 0=
      max (ε*(base/ε-(∑ j,B j*y j)+e+∑ j,W j*x j)) 0 := by
    rw [mul_max_of_nonneg _ _ hε.le,mul_zero]
  have hclip := abs_max_sub_max_le_abs
    (ε*(base/ε-(∑ j,B j*y j)+e+∑ j,W j*x j)) (base+ε*h*x cue) 0
  rw [max_eq_left hpositive] at hclip
  rw [hscale]
  exact hclip.trans habs

end
end MindFormal.A695LogicPaper.TC7
