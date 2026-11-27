import MindFormal.Example.A640SharedReports.ReferenceRows

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A640SharedReports.Source
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

theorem blank_target_bound {σ K:ℝ} (hσ:1≤σ) (hK:0≤K)
    (x:Fin 3→ℝ) (W:Fin 3→Fin 3→ℝ) (hW:∀ i j,|W i j|≤K) (i:Fin 3):
    normalizedTarget σ (1/10000000) (fun j ↦ max (∑ k,W j k*x k) 0) i≤3*K*‖x‖:=by
  let J:Fin 3→ℝ:=fun j ↦ max (∑ k,W j k*x k) 0
  have hJ:∀ j,0≤J j:=fun _ ↦ le_max_right _ _
  have hn:∀ j,J j≤3*K*‖x‖:=by
    intro j
    have hp:|∑ k,W j k*x k|≤3*K*‖x‖:=by
      calc
        _ ≤ ∑ k,|W j k| * |x k|:=by
          simpa only [abs_mul] using Finset.abs_sum_le_sum_abs (fun k:Fin 3 ↦ W j k*x k) Finset.univ
        _ ≤ ∑ _k:Fin 3,K*‖x‖:=Finset.sum_le_sum fun k _ ↦
          mul_le_mul (hW j k) (by simpa only [Real.norm_eq_abs] using norm_le_pi_norm x k)
            (abs_nonneg _) hK
        _ = _:=by simp;ring
    exact max_le ((le_abs_self _).trans hp) (by positivity)
  have hp:1≤pool σ J:=hσ.trans (le_add_of_nonneg_right (Finset.sum_nonneg fun j _ ↦ hJ j))
  have hdiv:J i/pool σ J≤3*K*‖x‖:=by
    have hh:=div_le_div₀ (by positivity : (0:ℝ)≤3*K*‖x‖) (hn i) (by norm_num : (0:ℝ)<1) hp
    simpa only [div_one] using hh
  exact max_le (by change J i/pool σ J-1/10000000≤_;linarith) (by positivity)

variable {floor:Bool} {H:ℝ≥0} (R:LearningReference (comparisonData floor) H)

theorem ref_blank_target {t K:ℝ} (hK:0≤K) (hu:R.input t=0)
    (hW:∀ i j,|refW R t i j|≤K) (i:Fin 3):
    R.target i t≤3*K*‖refX R t‖:=by
  rw [ref_target_formula,hu]
  simp only [Pi.zero_apply,zero_add]
  apply blank_target_bound (by cases floor <;> norm_num) hK _ _ hW

end
end MindFormal.A640SharedReports.Source
