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

def fullInputs (u x:Fin 3→ℝ) (W:Fin 3→Fin 3→ℝ):Fin 3→ℝ:=
  fun i ↦ max (u i+∑ j,W i j*x j) 0

def fullTarget (σ:ℝ) (u x:Fin 3→ℝ) (W:Fin 3→Fin 3→ℝ) (i:Fin 3):ℝ:=
  normalizedTarget σ (1/10000000) (fullInputs u x W) i

theorem full_target_input_distance {σ C:ℝ} (hσ:0<σ) (_hC:0≤C)
    (u v:Fin 3→ℝ) (hu:∀ i,0≤u i) (hv:∀ i,0≤v i) (h:∀ i,|u i-v i|≤C) (i:Fin 3):
    |normalizedTarget σ (1/10000000) u i-normalizedTarget σ (1/10000000) v i|≤3*C/σ:=by
  have hb:=normalizedTarget_lipschitz (g:=1/10000000) hσ u v hu hv i
  have hs:(∑ j,|u j-v j|)≤3*C:=by
    calc
      _ ≤ ∑ _j:Fin 3,C:=Finset.sum_le_sum fun j _ ↦ h j
      _ = _:=by simp
  exact hb.trans ((mul_le_mul_of_nonneg_left hs (by positivity : (0:ℝ)≤1/σ)).trans_eq (by ring))

theorem full_target_bank_distance {σ δ X:ℝ} (hσ:0<σ) (hδ:0≤δ) (hX:0≤X)
    (u x:Fin 3→ℝ) (W V:Fin 3→Fin 3→ℝ)
    (hx:∀ i,|x i|≤X) (hw:∀ i j,|W i j-V i j|≤δ) (i:Fin 3):
    |fullTarget σ u x W i-fullTarget σ u x V i|≤12*δ*X/σ:=by
  have hp:∀ j,|fullInputs u x W j-fullInputs u x V j|≤3*δ*X:=by
    intro j
    apply (abs_max_sub_max_le_abs _ _ 0).trans
    rw [add_sub_add_left_eq_sub,← Finset.sum_sub_distrib]
    calc
      _ ≤ ∑ k,|(W j k-V j k)*x k|:=by
        simpa only [sub_mul] using Finset.abs_sum_le_sum_abs
          (fun k:Fin 3 ↦ W j k*x k-V j k*x k) Finset.univ
      _ ≤ ∑ _k:Fin 3,δ*X:=Finset.sum_le_sum fun k _ ↦ by
        rw [abs_mul]
        exact mul_le_mul (hw j k) (hx k) (abs_nonneg _) hδ
      _ = _:=by simp;ring
  have hh:=full_target_input_distance hσ (by positivity : (0:ℝ)≤3*δ*X)
    (fullInputs u x W) (fullInputs u x V) (fun _ ↦ le_max_right _ _) (fun _ ↦ le_max_right _ _) hp i
  exact hh.trans (by apply div_le_div_of_nonneg_right _ hσ.le;nlinarith)

theorem full_target_activity_distance {σ K:ℝ} (hσ:0<σ) (hK:0≤K)
    (u x y:Fin 3→ℝ) (W:Fin 3→Fin 3→ℝ) (hw:∀ i j,|W i j|≤K) (i:Fin 3):
    |fullTarget σ u x W i-fullTarget σ u y W i|≤(12*K/σ)*‖x-y‖:=by
  have hp:∀ j,|fullInputs u x W j-fullInputs u y W j|≤3*K*‖x-y‖:=by
    intro j
    apply (abs_max_sub_max_le_abs _ _ 0).trans
    rw [add_sub_add_left_eq_sub,← Finset.sum_sub_distrib]
    calc
      _ ≤ ∑ k,|W j k*(x k-y k)|:=by
        simpa only [mul_sub] using Finset.abs_sum_le_sum_abs
          (fun k:Fin 3 ↦ W j k*x k-W j k*y k) Finset.univ
      _ ≤ ∑ _k:Fin 3,K*‖x-y‖:=Finset.sum_le_sum fun k _ ↦ by
        rw [abs_mul]
        exact mul_le_mul (hw j k) (by simpa only [Real.norm_eq_abs,Pi.sub_apply] using norm_le_pi_norm (x-y) k)
          (abs_nonneg _) hK
      _ = _:=by simp;ring
  have hh:=full_target_input_distance hσ (by positivity : (0:ℝ)≤3*K*‖x-y‖)
    (fullInputs u x W) (fullInputs u y W) (fun _ ↦ le_max_right _ _) (fun _ ↦ le_max_right _ _) hp i
  have hn:=norm_nonneg (x-y)
  apply hh.trans
  rw [div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ hσ.le
  nlinarith

theorem full_target_zero (σ:ℝ) (u:Fin 3→ℝ) (hu:∀ i,0≤u i) (i:Fin 3):
    fullTarget σ u 0 0 i=normalizedTarget σ (1/10000000) u i:=by
  unfold fullTarget
  congr 1
  funext j
  simp [fullInputs,hu]

theorem full_target_zero_bank (σ:ℝ) (u x:Fin 3→ℝ) (hu:∀ i,0≤u i) (i:Fin 3):
    fullTarget σ u x 0 i=normalizedTarget σ (1/10000000) u i:=by
  unfold fullTarget
  congr 1
  funext j
  simp [fullInputs,hu]

theorem held_target_upper {σ E:ℝ} (hσ:0<σ) (hE:0≤E) (u:Fin 3→ℝ)
    (hu:∀ i,0≤u i) (hue:∀ i,u i≤E) (i:Fin 3):
    normalizedTarget σ (1/10000000) u i≤E/σ:=by
  have hp:σ≤pool σ u:=le_add_of_nonneg_right (Finset.sum_nonneg fun j _ ↦ hu j)
  have hd:=div_le_div₀ hE (hue i) hσ hp
  change max (u i/pool σ u-1/10000000) 0≤_
  exact max_le (by linarith) (by positivity)

end
end MindFormal.A640SharedReports.Source
