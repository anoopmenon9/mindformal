import MindFormal.Example.A640SharedReports.Comparison
import MindFormal.Equations.TargetLipschitz

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A640SharedReports.Source
noncomputable section
open Set
open scoped BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

theorem comparison_sigma (floor:Bool):(comparisonData floor).activity.σ=(if floor then 12 else 1):=by
  cases floor <;> norm_num [comparisonData,RationalMind.drift,RationalMind.toInstance,EquationInstance.drift,data]
theorem comparison_g (floor:Bool):(comparisonData floor).activity.g=1/10000000:=by
  norm_num [comparisonData,RationalMind.drift,RationalMind.toInstance,EquationInstance.drift,data]

def trainingInputs (x:Fin 3→ℝ) (W:Fin 3→Fin 3→ℝ):Fin 3→ℝ:=
  fun i ↦ max (teachingInput+∑ j,W i j*x j) 0

def trainingTarget (σ:ℝ) (x:Fin 3→ℝ) (W:Fin 3→Fin 3→ℝ) (i:Fin 3):ℝ:=
  normalizedTarget σ (1/10000000) (trainingInputs x W) i

theorem training_target_held (i:Fin 3):
    normalizedTarget 1 (1/10000000) (fun _:Fin 3 ↦ teachingInput) i=1/10:=by
  norm_num [normalizedTarget,pool,teachingInput]

/-- The complete three-port pool is charged, including all recurrent
inputs into the nominally absent conclusion port. -/
theorem training_target_distance {σ K X:ℝ} (hσ:1≤σ) (hK:0≤K)
    (x:Fin 3→ℝ) (W:Fin 3→Fin 3→ℝ)
    (hx:∀ i,|x i|≤X) (hW:∀ i j,|W i j|≤K) (i:Fin 3):
    |trainingTarget σ x W i-normalizedTarget σ (1/10000000)
      (fun _:Fin 3 ↦ teachingInput) i|≤12*K*X:=by
  have hsum (f:Fin 3→ℝ) {C:ℝ} (hb:∀ j,|f j|≤C):|∑ j,f j|≤3*C:=by
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ _:Fin 3,C:=Finset.sum_le_sum fun j _ ↦ hb j
      _ = _:=by simp
  have hr:∀ j,|∑ k,W j k*x k|≤3*(K*X):=by
    intro j
    exact hsum _ (fun k ↦ by rw [abs_mul];exact mul_le_mul (hW j k) (hx k) (abs_nonneg _) hK)
  have hp:∀ j,|trainingInputs x W j-teachingInput|≤3*(K*X):=by
    intro j
    have hh:=abs_max_sub_max_le_abs (teachingInput+∑ k,W j k*x k) teachingInput 0
    rw [max_eq_left teachingInput_bounds.1.le,add_sub_cancel_left] at hh
    exact hh.trans (hr j)
  have hb:=normalizedTarget_lipschitz (g:=1/10000000) (lt_of_lt_of_le (by norm_num) hσ)
    (trainingInputs x W) (fun _:Fin 3 ↦ teachingInput)
    (fun _ ↦ le_max_right _ _) (fun _ ↦ teachingInput_bounds.1.le) i
  have hs:(∑ j,|trainingInputs x W j-teachingInput|)≤9*K*X:=by
    calc
      _ ≤ ∑ _:Fin 3,3*(K*X):=Finset.sum_le_sum fun j _ ↦ hp j
      _ = _:=by simp;ring
  have hi:1/σ≤1:=by rw [div_le_one (by linarith)];exact hσ
  have hn:0≤∑ j,|trainingInputs x W j-teachingInput|:=Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  exact hb.trans ((mul_le_mul_of_nonneg_right hi hn).trans (by nlinarith))

theorem training_target_continuous {σ:ℝ} (hσ:0<σ)
    (x:ℝ→Fin 3→ℝ) (W:ℝ→Fin 3→Fin 3→ℝ) (hx:Continuous x) (hW:Continuous W) (i:Fin 3):
    Continuous (fun t ↦ trainingTarget σ (x t) (W t) i):=by
  have hc (j:Fin 3):Continuous (fun t ↦ trainingInputs (x t) (W t) j):=by
    unfold trainingInputs
    fun_prop
  have hpool:Continuous (fun t ↦ pool σ (trainingInputs (x t) (W t))):=by
    exact continuous_const.add (continuous_finsetSum _ (fun j _ ↦ hc j))
  unfold trainingTarget normalizedTarget
  apply Continuous.max _ continuous_const
  apply Continuous.sub _ continuous_const
  exact (hc i).div hpool (fun t ↦ ne_of_gt (pool_pos _ _ hσ (fun _ ↦ le_max_right _ _)))

end
end MindFormal.A640SharedReports.Source
