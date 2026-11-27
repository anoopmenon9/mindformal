import MindFormal.Example.ChoicePreparations.CycleArithmetic
import MindFormal.Example.ChoicePreparations.CycleCalculus

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.ChoicePreparations.Cycle
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators
variable {Ω : Type*} [MeasurableSpace Ω]
variable (G : EquationGround Ω Coord) (hG : CompletedEquationGround G) (m : Fin 3) (z : Ω)

theorem filter_eq (i : Fin 6) :
    ((experiment G hG m).supportHistory z).targetConv i =
      expConv 100 0 (((experiment G hG m).supportHistory z).target i) := by
  let D := (experiment G hG m).supportHistory z
  have hν : D.data.activity.ν = 100 := by change (data.ν:ℝ)=100; norm_num [data]
  have hs : mindActivity (D.state 0) i = 0 := by
    rw [physicalGlobal_state_zero D]
    exact start_arrays.1 i
  funext t
  change expConv D.data.activity.ν (mindActivity (D.state 0) i) (D.target i) t = _
  rw [hν, hs]

theorem filter_zero (i : Fin 6) : ((experiment G hG m).supportHistory z).targetConv i 0 = 0 := by
  rw [filter_eq, expConv_zero]

theorem filter_bounds (i : Fin 6) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ ((experiment G hG m).supportHistory z).targetConv i t ∧
      ((experiment G hG m).supportHistory z).targetConv i t ≤ 9/10 := by
  let D := (experiment G hG m).supportHistory z
  have hg : 1-D.data.activity.g = 9/10 := by change 1-(data.g:ℝ)=9/10; norm_num [data]
  rw [filter_eq]
  have h := expConv_bounds (ν := 100) (x₀ := 0) (M := 9/10) (by norm_num) ht (by norm_num)
    (D.target_integrable i ht) (fun s _ ↦ (D.target_bounds i s).1)
    (fun s _ ↦ by simpa only [hg] using (D.target_bounds i s).2.le)
  simpa only [max_eq_right (by norm_num : (0:ℝ) ≤ 9/10)] using h

theorem filter_continuous (i : Fin 6) {H : ℝ} (hH : 0 ≤ H) :
    ContinuousOn (((experiment G hG m).supportHistory z).targetConv i) (Icc 0 H) := by
  rw [filter_eq]
  have h := (expConv_integral (ν := 100) (x₀ := 0) hH
    (((experiment G hG m).supportHistory z).target_integrable i hH)).1.continuousOn
  simpa only [uIcc_of_le hH] using h

theorem filter_increment (i : Fin 6) {a t : ℝ} (ha : 0 ≤ a) (hat : a ≤ t) :
    let D := (experiment G hG m).supportHistory z
    D.targetConv i t-D.targetConv i a =
      ∫ w in a..t, 100*(D.target i w-D.targetConv i w) := by
  dsimp only
  rw [filter_eq]
  exact (expConv_integral (ν := 100) (x₀ := 0) (ha.trans hat)
    (((experiment G hG m).supportHistory z).target_integrable i (ha.trans hat))).2
      a t ha hat le_rfl

theorem filter_drift_integrable (i : Fin 6) {a t : ℝ} (ha : 0 ≤ a) (hat : a ≤ t) :
    let D := (experiment G hG m).supportHistory z
    IntervalIntegrable (fun w ↦ 100*(D.target i w-D.targetConv i w)) volume a t := by
  let D := (experiment G hG m).supportHistory z
  have hs : uIcc a t ⊆ uIcc 0 t := by
    rw [uIcc_of_le hat, uIcc_of_le (ha.trans hat)]
    exact Icc_subset_Icc ha le_rfl
  have hi := (D.target_integrable i (ha.trans hat)).mono_set hs
  have hc := (filter_continuous G hG m z i (ha.trans hat)).mono (Icc_subset_Icc ha le_rfl)
  have hc' : ContinuousOn (D.targetConv i) (uIcc a t) := by
    simpa only [uIcc_of_le hat] using hc
  exact (hi.sub hc'.intervalIntegrable).const_mul 100

theorem target_formula (i : Fin 6) (t : ℝ) :
    let D := (experiment G hG m).supportHistory z
    D.target i t = max (D.J t i/(1+D.J t (left m)+D.J t (right m)+rest m (D.J t))-1/10) 0 := by
  let D := (experiment G hG m).supportHistory z
  have hσ : D.data.activity.σ=1 := by change (data.σ:ℝ)=1; norm_num [data]
  have hg : D.data.activity.g=1/10 := by change (data.g:ℝ)=1/10; norm_num [data]
  change normalizedTarget D.data.activity.σ D.data.activity.g (D.J t) i = _
  rw [hσ, hg]
  unfold normalizedTarget
  rw [pool_menu]

theorem load_nonnegative (i : Fin 6) (t : ℝ) :
    0 ≤ ((experiment G hG m).supportHistory z).J t i :=
  ((experiment G hG m).supportHistory z).data.transform.nonneg _

end
end MindFormal.ChoicePreparations.Cycle
