import MindFormal.Example.ReceiptTiming.MainIntegrals
import MindFormal.Tools.ReceiptTiming.LinearSystem
import MindFormal.Tools.ReceiptTiming.ConstantVariation

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.ReceiptTiming
noncomputable section
open Set MeasureTheory
open scoped BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

def mainRate (d : Fin 2) : ℝ := if d=0 then 4/25 else 8/25
def mainSource (arm : Arm) (t : ℝ) (d : Fin 2) : ℝ :=
  if d=0 then 2/5*mainReward arm t else 1/125
def mainStart (d : Fin 2) : ℝ := if d=0 then 4/5 else 0

theorem main_source_integrable (arm : Arm) (d : Fin 2) :
    IntervalIntegrable (fun t ↦ mainSource arm t d) volume 0 10 := by
  have hm : Measurable (fun t ↦ mainSource arm t d) := by
    unfold mainSource
    split_ifs
    · exact (mainReward_measurable arm).const_mul _
    · exact measurable_const
  apply (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ ↦ (1:ℝ)) volume 0 10).mono_fun
    hm.aestronglyMeasurable
  filter_upwards [] with t
  rw [norm_one]
  have hh := mainReward_bounds arm t
  unfold mainSource
  split_ifs <;> rw [Real.norm_eq_abs] <;> apply abs_le.mpr <;> constructor <;> linarith

/-- The two signed main values are constructed from III's full scalar
integral equations, including their unequal rates and the delivery jump. -/
theorem main_values_exists (arm : Arm) :
    ∃ v : ℝ → Fin 2 → ℝ,Continuous v ∧ v 0=mainStart ∧
      (∀ t ∈ Icc 0 (10:ℝ),∀ d,v t d-mainStart d=
        ∫ s in (0:ℝ)..t,-mainRate d*v s d+mainSource arm s d) ∧
      v 10 0-v 10 1-1=
        referenceSteady+(match arm with
          | .lateGood => referenceShift
          | .lateBad => -referenceShift
          | .steady => 0) := by
  let A : ℝ → Fin 2 → Fin 2 → ℝ := fun _ i j ↦ if i=j then -mainRate i else 0
  let f := mainSource arm
  have hA : Measurable A := measurable_const
  have hf : Measurable f := by
    apply Measurable.of_eval
    intro d
    unfold f mainSource
    split_ifs
    · exact (mainReward_measurable arm).const_mul _
    · exact measurable_const
  have hAb (t : ℝ) (_ : t ∈ Icc 0 (10:ℝ)) : ‖A t‖ ≤ 1 := by
    apply (pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 1)).mpr
    intro i
    apply (pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 1)).mpr
    intro j
    fin_cases i <;> fin_cases j <;> norm_num [A,mainRate]
  have hfb (t : ℝ) (_ : t ∈ Icc 0 (10:ℝ)) : ‖f t‖ ≤ 1 := by
    apply (pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 1)).mpr
    intro d
    have hh := mainReward_bounds arm t
    unfold f mainSource
    split_ifs <;> rw [Real.norm_eq_abs] <;> apply abs_le.mpr <;> constructor <;> linarith
  obtain ⟨x,hx⟩ := linear_system_exists (by norm_num : (0:ℝ) ≤ 10) A f hA hf
    (by norm_num : (0:ℝ) ≤ 1) (by norm_num : (0:ℝ) ≤ 1) hAb hfb mainStart
  let v : ℝ → Fin 2 → ℝ := x.IccExtend (by norm_num : (0:ℝ) ≤ 10)
  have hvc : Continuous v := (x.IccExtend (by norm_num : (0:ℝ) ≤ 10)).continuous
  have hv0 : v 0=mainStart := by
    have hh := (Set.IccExtend_val (by norm_num : (0:ℝ) ≤ 10) x
      ⟨0,le_rfl,by norm_num⟩).trans (hx ⟨0,le_rfl,by norm_num⟩)
    change v 0=mainStart+(∫ s in (0:ℝ)..0,matrixApply (A s) (v s)+f s) at hh
    simpa only [intervalIntegral.integral_same,add_zero] using hh
  have hie : ∀ t ∈ Icc 0 (10:ℝ),∀ d,v t d-mainStart d=
      ∫ s in (0:ℝ)..t,-mainRate d*v s d+mainSource arm s d := by
    intro t ht d
    have hb : IntervalIntegrable (fun s ↦ matrixApply (A s) (v s)+f s) volume 0 t := by
      have hmeas : Measurable (fun s ↦ matrixApply (A s) (v s)+f s) := by
        unfold matrixApply
        fun_prop
      apply (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ ↦
        (2*‖x‖+1:ℝ)) volume 0 t).mono_fun hmeas.aestronglyMeasurable
      filter_upwards [ae_restrict_mem measurableSet_uIoc] with s hs
      have hs := uIoc_subset_uIcc hs
      have hs' : s ∈ Icc 0 (10:ℝ) := by
        rw [uIcc_of_le ht.1] at hs
        exact ⟨hs.1,hs.2.trans ht.2⟩
      rw [Real.norm_of_nonneg (by positivity : (0:ℝ) ≤ 2*‖x‖+1)]
      apply (norm_add_le _ _).trans
      have hvs : ‖v s‖ ≤ ‖x‖ := by
        rw [show v s=x ⟨s,hs'⟩ from Set.IccExtend_val (by norm_num) x ⟨s,hs'⟩]
        exact x.norm_coe_le_norm _
      have hm := matrixApply_bound (A s) (v s)
      norm_num only [Fintype.card_fin,Nat.cast_ofNat] at hm
      have hh := mul_le_mul (hAb s hs') hvs (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 1)
      nlinarith [hfb s hs']
    have hp := (ContinuousLinearMap.proj d : (Fin 2 → ℝ) →L[ℝ] ℝ).intervalIntegral_comp_comm hb
    change (∫ s in (0:ℝ)..t,(matrixApply (A s) (v s)+f s) d)=
      (∫ s in (0:ℝ)..t,matrixApply (A s) (v s)+f s) d at hp
    have he := congrFun ((Set.IccExtend_val (by norm_num : (0:ℝ) ≤ 10) x ⟨t,ht⟩).trans
      (hx ⟨t,ht⟩)) d
    change v t d=mainStart d+(∫ s in (0:ℝ)..t,matrixApply (A s) (v s)+f s) d at he
    rw [← hp] at he
    have hcoord (s : ℝ) : (matrixApply (A s) (v s)+f s) d=
        -mainRate d*v s d+mainSource arm s d := by simp [matrixApply,A,f]
    simp_rw [hcoord] at he
    linarith
  have hvar (d : Fin 2) := constant_variation (by norm_num : (0:ℝ) ≤ 10)
    (mainRate d) (fun t ↦ v t d) (fun t ↦ mainSource arm t d)
    ((continuous_apply d).comp hvc).continuousOn (main_source_integrable arm d) (by
      intro t ht
      rw [show v 0 d=mainStart d by rw [hv0]]
      exact hie t ht d)
  have hp := hvar 0
  have hn := hvar 1
  rw [show v 0 0=4/5 by rw [hv0]; rfl] at hp
  rw [show v 0 1=0 by rw [hv0]; rfl] at hn
  have hrew : (∫ t in (0:ℝ)..10,Real.exp (-mainRate 0*(10-t))*mainSource arm t 0)=
      ∫ t in (0:ℝ)..10,mainWeight (4/25) (2/5) t*mainReward arm t := by
    apply intervalIntegral.integral_congr
    intro t _
    simp only [mainRate,mainSource,ite_true,mainWeight]
    ring
  rw [hrew] at hp
  have hcost : (∫ t in (0:ℝ)..10,Real.exp (-mainRate 1*(10-t))*mainSource arm t 1)=
      1/40*(1-Real.exp (-16/5)) := by
    calc
      _ = ∫ t in (0:ℝ)..10,mainWeight (8/25) (1/125) t := by
        apply intervalIntegral.integral_congr
        intro t _
        norm_num only [mainRate,mainSource,Fin.one_eq_zero_iff,OfNat.ofNat_ne_zero,ite_false]
        dsimp only [mainWeight]
        ring
      _ = _ := by
        rw [mainWeight_integral (by norm_num : (8/25:ℝ) ≠ 0) (1/125) 0 10]
        norm_num
  rw [hcost,mul_zero,zero_add] at hn
  refine ⟨v,hvc,hv0,hie,?_⟩
  have he : -mainRate 0*10=-(8/5:ℝ) := by norm_num [mainRate]
  rw [he] at hp
  cases arm
  · rw [reward_integrals.2.1] at hp
    dsimp [referenceSteady]
    simp only [neg_div] at hp hn ⊢
    linear_combination hp-hn
  · rw [reward_integrals.2.2] at hp
    dsimp [referenceSteady]
    simp only [neg_div] at hp hn ⊢
    linear_combination hp-hn
  · rw [reward_integrals.1] at hp
    dsimp [referenceSteady]
    simp only [neg_div] at hp hn ⊢
    linear_combination hp-hn

end
end MindFormal.ReceiptTiming
