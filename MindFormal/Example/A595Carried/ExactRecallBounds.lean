import MindFormal.Example.A595Carried.ExactRecallReference
import MindFormal.Tools.A595Carried.ShortExponential

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A595Carried.ExactRecall
noncomputable section
open Set MeasureTheory
open scoped NNReal Topology BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

theorem coordinate_displacement (high : Bool) (c : Coord) (B : ℝ)
    (hB : ∀ s∈Active.box,|Active.field s c|≤ B)
    {t : ℝ} (ht : t∈Icc 0 (horizon:ℝ)) :
    |referencePath high t c-(initial high).val c|≤ B*t := by
  let P : State →L[ℝ] ℝ := ContinuousLinearMap.proj c
  have h := norm_image_sub_le_of_norm_deriv_right_le_segment
    (f:=fun t ↦ P (referencePath high t)) (f':=fun t ↦ P (Active.field (referencePath high t)))
    (a:=0) (b:=horizon)
    (P.continuous.comp ((reference high).path.IccExtend horizon.coe_nonneg).continuous).continuousOn
    (fun u hu ↦ P.hasFDerivAt.comp_hasDerivWithinAt u (reference_derivative high hu))
    (fun u hu ↦ by
      simpa only [P,ContinuousLinearMap.proj_apply,Real.norm_eq_abs] using
        hB _ (reference_box high ⟨hu.1,hu.2.le⟩)) t ht
  simpa only [P,ContinuousLinearMap.proj_apply,Real.norm_eq_abs,reference_initial,sub_zero] using h

theorem activity_displacement (high : Bool) (i : Fin 3) {t : ℝ}
    (ht : t∈Icc 0 (horizon:ℝ)) :
    |mindActivity (referencePath high t) i-mindActivity (initial high).val i|≤ t := by
  exact (coordinate_displacement high (.inr (.inl i)) 1
    (fun s hs ↦ (Active.field_bounds s hs).1 i) ht).trans_eq (one_mul t)

theorem relation_displacement (high : Bool) (i j : Fin 3) {t : ℝ}
    (ht : t∈Icc 0 (horizon:ℝ)) :
    |mindRelation (referencePath high t) i j-mindRelation (initial high).val i j|≤121/5*t :=
  coordinate_displacement high (.inl (i,j)) (121/5)
    (fun s hs ↦ (Active.field_bounds s hs).2.1 i j) ht

theorem value_displacement (high : Bool) (i : Fin 3) (b : Fin 2) {t : ℝ}
    (ht : t∈Icc 0 (horizon:ℝ)) :
    |mindValue (referencePath high t) i b ()|≤16*t := by
  simpa only [initial,Recall.preparation,Recall.initial,mindValue,sub_zero] using
    coordinate_displacement high (.inr (.inr (.inl (i,b,())))) 16
      (fun s hs ↦ (Active.field_bounds s hs).2.2.1 i b) ht

theorem strong_prediction_displacement (i : Fin 3) {t : ℝ}
    (ht : t∈Icc 0 (horizon:ℝ)) :
    |Active.predictAt i (referencePath true t)-Active.predictAt i (initial true).val|≤
      (363/5+(if i=1 then 4 else 0))*t := by
  have hterm (j : Fin 3) :
      |mindRelation (referencePath true t) i j*mindActivity (referencePath true t) j-
        mindRelation (initial true).val i j*mindActivity (initial true).val j|≤
      (121/5+|mindRelation (initial true).val i j|)*t := by
    have hw := relation_displacement true i j ht
    have hx := activity_displacement true j ht
    have hx1 : |mindActivity (referencePath true t) j|≤1 :=
      (Active.activity_control j).bound _ (reference_box true ht)
    calc
      _ = |(mindRelation (referencePath true t) i j-mindRelation (initial true).val i j)*
          mindActivity (referencePath true t) j+mindRelation (initial true).val i j*
          (mindActivity (referencePath true t) j-mindActivity (initial true).val j)| := by ring_nf
      _ ≤ _ := abs_add_le _ _
      _ ≤ (121/5*t)*1+|mindRelation (initial true).val i j| * t := by
        rw [abs_mul,abs_mul]
        exact add_le_add (mul_le_mul hw hx1 (abs_nonneg _) (mul_nonneg (by norm_num) ht.1))
          (mul_le_mul_of_nonneg_left hx (abs_nonneg _))
      _ = _ := by ring
  calc
    _ ≤ ∑ j : Fin 3,|mindRelation (referencePath true t) i j*mindActivity (referencePath true t) j-
        mindRelation (initial true).val i j*mindActivity (initial true).val j| := by
      rw [Active.predictAt,Active.predictAt,←Finset.sum_sub_distrib]
      exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j : Fin 3,(121/5+|mindRelation (initial true).val i j|)*t :=
      Finset.sum_le_sum (fun j _ ↦ hterm j)
    _ = _ := by
      fin_cases i <;> norm_num [initial,Recall.preparation,Recall.initial,mindRelation,Fin.sum_univ_succ]
      all_goals ring

theorem strong_drive_displacement (i : Fin 3) {t : ℝ}
    (ht : t∈Icc 0 (horizon:ℝ)) :
    |Active.driveAt i (referencePath true t)-Active.driveAt i (initial true).val|≤
      (if i=1 then 0 else 16/5)*t := by
  by_cases hi : i=1
  · simp [Active.driveAt,hi]
  · have hv (b : Fin 2) :
        |Saturation.magnitude (mindValue (referencePath true t) i b ())|≤16*t := by
      have h := Saturation.magnitude_lipschitz.dist_le_mul
        (mindValue (referencePath true t) i b ()) 0
      simp only [Real.dist_eq,NNReal.coe_one,one_mul] at h
      have h0 : Saturation.magnitude (0:ℝ)=0 := by
        norm_num [Saturation.magnitude,Saturation.ratio]
      rw [h0,sub_zero,sub_zero] at h
      exact h.trans (value_displacement true i b ht)
    simp only [Active.driveAt,hi,ite_false]
    norm_num only [initial,Recall.preparation,Recall.initial,mindValue,Saturation.magnitude,
      abs_zero,Saturation.ratio,zero_div,add_zero,mul_zero]
    have he : |Active.before i+Active.focus i+(1/10)*
        (Saturation.magnitude (mindValue (referencePath true t) i 0 ())+
          Saturation.magnitude (mindValue (referencePath true t) i 1 ()))-
        (Active.before i+Active.focus i)|≤(16/5)*t := by
      have h := (abs_add_le
        (Saturation.magnitude (mindValue (referencePath true t) i 0 ()))
        (Saturation.magnitude (mindValue (referencePath true t) i 1 ())))
      have hmul := mul_le_mul_of_nonneg_left (h.trans (add_le_add (hv 0) (hv 1)))
        (by norm_num : (0:ℝ)≤1/10)
      calc
        _ = |(1/10:ℝ)*(Saturation.magnitude (mindValue (referencePath true t) i 0 ())+ 
            Saturation.magnitude (mindValue (referencePath true t) i 1 ()))| := by ring_nf
        _ = (1/10:ℝ)*|Saturation.magnitude (mindValue (referencePath true t) i 0 ())+ 
            Saturation.magnitude (mindValue (referencePath true t) i 1 ())| := by
          rw [abs_mul]; norm_num
        _ ≤ _ := hmul
        _ = _ := by ring
    exact he

theorem strong_initial_target : Active.targetAt 1 (initial true).val=3/70 := by
  norm_num [Active.targetAt,normalizedTarget,pool,Active.driveAt,Active.predictAt,
    initial,Recall.preparation,Recall.initial,mindActivity,mindValue,mindRelation,
    Active.before,Active.focus,Saturation.magnitude,Saturation.ratio,Fin.sum_univ_succ]

theorem strong_target {t : ℝ} (ht : t∈Icc 0 (horizon:ℝ)) :
    3/70-(1141/5)*(horizon:ℝ)≤ Active.targetAt 1 (referencePath true t) := by
  have h := normalizedTarget_lipschitz (g:=(1/10:ℝ)) (by norm_num : (0:ℝ)<1)
    (fun i ↦ max (Active.driveAt i (referencePath true t)+Active.predictAt i (referencePath true t)) 0)
    (fun i ↦ max (Active.driveAt i (initial true).val+Active.predictAt i (initial true).val) 0)
    (fun _ ↦ le_max_right _ _) (fun _ ↦ le_max_right _ _) 1
  change |Active.targetAt 1 (referencePath true t)-Active.targetAt 1 (initial true).val|≤_ at h
  have hs : ∑ i : Fin 3,
      |max (Active.driveAt i (referencePath true t)+Active.predictAt i (referencePath true t)) 0-
        max (Active.driveAt i (initial true).val+Active.predictAt i (initial true).val) 0|≤
      (1141/5)*t := by
    calc
      _ ≤ ∑ i : Fin 3,((if i=1 then 0 else 16/5)+(363/5+(if i=1 then 4 else 0)))*t := by
        apply Finset.sum_le_sum
        intro i _
        refine (abs_max_sub_max_le_abs _ _ _).trans ?_
        have ha := abs_add_le
          (Active.driveAt i (referencePath true t)-Active.driveAt i (initial true).val)
          (Active.predictAt i (referencePath true t)-Active.predictAt i (initial true).val)
        have hb := add_le_add (strong_drive_displacement i ht) (strong_prediction_displacement i ht)
        convert ha.trans hb using 1 <;> ring_nf
      _ = _ := by norm_num [Fin.sum_univ_succ]; ring
  rw [strong_initial_target] at h
  norm_num only [one_div_one,one_mul] at h
  have hl := (abs_le.mp (h.trans hs)).1
  nlinarith [ht.2]

theorem reference_target_eq (high : Bool) (i : Fin 3) (t : ℝ) :
    (reference high).target i t=Active.targetAt i (referencePath high t) := by
  have h := congrFun (Active.field_eq 1 0 (referencePath high t)
    ((reference high).physical _)) (.inr (.inl i))
  change (Active.mind 1 0).drift.activity.ν*
    ((reference high).target i t-mindActivity (referencePath high t) i)=
      Active.targetAt i (referencePath high t)-mindActivity (referencePath high t) i at h
  rw [(Active.activity_eq 1 0).1] at h
  linarith

theorem strong_activity : (horizon:ℝ)/25 < mindActivity (referencePath true horizon) 1 := by
  have h := (learningReference_activity_bounds (reference true) 1
    (t0:=0) (t:=horizon) (c:=3/70-(1141/5)*(horizon:ℝ)) le_rfl horizon.coe_nonneg le_rfl).1
    (fun s hs ↦ by rw [reference_target_eq]; exact strong_target ⟨hs.1.le,hs.2⟩)
  rw [(Active.activity_eq 1 0).1] at h
  change referenceActivity 1 _ (referencePath true 0 (.inr (.inl 1))) (horizon-0)≤
    mindActivity (referencePath true horizon) 1 at h
  rw [reference_initial] at h
  norm_num only [initial,Recall.preparation,Recall.initial,referenceActivity,sub_zero] at h
  have hp := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (horizon:ℝ))
    (Real.exp_pos (-(horizon:ℝ))).le
  have he : Real.exp (horizon:ℝ)*Real.exp (-(horizon:ℝ))=1 := by
    rw [←Real.exp_add]; simp
  rw [he] at hp
  norm_num [horizon] at h hp ⊢
  linarith

end
end MindFormal.A595Carried.ExactRecall
