import MindFormal.Example.Overlap.PoolEntry
set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false

/-! Exact aggregate equations of the constructed nine-variable flow.
This reduction proves neither finite-time convergence nor a read event. -/
namespace MindFormal.OverlapSource
noncomputable section
open Set
open scoped BigOperators

local instance (d h : Fin 4) : Decidable (commonAssociate d h) := by
  unfold commonAssociate
  infer_instance

theorem common_implies_first : ∀ d h : Fin 4,
    commonAssociate d h → commonAssociate d 0 := by decide +kernel

theorem private_target_zero (d h : Fin 4) (hd : 0 < d.val) (hh : privateAssociate d h)
    {A t : ℝ} (hA : A ∈ Icc (19/20 : ℝ) (107/100)) (ht : t ∈ Icc (0 : ℝ) H) :
    nineTarget (nineCue d A) (nineFlow (nineCue d A) t) (nineAssociate h) = 0 := by
  have hu := private_target_le_activity d h hd hh hA ht
  rw [private_associate_inactive d h hd hh hA ht] at hu
  exact le_antisymm hu (le_max_right _ _)

theorem associate_coordinate (d h : Fin 4) (hd : 0 < d.val) {A t : ℝ}
    (hA : A ∈ Icc (19/20 : ℝ) (107/100)) (ht : t ∈ Icc (0 : ℝ) H) :
    nineFlow (nineCue d A) t (nineAssociate h) =
      if commonAssociate d h then nineFlow (nineCue d A) t 4 else 0 := by
  classical
  by_cases hh : commonAssociate d h
  · rw [ite_eq_left hh]
    exact common_associates_equal d h 0 hd hh (common_implies_first d h hh) hA ht
  · rw [ite_eq_right hh]
    exact private_associate_inactive d h hd hh hA ht

theorem associate_target (d h : Fin 4) (hd : 0 < d.val) {A t : ℝ}
    (hA : A ∈ Icc (19/20 : ℝ) (107/100)) (ht : t ∈ Icc (0 : ℝ) H) :
    nineTarget (nineCue d A) (nineFlow (nineCue d A) t) (nineAssociate h) =
      if commonAssociate d h then
        max ((sourceS d A t+2*nineFlow (nineCue d A) t 4)/sourcePool d A t-3/50) 0 else 0 := by
  classical
  by_cases hh : commonAssociate d h
  · rw [ite_eq_left hh,common_target_exact d h hd hh hA ht,associate_coordinate d h hd hA ht,ite_eq_left hh]
  · rw [ite_eq_right hh]
    exact private_target_zero d h hd hh hA ht

theorem source_z_multiplier (d : Fin 4) (hd : 0 < d.val) {A t : ℝ}
    (hA : A ∈ Icc (19/20 : ℝ) (107/100)) (ht : t ∈ Icc (0 : ℝ) H) :
    sourceZ d A t = ((d.val : ℝ)-1)*nineFlow (nineCue d A) t 4 := by
  classical
  unfold sourceZ
  simp_rw [associate_coordinate d _ hd hA ht]
  fin_cases d <;>
    norm_num [commonAssociate,nineAssociate,nineWeight,Fin.sum_univ_succ] at *
  all_goals ring

theorem source_z_target_sum (d : Fin 4) (hd : 0 < d.val) {A t : ℝ}
    (hA : A ∈ Icc (19/20 : ℝ) (107/100)) (ht : t ∈ Icc (0 : ℝ) H) :
    (∑ h : Fin 4, nineTarget (nineCue d A) (nineFlow (nineCue d A) t) (nineAssociate h)) =
      ((d.val : ℝ)-1)*max ((sourceS d A t+2*nineFlow (nineCue d A) t 4)/sourcePool d A t-3/50) 0 := by
  classical
  simp_rw [associate_target d _ hd hA ht]
  fin_cases d <;>
    norm_num [commonAssociate,nineAssociate,nineWeight,Fin.sum_univ_succ] at *
  all_goals ring

theorem source_z_derivative (d : Fin 4) (hd : 0 < d.val) {A t : ℝ}
    (hA : A ∈ Icc (19/20 : ℝ) (107/100)) (ht : t ∈ Ico (0 : ℝ) H) :
    HasDerivWithinAt (sourceZ d A)
      (((d.val : ℝ)-1)*max ((sourceS d A t+2*nineFlow (nineCue d A) t 4)/
        sourcePool d A t-3/50) 0-sourceZ d A t) (Ici t) t := by
  have hz := HasDerivWithinAt.fun_sum (u := Finset.univ)
    (fun (h : Fin 4) _ ↦ nine_flow_derivative (nineCue d A) (nineAssociate h) ht)
  rw [Finset.sum_sub_distrib,source_z_target_sum d hd hA ⟨ht.1,ht.2.le⟩] at hz
  exact hz

theorem source_z_closed_derivative (d : Fin 4) (hd : 0 < d.val) {A t : ℝ}
    (hA : A ∈ Icc (19/20 : ℝ) (107/100)) (ht : t ∈ Ico (0 : ℝ) H) :
    HasDerivWithinAt (sourceZ d A)
      (max ((((d.val : ℝ)-1)*sourceS d A t+2*sourceZ d A t)/sourcePool d A t-
        (3/50)*((d.val : ℝ)-1)) 0-sourceZ d A t) (Ici t) t := by
  have hk' : (1 : ℝ) ≤ d.val := by
    exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (Nat.ne_of_gt hd))
  have hk : 0 ≤ (d.val : ℝ)-1 := by linarith
  have hz := source_z_derivative d hd hA ht
  apply hz.congr_deriv
  rw [source_z_multiplier d hd hA ⟨ht.1,ht.2.le⟩,mul_max_of_nonneg _ _ hk,mul_zero]
  congr 2
  ring

/-- The printed .93 coefficient is strict throughout the reached pool
region. Its use as a contraction bound still requires the field comparison. -/
theorem numerical_contraction_coefficient {A P : ℝ}
    (hA : A ∈ Icc (19/20 : ℝ) (107/100)) (hP : 7/2 ≤ P) :
    2/P+2*(A+11/10)/P^2 < 93/100 := by
  have hp : 0 < P := by linarith
  have hp2 : 0 < P^2 := sq_pos_of_pos hp
  have hb1 : 2/P ≤ 4/7 := by apply (div_le_iff₀ hp).mpr; linarith
  have hb2 : 2*(A+11/10)/P^2 ≤ 434/1225 := by
    apply (div_le_iff₀ hp2).mpr
    nlinarith [sq_nonneg (P-7/2),hA.2]
  linarith

end
end MindFormal.OverlapSource
