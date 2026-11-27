import MindFormal.Example.Overlap.PrivateAssociates
import Mathlib.Analysis.ODE.Gronwall
set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false

/-! Common associates satisfy the same scalar equation, starting at zero.
Their equality is derived from the constructed flow by ordinary uniqueness. -/
namespace MindFormal.OverlapSource
noncomputable section
open Set

def commonAssociate (d h : Fin 4) : Prop :=
  nineWeight (nineAssociate h) 0 = 1 ∧
    nineWeight (nineAssociate h) (d.castLE (by decide : 4 ≤ 9)) = 1

theorem common_raw_exact (d h : Fin 4) (hd : 0 < d.val) (hh : commonAssociate d h)
    (A : ℝ) (x : Fin 9 → ℝ)
    (h1 : d ≠ 1 → x 1 = 0) (h2 : d ≠ 2 → x 2 = 0) (h3 : d ≠ 3 → x 3 = 0) :
    nineRaw (nineCue d A) x (nineAssociate h) =
      x 0+x (d.castLE (by decide : 4 ≤ 9))+2*x (nineAssociate h) := by
  fin_cases d <;> fin_cases h <;>
    norm_num [commonAssociate,nineAssociate,nineRaw,nineCue,nineWeight,Fin.sum_univ_succ] at * <;>
    linarith

theorem common_target_exact (d h : Fin 4) (hd : 0 < d.val) (hh : commonAssociate d h)
    {A t : ℝ} (hA : A ∈ Icc (19/20 : ℝ) (107/100)) (ht : t ∈ Icc (0 : ℝ) H) :
    nineTarget (nineCue d A) (nineFlow (nineCue d A) t) (nineAssociate h) =
      max ((sourceS d A t+2*nineFlow (nineCue d A) t (nineAssociate h))/sourcePool d A t-3/50) 0 := by
  let x := nineFlow (nineCue d A) t
  have hz {i : Fin 9} (hi : i.val < 4) (hi0 : i ≠ 0)
      (hid : i ≠ d.castLE (by decide : 4 ≤ 9)) : x i = 0 := absent_source_zero d A hi hi0 hid ht
  have hz' {i : Fin 4} (hi0 : i ≠ 0) (hid : d ≠ i) :
      x (i.castLE (by decide : 4 ≤ 9)) = 0 := by
    exact hz i.isLt
      (by intro he; apply hi0; apply Fin.ext; exact congrArg (fun j : Fin 9 ↦ j.val) he)
      (by intro he; apply hid; apply Fin.ext; exact (congrArg (fun j : Fin 9 ↦ j.val) he).symm)
  have hr := common_raw_exact d h hd hh A x
    (hz' (by decide)) (hz' (by decide)) (hz' (by decide))
  change max (max (nineRaw (nineCue d A) x (nineAssociate h)) 0/sourcePool d A t-3/50) 0 = _
  rw [max_eq_left (nine_raw_nonnegative (nine_cue_nonnegative d hA)
    (fun i ↦ nine_flow_nonnegative _ _ _) _),hr]
  rfl

theorem common_associates_equal (d h k : Fin 4) (hd : 0 < d.val)
    (hh : commonAssociate d h) (hk : commonAssociate d k)
    {A t : ℝ} (hA : A ∈ Icc (19/20 : ℝ) (107/100)) (ht : t ∈ Icc (0 : ℝ) H) :
    nineFlow (nineCue d A) t (nineAssociate h) =
      nineFlow (nineCue d A) t (nineAssociate k) := by
  let x := nineFlow (nineCue d A)
  let j := nineAssociate h
  let l := nineAssociate k
  have hc : ContinuousOn (fun s ↦ x s j-x s l) (Icc 0 H) := by
    have hxc := nine_flow_continuous (nineCue d A); fun_prop
  have hder (s : ℝ) (hs : s ∈ Ico (0 : ℝ) H) :=
    (nine_flow_derivative (nineCue d A) j hs).sub (nine_flow_derivative (nineCue d A) l hs)
  have he := eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right
    (K := 3) hc hder (by simp [x,nine_flow_initial]) (by
      intro s hs
      have hj := common_target_exact d h hd hh hA ⟨hs.1,hs.2.le⟩
      have hl := common_target_exact d k hd hk hA ⟨hs.1,hs.2.le⟩
      change |(nineTarget (nineCue d A) (x s) j-x s j)-
        (nineTarget (nineCue d A) (x s) l-x s l)| ≤ 3*|x s j-x s l|
      have hp := source_pool_positive d A s
      have hp' := source_pool_lower d hd hA (t := s)
      have hm := abs_max_sub_max_le_abs
        ((sourceS d A s+2*x s j)/sourcePool d A s-3/50)
        ((sourceS d A s+2*x s l)/sourcePool d A s-3/50) 0
      have hcanc : (sourceS d A s+2*x s j)/sourcePool d A s-3/50-
          ((sourceS d A s+2*x s l)/sourcePool d A s-3/50) =
          (2/sourcePool d A s)*(x s j-x s l) := by ring
      rw [hcanc,abs_mul,abs_of_pos (div_pos (by norm_num) hp)] at hm
      have hf : 2/sourcePool d A s ≤ 2 := by
        apply (div_le_iff₀ hp).mpr
        linarith [hA.1]
      rw [← hj,← hl] at hm
      have hm' := hm.trans (mul_le_mul_of_nonneg_right hf (abs_nonneg _))
      have htri := norm_sub_le (nineTarget (nineCue d A) (x s) j-
        nineTarget (nineCue d A) (x s) l) (x s j-x s l)
      simp only [Real.norm_eq_abs] at htri
      have heq : (nineTarget (nineCue d A) (x s) j-x s j)-
          (nineTarget (nineCue d A) (x s) l-x s l) =
          (nineTarget (nineCue d A) (x s) j-nineTarget (nineCue d A) (x s) l)-
          (x s j-x s l) := by ring
      rw [heq]
      linarith) t ht
  exact sub_eq_zero.mp he

end
end MindFormal.OverlapSource
