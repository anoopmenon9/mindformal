import MindFormal.Example.Overlap.CommonAssociates
set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false

/-! Exact pool reduction and the derivative of aggregate source/associate
activity. The sum retains every coordinate of the original common pool. -/
namespace MindFormal.OverlapSource
noncomputable section
open Set
open scoped BigOperators

def sourceZ (d : Fin 4) (A t : ℝ) : ℝ :=
  ∑ h : Fin 4, nineFlow (nineCue d A) t (nineAssociate h)

def sourceX (d : Fin 4) (A t : ℝ) : ℝ := sourceS d A t+sourceZ d A t

theorem absent_source_eq_zero (d : Fin 4) (A : ℝ) (i : Fin 4)
    (hi : i ≠ 0) (hid : d ≠ i) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) H) :
    nineFlow (nineCue d A) t (i.castLE (by decide : 4 ≤ 9)) = 0 := by
  exact absent_source_zero d A i.isLt
    (by intro he; apply hi; apply Fin.ext; exact congrArg (fun j : Fin 9 ↦ j.val) he)
    (by intro he; apply hid; apply Fin.ext; exact (congrArg (fun j : Fin 9 ↦ j.val) he).symm) ht

theorem source_pool_exact (d : Fin 4) (hd : 0 < d.val) {A t : ℝ}
    (hA : A ∈ Icc (19/20 : ℝ) (107/100)) (ht : t ∈ Icc (0 : ℝ) H) :
    sourcePool d A t = 1+A+11/10+2*sourceX d A t := by
  let x := nineFlow (nineCue d A) t
  have hr (i : Fin 9) : max (nineRaw (nineCue d A) x i) 0 = nineRaw (nineCue d A) x i :=
    max_eq_left (nine_raw_nonnegative (nine_cue_nonnegative d hA)
      (fun i ↦ nine_flow_nonnegative _ _ _) i)
  have h1 : d ≠ 1 → x 1 = 0 := fun hn ↦ absent_source_eq_zero d A 1 (by decide) hn ht
  have h2 : d ≠ 2 → x 2 = 0 := fun hn ↦ absent_source_eq_zero d A 2 (by decide) hn ht
  have h3 : d ≠ 3 → x 3 = 0 := fun hn ↦ absent_source_eq_zero d A 3 (by decide) hn ht
  change 1+(∑ i, max (nineRaw (nineCue d A) x i) 0) = _
  simp_rw [hr]
  change 1+(∑ i, nineRaw (nineCue d A) x i) =
    1+A+11/10+2*(x 0+x (d.castLE (by decide : 4 ≤ 9))+∑ h : Fin 4, x (nineAssociate h))
  fin_cases d <;>
    norm_num [nineRaw,nineCue,nineWeight,nineAssociate,Fin.sum_univ_succ] at * <;> linarith

theorem source_x_continuous (d : Fin 4) (A : ℝ) : Continuous (sourceX d A) := by
  unfold sourceX sourceS sourceZ
  have hc := nine_flow_continuous (nineCue d A)
  fun_prop

theorem source_x_initial (d : Fin 4) (A : ℝ) : sourceX d A 0 = 0 := by
  simp [sourceX,sourceS,sourceZ,nine_flow_initial]

theorem source_x_nonnegative (d : Fin 4) (A t : ℝ) : 0 ≤ sourceX d A t :=
  add_nonneg (add_nonneg (nine_flow_nonnegative _ _ _) (nine_flow_nonnegative _ _ _))
    (Finset.sum_nonneg fun _ _ ↦ nine_flow_nonnegative _ _ _)

theorem source_x_derivative (d : Fin 4) (hd : 0 < d.val) {A t : ℝ}
    (hA : A ∈ Icc (19/20 : ℝ) (107/100)) (ht : t ∈ Ico (0 : ℝ) H) :
    HasDerivWithinAt (sourceX d A)
      ((A+11/10)/sourcePool d A t-3/25+
        (∑ h : Fin 4, nineTarget (nineCue d A) (nineFlow (nineCue d A) t) (nineAssociate h))-
          sourceX d A t) (Ici t) t := by
  have hs := source_s_derivative d hd hA ht
  have hz := HasDerivWithinAt.fun_sum (u := Finset.univ)
    (fun (h : Fin 4) _ ↦ nine_flow_derivative (nineCue d A) (nineAssociate h) ht)
  convert hs.add hz using 1
  · rfl
  · simp only [Finset.sum_sub_distrib]
    dsimp only [sourceX,sourceZ]
    ring

theorem source_associate_target_nonnegative (d : Fin 4) (A t : ℝ) :
    0 ≤ ∑ h : Fin 4, nineTarget (nineCue d A) (nineFlow (nineCue d A) t) (nineAssociate h) :=
  Finset.sum_nonneg fun _ _ ↦ le_max_right _ _

end
end MindFormal.OverlapSource
