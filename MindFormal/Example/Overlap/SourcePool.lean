import MindFormal.Example.Overlap.MassBound
import MindFormal.Example.Overlap.TestCalendar
set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false

/-! The source cue and complete nine-variable pool, including all private
associates before any proof of their inactivity. -/
namespace MindFormal.OverlapSource
noncomputable section
open Set
open scoped BigOperators

def nineCue (d : Fin 4) (A : ℝ) (i : Fin 9) : ℝ :=
  if i = 0 then A else if 0 < d.val ∧ i = d.castLE (by decide : 4 ≤ 9) then 11/10 else 0

theorem test_cue_lift (d : Fin 4) (A : ℝ) : testCue d A = liftNine (nineCue d A) := by
  funext i
  unfold testCue liftNine nineCue
  split_ifs <;> norm_num

theorem nine_cue_nonnegative (d : Fin 4) {A : ℝ} (hA : A ∈ Icc (19/20 : ℝ) (107/100))
    (i : Fin 9) : 0 ≤ nineCue d A i := by
  dsimp [nineCue]
  split_ifs <;> linarith [hA.1]

theorem nine_cue_sum_le (d : Fin 4) (A : ℝ) : (∑ i, nineCue d A i) ≤ A+11/10 := by
  fin_cases d <;> norm_num [nineCue,Fin.sum_univ_succ]

theorem nine_cue_sum_dual (d : Fin 4) (hd : 0 < d.val) (A : ℝ) :
    (∑ i, nineCue d A i) = A+11/10 := by
  fin_cases d <;> norm_num [nineCue,Fin.sum_univ_succ] at *

private theorem nine_weight_nonnegative : ∀ i j : Fin 9, (0 : ℚ) ≤ nineWeight i j := by decide +kernel
private theorem nine_column_cap : ∀ j : Fin 9, (∑ i, nineWeight i j) ≤ (2 : ℚ) := by decide +kernel

theorem nine_raw_nonnegative {u x : Fin 9 → ℝ} (hu : ∀ i, 0 ≤ u i) (hx : ∀ i, 0 ≤ x i)
    (i : Fin 9) : 0 ≤ nineRaw u x i := by
  apply add_nonneg (hu i)
  exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (by exact_mod_cast nine_weight_nonnegative i j) (hx j)

theorem nine_raw_ge_input {u x : Fin 9 → ℝ} (hx : ∀ i, 0 ≤ x i) (i : Fin 9) :
    u i ≤ nineRaw u x i := by
  apply le_add_of_nonneg_right
  exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (by exact_mod_cast nine_weight_nonnegative i j) (hx j)

theorem nine_raw_sum_bound (u x : Fin 9 → ℝ) (hx : ∀ i, 0 ≤ x i) :
    (∑ i, nineRaw u x i) ≤ (∑ i, u i)+2*(∑ i, x i) := by
  have he : (∑ i, nineRaw u x i) = (∑ i, u i)+∑ j, ((∑ i, (nineWeight i j : ℝ))*x j) := by
    simp only [nineRaw,Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_comm]
    simp_rw [Finset.sum_mul]
  rw [he]
  apply add_le_add le_rfl
  calc
    _ ≤ ∑ j, (2 : ℝ)*x j := by
      apply Finset.sum_le_sum
      intro j _
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast nine_column_cap j) (hx j)
    _ = _ := (Finset.mul_sum _ _ _).symm

def sourcePool (d : Fin 4) (A t : ℝ) : ℝ :=
  pool 1 (fun j ↦ max (nineRaw (nineCue d A) (nineFlow (nineCue d A) t) j) 0)

theorem source_pool_positive (d : Fin 4) (A t : ℝ) : 0 < sourcePool d A t :=
  pool_pos 1 _ (by norm_num) (fun _ ↦ le_max_right _ _)

theorem source_pool_upper (d : Fin 4) {A t : ℝ}
    (hA : A ∈ Icc (19/20 : ℝ) (107/100)) (ht : t ∈ Icc (0 : ℝ) H) :
    sourcePool d A t ≤ 101/20 := by
  let u := nineCue d A
  let x := nineFlow u t
  have hx (i : Fin 9) : 0 ≤ x i := nine_flow_nonnegative u t i
  have hr (i : Fin 9) : max (nineRaw u x i) 0 = nineRaw u x i :=
    max_eq_left (nine_raw_nonnegative (nine_cue_nonnegative d hA) hx i)
  have hb := nine_raw_sum_bound u x hx
  have hu := nine_cue_sum_le d A
  have hm := nine_flow_total_bound u ht
  change 1+(∑ i, max (nineRaw u x i) 0) ≤ 101/20
  simp_rw [hr]
  dsimp only [u,x] at hb
  linarith [hA.2]

theorem source_pool_lower (d : Fin 4) (hd : 0 < d.val) {A t : ℝ}
    (hA : A ∈ Icc (19/20 : ℝ) (107/100)) : 1+A+11/10 ≤ sourcePool d A t := by
  let u := nineCue d A
  let x := nineFlow u t
  have hx (i : Fin 9) : 0 ≤ x i := nine_flow_nonnegative u t i
  have hr (i : Fin 9) : max (nineRaw u x i) 0 = nineRaw u x i :=
    max_eq_left (nine_raw_nonnegative (nine_cue_nonnegative d hA) hx i)
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun i _ ↦ nine_raw_ge_input (u := u) hx i)
  have hu := nine_cue_sum_dual d hd A
  change 1+A+11/10 ≤ 1+(∑ i, max (nineRaw u x i) 0)
  simp_rw [hr]
  change (∑ i, nineCue d A i) ≤ _ at hs
  rw [hu] at hs
  linarith

end
end MindFormal.OverlapSource
