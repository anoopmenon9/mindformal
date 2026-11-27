import MindFormal.Example.Overlap.HeldReference
set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false

/-! Exact algebraic lift of the nine-variable comparison to one pool with
18 distinct contents. This is not an acquired-bank premise for a run. -/
namespace MindFormal.OverlapSource
noncomputable section
open scoped BigOperators

def copyEquiv : (Fin 9 × Fin 2) ≃ Fin 18 where
  toFun p := named p.1 p.2
  invFun i := (name i,copy i)
  left_inv p := Prod.ext (name_copy p.1 p.2).1 (name_copy p.1 p.2).2
  right_inv := named_name_copy

theorem sum_copies (f : Fin 18 → ℝ) :
    (∑ i, f i) = ∑ j : Fin 9, (f (named j 0)+f (named j 1)) := by
  calc
    _ = ∑ p : Fin 9 × Fin 2, f (named p.1 p.2) :=
      (Equiv.sum_comp copyEquiv f).symm
    _ = _ := by simp only [Fintype.sum_prod_type,Fin.sum_univ_two]

def liftNine (x : Fin 9 → ℝ) (i : Fin 18) : ℝ := x (name i)/2

theorem lift_nine_named (x : Fin 9 → ℝ) (i : Fin 9) (a : Fin 2) :
    liftNine x (named i a) = x i/2 := by rw [liftNine,(name_copy i a).1]

theorem main_bank_names (i j : Fin 18) :
    mainBank.matrix i j = (nineWeight (name i) (name j) : ℝ)/2 := by
  have h := main_bank_exact_lift (name i) (name j) (copy i) (copy j)
  simpa only [named_name_copy] using h

def nineRaw (u x : Fin 9 → ℝ) (i : Fin 9) : ℝ :=
  u i+∑ j, (nineWeight i j : ℝ)*x j

def nineTarget (u x : Fin 9 → ℝ) (i : Fin 9) : ℝ :=
  normalizedTarget 1 (3/50) (fun j ↦ max (nineRaw u x j) 0) i

theorem raw_exact_lift (u x : Fin 9 → ℝ) (i : Fin 18) :
    heldRaw mainBank (liftNine u) (liftNine x) i = nineRaw u x (name i)/2 := by
  unfold heldRaw nineRaw
  rw [sum_copies]
  simp only [main_bank_names,liftNine,(name_copy _ 0).1,(name_copy _ 1).1]
  have he (j : Fin 9) :
      (nineWeight (name i) j : ℝ)/2*(x j/2)+
      (nineWeight (name i) j : ℝ)/2*(x j/2) = ((nineWeight (name i) j : ℝ)*x j)/2 := by ring
  simp_rw [he]
  rw [← Finset.sum_div]
  ring

private theorem max_half (r : ℝ) : max (r/2) 0 = max r 0/2 := by
  rcases le_total 0 r with hr | hr
  · rw [max_eq_left hr,max_eq_left (div_nonneg hr (by norm_num))]
  · rw [max_eq_right hr,max_eq_right (div_nonpos_of_nonpos_of_nonneg hr (by norm_num))]
    norm_num

theorem pool_exact_lift (u x : Fin 9 → ℝ) :
    pool 1 (fun i ↦ max (heldRaw mainBank (liftNine u) (liftNine x) i) 0) =
      pool 1 (fun j ↦ max (nineRaw u x j) 0) := by
  unfold pool
  rw [sum_copies]
  simp_rw [raw_exact_lift,(name_copy _ 0).1,(name_copy _ 1).1,max_half]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem target_exact_lift (u x : Fin 9 → ℝ) (i : Fin 18) :
    heldTarget mainBank (liftNine u) (liftNine x) i = nineTarget u x (name i)/2 := by
  unfold heldTarget nineTarget normalizedTarget
  rw [pool_exact_lift]
  dsimp only
  rw [raw_exact_lift,max_half]
  change max ((max (nineRaw u x (name i)) 0/2)/pool 1 (fun j ↦ max (nineRaw u x j) 0)-3/100) 0 = _
  rw [show (max (nineRaw u x (name i)) 0/2)/pool 1 (fun j ↦ max (nineRaw u x j) 0)-3/100 =
    (max (nineRaw u x (name i)) 0/pool 1 (fun j ↦ max (nineRaw u x j) 0)-3/50)/2 by ring]
  exact max_half _

theorem drift_exact_lift (u x : Fin 9 → ℝ) :
    heldDrift mainBank (liftNine u) (liftNine x) = liftNine (nineTarget u x-x) := by
  funext i
  change heldTarget mainBank (liftNine u) (liftNine x) i-liftNine x i = _
  rw [target_exact_lift]
  simp only [liftNine,Pi.sub_apply]
  ring

end
end MindFormal.OverlapSource
