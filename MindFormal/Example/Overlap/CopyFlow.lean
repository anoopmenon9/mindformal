import MindFormal.Example.Overlap.ReferenceRegularity
import MindFormal.Example.Overlap.DynamicsLift
set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false

/-! Equal-copy dynamics of the constructed constant-input comparison.
The eighteen targets share their original single global pool throughout. -/
namespace MindFormal.OverlapSource
noncomputable section
open Set MeasureTheory
open scoped BigOperators

theorem target_copy_equal (u : Fin 9 → ℝ) (x : Fin 18 → ℝ) (i : Fin 9) :
    heldTarget mainBank (liftNine u) x (named i 0) =
      heldTarget mainBank (liftNine u) x (named i 1) := by
  have hr : heldRaw mainBank (liftNine u) x (named i 0) =
      heldRaw mainBank (liftNine u) x (named i 1) := by
    simp only [heldRaw,lift_nine_named,main_bank_names,(name_copy i 0).1,(name_copy i 1).1]
  unfold heldTarget normalizedTarget
  dsimp only
  rw [hr]

theorem constant_reference_copy (u : Fin 9 → ℝ) (i : Fin 9) (t : HorizonTime H) :
    (constantReference mainBank (liftNine u)).path t (named i 0) =
      (constantReference mainBank (liftNine u)).path t (named i 1) := by
  have hq :
      (fun s ↦ heldTarget mainBank (liftNine u)
        ((constantReference mainBank (liftNine u)).path.IccExtend (by norm_num [H]) s) (named i 0)) =
      (fun s ↦ heldTarget mainBank (liftNine u)
        ((constantReference mainBank (liftNine u)).path.IccExtend (by norm_num [H]) s) (named i 1)) :=
    funext fun _ ↦ target_copy_equal u _ i
  rw [constant_reference_response mainBank (liftNine u) (named i 0) t,
    constant_reference_response mainBank (liftNine u) (named i 1) t,hq]

theorem constant_reference_copy_all (u : Fin 9 → ℝ) (i : Fin 9) (a : Fin 2) (t : HorizonTime H) :
    (constantReference mainBank (liftNine u)).path t (named i a) =
      (constantReference mainBank (liftNine u)).path t (named i 0) := by
  fin_cases a
  · rfl
  · exact (constant_reference_copy u i t).symm

def nineFlow (u : Fin 9 → ℝ) (t : ℝ) (i : Fin 9) : ℝ :=
  2*(constantReference mainBank (liftNine u)).path.IccExtend (by norm_num [H]) t (named i 0)

theorem nine_flow_lift (u : Fin 9 → ℝ) (t : ℝ) :
    (constantReference mainBank (liftNine u)).path.IccExtend (by norm_num [H]) t =
      liftNine (nineFlow u t) := by
  let R := constantReference mainBank (liftNine u)
  let τ := projIcc 0 H (by norm_num [H]) t
  have he (i : Fin 18) : R.path τ i = R.path τ (named (name i) 0) := by
    calc
      _ = R.path τ (named (name i) (copy i)) :=
        congrArg (fun j ↦ R.path τ j) (named_name_copy i).symm
      _ = _ := constant_reference_copy_all u (name i) (copy i) τ
  funext i
  change R.path τ i = (2*R.path τ (named (name i) 0))/2
  rw [he i]
  ring

theorem nine_flow_continuous (u : Fin 9 → ℝ) : Continuous (nineFlow u) := by
  unfold nineFlow
  fun_prop

theorem nine_flow_initial (u : Fin 9 → ℝ) : nineFlow u 0 = 0 := by
  funext i
  unfold nineFlow
  rw [show (constantReference mainBank (liftNine u)).path.IccExtend (by norm_num [H]) 0 =
    (constantReference mainBank (liftNine u)).path ⟨0,by norm_num [H],by norm_num [H]⟩ from
      Set.IccExtend_val _ _ ⟨0,by norm_num [H],by norm_num [H]⟩]
  rw [reference_initial]
  simp

theorem nine_flow_nonnegative (u : Fin 9 → ℝ) (t : ℝ) (i : Fin 9) : 0 ≤ nineFlow u t i := by
  unfold nineFlow
  apply mul_nonneg (by norm_num)
  let R := constantReference mainBank (liftNine u)
  let τ := projIcc 0 H (by norm_num [H]) t
  change 0 ≤ R.path τ (named i 0)
  have hs := (reference_scalar_dynamics mainBank (fun _ ↦ liftNine u) R (named i 0)).nonnegative τ
  exact hs

theorem nine_flow_derivative (u : Fin 9 → ℝ) (i : Fin 9) {t : ℝ} (ht : t ∈ Ico (0 : ℝ) H) :
    HasDerivWithinAt (fun s ↦ nineFlow u s i)
      (nineTarget u (nineFlow u t) i-nineFlow u t i) (Ici t) t := by
  have hd := (constant_reference_derivative mainBank (liftNine u) (named i 0) ht).const_mul 2
  have he :
      2*(heldTarget mainBank (liftNine u)
        ((constantReference mainBank (liftNine u)).path.IccExtend (by norm_num [H]) t) (named i 0)-
        (constantReference mainBank (liftNine u)).path.IccExtend (by norm_num [H]) t (named i 0)) =
      nineTarget u (nineFlow u t) i-nineFlow u t i := by
    rw [nine_flow_lift,target_exact_lift,(name_copy i 0).1,lift_nine_named]
    ring
  exact hd.congr_deriv he

end
end MindFormal.OverlapSource
