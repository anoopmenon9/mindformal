import MindFormal.Run.PhysicalCoupledUniqueness
import MindFormal.Chapters.Ch06.ResponsiveConsequences.Prescribed
set_option linter.style.header false
set_option linter.style.whitespace false
namespace MindFormal.ResponsiveConsequences
noncomputable section
open Set

/-- Cursors increase in the existing merged causal construction, including
steps that merely resolve a release or an expiry. -/
theorem iterate_cursor {H : ℝ} {N : ℕ} {E : Type*} [TopologicalSpace E]
    {F : CoupledFlow H N E} (P : CoupledPrefix F) (j k : ℕ) (hjk : j ≤ k) :
    (((CoupledPrefix.step^[j]) P).time : ℝ) ≤ ((CoupledPrefix.step^[k]) P).time := by
  induction k with
  | zero => have hj : j=0 := Nat.eq_zero_of_le_zero hjk; subst j; rfl
  | succ k ih =>
    by_cases hj : j ≤ k
    · exact (ih hj).trans (by
        rw [Function.iterate_succ_apply']
        exact (coupled_next_bounds ((CoupledPrefix.step^[k]) P)).1)
    · have he : j=k+1 := by omega
      subst j; rfl

/-- Completed prefixes and all their native events transfer to the final
coupled response through their cursor. This discharges the source's use of
the bounding continuation: inserted acts affect only its strict future. -/
theorem iterate_paths {H : ℝ} {N : ℕ} {E : Type*} [TopologicalSpace E]
    {F : CoupledFlow H N E} (P : CoupledPrefix F) (j k : ℕ) (hjk : j ≤ k) :
    ∀ t : HorizonTime H, t ≤ ((CoupledPrefix.step^[j]) P).time →
      F.path ((CoupledPrefix.step^[j]) P).history t =
        F.path ((CoupledPrefix.step^[k]) P).history t := by
  induction k with
  | zero =>
    have hj : j=0 := Nat.eq_zero_of_le_zero hjk
    subst j; intro t _; rfl
  | succ k ih =>
    by_cases hj : j ≤ k
    · intro t ht
      calc
        _ = F.path ((CoupledPrefix.step^[k]) P).history t := ih hj t ht
        _ = F.path ((CoupledPrefix.step^[k+1]) P).history t := by
          rw [Function.iterate_succ_apply']
          apply coupled_step_paths
          exact ht.trans ((iterate_cursor P j k hj).trans
            (coupled_next_bounds ((CoupledPrefix.step^[k]) P)).1)
    · have he : j=k+1 := by omega
      subst j; intro t _; rfl

/-- A newly accepted protected root is an event of the original final
native history. No winning label or path agreement is an assumption. -/
theorem accepted_transfer {H : ℝ} {N : ℕ} {E : Type*} [TopologicalSpace E]
    {F : CoupledFlow H N E} (P : CoupledPrefix F) (j k : ℕ) (hjk : j < k)
    (c : Bool) (w : Fin N)
    (hit : ((F.schedule ((CoupledPrefix.step^[j]) P).history c).search
      (((CoupledPrefix.step^[j]) P).count c)).event =
        some (((CoupledPrefix.step^[j]) P).nextValue,w)) :
    ((F.schedule ((CoupledPrefix.step^[k]) P).history c).search
      (((CoupledPrefix.step^[j]) P).count c)).event =
        some (((CoupledPrefix.step^[j]) P).nextValue,w) := by
  let Q := ((CoupledPrefix.step^[j]) P)
  have first := coupled_schedule_transfer F Q.history Q.stepHistory Q.nextTime
    (coupled_step_paths Q) c (Q.count c) Q.nextValue w hit le_rfl
  have paths := iterate_paths P (j+1) k hjk
  rw [Function.iterate_succ_apply'] at paths
  exact coupled_schedule_transfer F Q.stepHistory ((CoupledPrefix.step^[k]) P).history
    Q.nextTime paths c (Q.count c) Q.nextValue w first le_rfl

/-- A released selection inherits its preceding native event's shift
exactly; no Lipschitz argument is applied across the discontinuous race. -/
theorem release_shift {N : ℕ} {g score g' score' : ℝ → Fin N → ℝ}
    {H H' pause : ℝ} (S : NativeSchedule g score H pause)
    (R : NativeSchedule g' score' H' pause) (k : ℕ) (t τ : ℝ) (i w : Fin N)
    (actual : (S.search k).event=some (t,i))
    (reference : (R.search k).event=some (τ,w)) :
    |S.release (k+1)-R.release (k+1)|=|t-τ| := by
  rw [S.next_release k t i actual,R.next_release k τ w reference]
  simp only [add_sub_add_right_eq_sub]

end
end MindFormal.ResponsiveConsequences
