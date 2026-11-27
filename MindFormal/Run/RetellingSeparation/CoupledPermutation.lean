import MindFormal.Run.RetellingSeparation.PhysicalPermutation
import MindFormal.Run.RetellingSeparation.HistoryPermutation
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
namespace MindFormal.RetellingSeparation
noncomputable section
open Set MeasureTheory ContentPermutation
variable {H : ℝ} {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]

def physicalPermute (e : Fin N ≃ Fin N) (X : PhysicalState N n T Λ) :
    PhysicalState N n T Λ :=
  ⟨state e X.val,fun i ↦ X.property.1 (e i),fun i ↦ X.property.2 (e i)⟩

/-- The relabeled solution is native for its target world. The strict
winner premise is local to the source's actual hits and is discharged from
complete output comparisons in the construction. -/
theorem coupled_permutation (D E : PhysicalCouplingData H N n T Λ)
    (e : Fin N ≃ Fin N) (hd : E.data = D.data) (hs : E.start.val = state e D.start.val)
    (hw : ∀ t, E.driver t = state e (D.driver t)) (hp : E.pause = D.pause)
    (hg : ∀ c X i, E.guard c (physicalPermute e X) i = D.guard c X (e i))
    (hf : ∀ c X i, E.score c (physicalPermute e X) i = D.score c X (e i))
    (hu : ∀ h k : ClockHistories N,(∀ c,historyPermuted e (h c).val (k c).val) →
      ∀ t ∈ Icc 0 H,∀ i,E.world.input (k false).val t i=D.world.input (h false).val t (e i))
    (hr : ∀ h k : ClockHistories N,(∀ c,historyPermuted e (h c).val (k c).val) →
      ∀ t ∈ Icc 0 H,D.data.reward (E.world.input (k false).val t)=
        D.data.reward (D.world.input (h false).val t))
    (hwin : ∀ c m t i,((D.observe D.coupledPath c).search m).event=some (t,i) →
      ∀ j,j ≠ i → 0 ≤ D.guard c (D.coupledPath.IccExtend D.horizon_nonneg t) j →
        D.score c (D.coupledPath.IccExtend D.horizon_nonneg t) j <
          D.score c (D.coupledPath.IccExtend D.horizon_nonneg t) i) :
    E.coupledPath=ContentPermutation.candidate D D.coupledHistory e := by
  let x := ContentPermutation.candidate D D.coupledHistory e
  let k : ClockHistories N := fun c ↦
    ⟨nativeActionHistory (E.observe x c),nativeActionHistory_chronological _⟩
  have he c : ∀ m,((E.observe x c).search m).event=
      permuteEvent e ((D.observe D.coupledPath c).search m).event := by
    apply native_schedule_permute _ _ e (congrFun hp c)
    · intro t i
      exact hg c (D.coupledPath.IccExtend D.horizon_nonneg t) i
    · intro t i
      exact hf c (D.coupledPath.IccExtend D.horizon_nonneg t) i
    · exact hwin c
  have hk c : historyPermuted e (D.coupledHistory c).val (k c).val := by
    rw [(physical_coupled_solution D).2 c]
    exact native_history_permuted _ _ e (he c)
  have hx : PhysicalCoupledSolution E x k := by
    refine ⟨permuted_candidate_fixed D E _ _ e hd hs hw (hu _ _ hk) ?_ (hr _ _ hk),fun _ ↦ rfl⟩
    intro t ht i
    rw [congrFun hp true]
    exact historyPermuted_pulse e _ _ (hk true) _ t i
  exact (physical_coupled_unique E x k hx).2.symm
end
end MindFormal.RetellingSeparation
