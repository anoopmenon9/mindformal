import MindFormal.Example.ChoicePreparations.PoolConditional

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.ChoicePreparations.Pool
noncomputable section

/-- PI6.2: the numerical crossing and all native finite-test reserves are
proved from one common pair table. This lemma alone asserts no acquisition. -/
theorem numerical_tests {e : ℝ} (he : e < 1/400) :
    pool (3/10) (loads false)=3 ∧ pool (3/10) (loads true)=9/2 ∧
    (∀ i, e < need i) ∧
    (∀ m j, j≠winner m → 0 < target m j →
      (need (winner m)+e)*target m j < (need j-e)*target m (winner m)) ∧
    ∀ m, need (winner m)+e < referenceActivity 1 (target m (winner m)) 0 3 := by
  exact ⟨pools.1,pools.2,(pair_margins he false).1,
    fun m ↦ (pair_margins he m).2,deadlines he⟩

end
end MindFormal.ChoicePreparations.Pool
