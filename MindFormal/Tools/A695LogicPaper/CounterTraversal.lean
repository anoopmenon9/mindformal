import MindFormal.Tools.A695LogicPaper.Counters
import MindFormal.Tools.A695LogicPaper.SecurityEnumeration

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.A695LogicPaper.IntegerProgram

/-- Tuple traversal wires only native counter registers, not their values.
Their values are derived from the actual addition chain. -/
def referenceTuples (Q m : ℕ) (counters : Fin (Q+1) → ℕ) : List (Fin m → ℕ) :=
  (SecurityProgram.counterTuples Q m).map
    (fun u i ↦ counters ⟨u i%(Q+1),Nat.mod_lt _ (by omega)⟩)

theorem referenceTuples_length (Q m : ℕ) (counters : Fin (Q+1) → ℕ) :
    (referenceTuples Q m counters).length=(Q+1)^m := by
  simp only [referenceTuples,List.length_map,SecurityProgram.counterTuples_length]

theorem referenceTuples_bound (Q m fresh : ℕ) (counters : Fin (Q+1) → ℕ)
    (hc : ∀ i,counters i<fresh) :
    ∀ x∈referenceTuples Q m counters,∀ i,x i<fresh := by
  intro x hx
  obtain ⟨u,_,rfl⟩ := List.mem_map.mp hx
  exact fun i ↦ hc _

theorem referenceTuples_values (Q m : ℕ) (counters : Fin (Q+1) → ℕ)
    (v : Values) (hc : ∀ i,v (counters i)=i.val) :
    (referenceTuples Q m counters).map (fun x ↦ fun i ↦ v (x i))=
      SecurityProgram.counterTuples Q m := by
  unfold referenceTuples
  rw [List.map_map]
  conv_rhs => rw [← List.map_id (SecurityProgram.counterTuples Q m)]
  apply List.map_congr_left
  intro u hu
  funext i
  simp only [Function.comp_apply,hc,id_eq]
  exact Nat.mod_eq_of_lt (Nat.lt_succ_of_le
    ((SecurityProgram.mem_counterTuples Q m u).mp hu i))

end MindFormal.A695LogicPaper.IntegerProgram
