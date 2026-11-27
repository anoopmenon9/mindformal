import MindFormal.Tools.A652Semantic.Battery

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.A652Semantic
noncomputable section
attribute [local instance] Classical.decEq Classical.propDecidable

def portCode : Port → Fin 4
  | (false,false) => 0
  | (false,true) => 1
  | (true,false) => 2
  | (true,true) => 3

def decodePort (i : Fin 4) : Port := (decide (2 ≤ i.val),decide (i.val%2=1))

def portEquiv : Port ≃ Fin 4 where
  toFun := portCode
  invFun := decodePort
  left_inv := by rintro ⟨b,c⟩; cases b <;> cases c <;> decide
  right_inv := by intro i; fin_cases i <;> decide

theorem code_group (a b : Port) : (portCode a).val/2=(portCode b).val/2 ↔ a.1=b.1 := by
  rcases a with ⟨a,c⟩
  rcases b with ⟨b,d⟩
  cases a <;> cases b <;> cases c <;> cases d <;> decide

def wordSet (w : Word) : Finset (Fin 4) := Finset.univ.image (fun k ↦ portCode (w.2 k))

theorem wordSet_card (w : Word) : (wordSet w).card ≤ 3 := by
  calc (wordSet w).card ≤ (Finset.univ : Finset (Fin w.1.val)).card := Finset.card_image_le
    _ = w.1.val := by simp
    _ ≤ 3 := by have h:=w.1.isLt; omega

theorem word_represented (w : Word) (i : Port) :
    (∃ j ∈ wordSet w,(portCode i).val/2=j.val/2) ↔
      entails (Set.ofPred fun p ↦ p ∈ w.list) i := by
  rw [entails_iff_closure]
  simp only [wordSet,Finset.mem_image,Finset.mem_univ,true_and,Word.list,List.mem_ofFn,
    closure,Set.mem_ofPred_eq]
  constructor
  · rintro ⟨j,⟨k,rfl⟩,he⟩
    exact ⟨w.2 k,⟨k,rfl⟩,((code_group i (w.2 k)).mp he).symm⟩
  · rintro ⟨j,⟨k,rfl⟩,he⟩
    exact ⟨portCode (w.2 k),⟨k,rfl⟩,(code_group i (w.2 k)).mpr he.symm⟩

end
end MindFormal.A652Semantic
