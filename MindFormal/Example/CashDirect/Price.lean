import MindFormal.Example.CashDirect.Native
import MindFormal.Run.NativeRecordSpace

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.CashDirect
noncomputable section
open Set MeasureTheory
open scoped NNReal
attribute [local instance] Classical.decEq Classical.propDecidable

/-- The external instrument reads just two actual binary acts, in descending
amount order. Any missing, nonbinary or unbracketed word is failure. -/
def decode (word : Fin 3 → Content ⊕ Unit) : Option ℝ :=
  if word 0=Sum.inl (command 1) ∧ word 1=Sum.inl (command 0)
    then some (1/8) else none

def decodeInterval (word : Fin 3 → Content ⊕ Unit) : Option (ℝ × ℝ) :=
  (decode word).map (fun _ ↦ (queryAmount 0,queryAmount 1))

/-- The measurable result uses the standard disjoint-union failure marker. -/
def priceResult (word : Fin 3 → Content ⊕ Unit) : ℝ ⊕ Unit :=
  (decode word).elim (Sum.inr ()) Sum.inl

def intervalResult (word : Fin 3 → Content ⊕ Unit) : (ℝ × ℝ) ⊕ Unit :=
  (decodeInterval word).elim (Sum.inr ()) Sum.inl

theorem decode_sound (word : Fin 3 → Content ⊕ Unit) {p : ℝ}
    (hp : decode word=some p) :
    word 0=Sum.inl (command 1) ∧ word 1=Sum.inl (command 0) ∧
      p=1/8 ∧ p ∈ Icc (queryAmount 0) (queryAmount 1) := by
  unfold decode at hp
  split_ifs at hp with hw
  · have h := Option.some.inj hp
    subst p
    exact ⟨hw.1,hw.2,rfl,by norm_num [queryAmount]⟩

theorem price_error :
    amountRead (queryAmount 0) < prospectRead-2*(1/100000)/scale ∧
    prospectRead+2*(1/100000)/scale < amountRead (queryAmount 1) ∧
    |(1/8:ℝ)-root| ≤ (2*(1/100000)/scale)/(1/4)+1/100 ∧
    (2*(1/100000)/scale)/(1/4)+1/100 < root-meanAmount ∧
    meanAmount < (1/8:ℝ) := by
  norm_num [amountRead,queryAmount,prospectRead,scale,root,meanAmount]

variable {Ω : Type*} [MeasurableSpace Ω]
  (G : EquationGround Ω Coord) (hG : CompletedEquationGround G)
  (changed : Bool) (ω : Ω)

def word : Fin 3 → Content ⊕ Unit := fun j ↦
  ((experiment G hG changed).supportRecord horizon false j.val ω).2

theorem word_measurable : Measurable (word G hG changed) := by
  exact Measurable.of_eval fun j ↦
    ((experiment G hG changed).support_record_measurable horizon false j.val).snd

theorem price_measurable : Measurable (fun ω ↦ priceResult (word G hG changed ω)) :=
  (measurable_of_countable priceResult).comp (word_measurable G hG changed)

theorem interval_measurable :
    Measurable (fun ω ↦ intervalResult (word G hG changed ω)) :=
  (measurable_of_countable intervalResult).comp (word_measurable G hG changed)

theorem native_labels (hω : GoodRun G hG changed ω) (j : Fin 3) :
    word G hG changed ω j=Sum.inl (command (winnerAt changed j)) := by
  obtain ⟨t,_,he⟩ := native_three G hG changed ω hω j
  exact congrArg Prod.snd he

theorem native_price (hω : GoodRun G hG changed ω) :
    decode (word G hG changed ω)=some (1/8) ∧
    decodeInterval (word G hG changed ω)=some (queryAmount 0,queryAmount 1) ∧
    |(1/8:ℝ)-root| ≤ (2*(1/100000)/scale)/(1/4)+1/100 ∧
    meanAmount < (1/8:ℝ) := by
  have h0 := native_labels G hG changed ω hω 0
  have h1 := native_labels G hG changed ω hω 1
  norm_num [winnerAt] at h0 h1
  have hd : decode (word G hG changed ω)=some (1/8) := by
    simp [decode,h0,h1]
  exact ⟨hd,by simp [decodeInterval,hd],price_error.2.2.1,price_error.2.2.2.2⟩

end
end MindFormal.CashDirect
