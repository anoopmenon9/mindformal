import MindFormal.Tools.A695LogicPaper.AcceptFlag
import MindFormal.Tools.A695LogicPaper.SelectRegisters

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.A695LogicPaper.IntegerProgram

def chooseTrial {m : ℕ} (one total denominator : ℕ) (old trial : Fin (m+1) → ℕ) :
    Builder (Fin (m+1) → ℕ) :=
  bind (acceptFlag one total denominator (old 0) (trial 0)) (fun flag ↦
    selectRegisters (m+1) flag old trial)

theorem chooseTrial_safe {m : ℕ} (one total denominator : ℕ) (old trial : Fin (m+1) → ℕ) :
    Safe (chooseTrial one total denominator old trial) :=
  safe_bind _ _ (acceptFlag_safe _ _ _ _ _) (fun _ ↦ selectRegisters_safe _ _ _ _)

theorem chooseTrial_spec {m : ℕ} (one total denominator : ℕ)
    (old trial : Fin (m+1) → ℕ) (n : ℕ) (v : Values)
    (ho : one<n) (ht : total<n) (hd : denominator<n)
    (hb : ∀ i,old i<n) (hs : ∀ i,trial i<n) (hone : v one=1) :
    (chooseTrial one total denominator old trial n).commands.length=m+7 ∧
      (∀ i,(chooseTrial one total denominator old trial n).result i<
        (chooseTrial one total denominator old trial n).next) ∧
      ∀ i,evaluate (chooseTrial one total denominator old trial n).commands v
        ((chooseTrial one total denominator old trial n).result i)=
          if v total=v denominator ∧ v (old 0)<v (trial 0) then v (trial i) else v (old i) := by
  let a := acceptFlag one total denominator (old 0) (trial 0) n
  let w := evaluate a.commands v
  have ha := acceptFlag_spec one total denominator (old 0) (trial 0) n v
    ho ht hd (hb 0) (hs 0) hone
  have hn : n≤a.next := by rw [(acceptFlag_safe _ _ _ _ _ n).1]; omega
  have hpres : ∀ r,r<n → w r=v r := fun r hr ↦
    safe_preserves _ (acceptFlag_safe _ _ _ _ _) n v r hr
  have hr := selectRegisters_spec (m+1) a.result old trial a.next w ha.2.1
    (fun i ↦ (hb i).trans_le hn) (fun i ↦ (hs i).trans_le hn)
  change (a.commands++(selectRegisters (m+1) a.result old trial a.next).commands).length=_ ∧ _ ∧ _
  refine ⟨?_,hr.2.1,?_⟩
  · have hla : a.commands.length=6 := ha.1
    simp only [List.length_append,hla,hr.1]
    omega
  · intro i
    change evaluate (a.commands++(selectRegisters (m+1) a.result old trial a.next).commands) v
      ((selectRegisters (m+1) a.result old trial a.next).result i)=_
    rw [evaluate_append]
    change evaluate (selectRegisters (m+1) a.result old trial a.next).commands w
      ((selectRegisters (m+1) a.result old trial a.next).result i)=_
    rw [hr.2.2 i]
    have hav : w a.result=(decide (v total=v denominator ∧ v (old 0)<v (trial 0))).toNat :=
      ha.2.2
    rw [hav,hpres _ (hb i),hpres _ (hs i)]
    by_cases h : v total=v denominator ∧ v (old 0)<v (trial 0) <;> simp [h]

end MindFormal.A695LogicPaper.IntegerProgram
