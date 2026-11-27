import MindFormal.Tools.A695LogicPaper.ChooseTrial
import MindFormal.Tools.A695LogicPaper.ColumnScore

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.A695LogicPaper.IntegerProgram
open scoped BigOperators

def trialChoice {m n : ℕ} (pay : Fin m → Fin (n+1) → ℕ) (Q : ℕ)
    (old : Fin (m+1) → ℕ) (trial : Fin m → ℕ) : Fin (m+1) → ℕ :=
  if (∑ i,trial i)=Q ∧ old 0<tableScore pay trial then Fin.cons (tableScore pay trial) trial
  else old

def trialStep {m n : ℕ} (x : Fin m → ℕ) (pay : Fin m → Fin (n+1) → ℕ)
    (zeroReg one denominator : ℕ) (old : Fin (m+1) → ℕ) : Builder (Fin (m+1) → ℕ) :=
  bind (columnScore x pay zeroReg) (fun score ↦
    bind (dot m x (fun _ ↦ one) zeroReg) (fun total ↦
      chooseTrial one total denominator old (Fin.cons score x)))

theorem trialStep_safe {m n : ℕ} (x : Fin m → ℕ) (pay : Fin m → Fin (n+1) → ℕ)
    (zeroReg one denominator : ℕ) (old : Fin (m+1) → ℕ) :
    Safe (trialStep x pay zeroReg one denominator old) :=
  safe_bind _ _ (columnScore_safe _ _ _) (fun _ ↦
    safe_bind _ _ (dot_safe _ _ _ _) (fun _ ↦ chooseTrial_safe _ _ _ _ _))

theorem trialStep_spec {m n : ℕ} (x : Fin m → ℕ) (pay : Fin m → Fin (n+1) → ℕ)
    (zeroReg one denominator : ℕ) (old : Fin (m+1) → ℕ) (fresh : ℕ) (v : Values)
    (hx : ∀ i,x i<fresh) (hp : ∀ i j,pay i j<fresh)
    (hz : zeroReg<fresh) (ho : one<fresh) (hd : denominator<fresh)
    (hb : ∀ i,old i<fresh) (hzero : v zeroReg=0) (hone : v one=1) :
    (trialStep x pay zeroReg one denominator old fresh).commands.length=
      n*(2*m+2)+5*m+7 ∧
    (∀ i,(trialStep x pay zeroReg one denominator old fresh).result i<
      (trialStep x pay zeroReg one denominator old fresh).next) ∧
    ∀ i,evaluate (trialStep x pay zeroReg one denominator old fresh).commands v
      ((trialStep x pay zeroReg one denominator old fresh).result i)=
        trialChoice (fun i j ↦ v (pay i j)) (v denominator) (fun i ↦ v (old i))
          (fun i ↦ v (x i)) i := by
  let a := columnScore x pay zeroReg fresh
  let w := evaluate a.commands v
  have ha := columnScore_spec x pay zeroReg fresh v hx hp hz hzero
  have hna := safe_next_le _ (columnScore_safe x pay zeroReg) fresh
  have hwa : ∀ r,r<fresh → w r=v r := fun r hr ↦
    safe_preserves _ (columnScore_safe _ _ _) fresh v r hr
  let b := dot m x (fun _ ↦ one) zeroReg a.next
  let u := evaluate b.commands w
  have hdots := dot_spec m x (fun _ ↦ one) zeroReg a.next
    (fun i ↦ (hx i).trans_le hna) (fun _ ↦ ho.trans_le hna) (hz.trans_le hna)
    w ((hwa zeroReg hz).trans hzero)
  have hnb := safe_next_le _ (dot_safe m x (fun _ ↦ one) zeroReg) a.next
  have hub : ∀ r,r<a.next → u r=w r := fun r hr ↦
    safe_preserves _ (dot_safe _ _ _ _) a.next w r hr
  have hu : ∀ r,r<fresh → u r=v r := fun r hr ↦
    (hub r (hr.trans_le hna)).trans (hwa r hr)
  have htrialBound : ∀ i,(Fin.cons a.result x : Fin (m+1) → ℕ) i<b.next := by
    intro i
    cases i using Fin.cases with
    | zero => exact ha.2.1.trans_le hnb
    | succ i => exact (hx i).trans_le (hna.trans hnb)
  have hc := chooseTrial_spec one b.result denominator old (Fin.cons a.result x)
    b.next u (ho.trans_le (hna.trans hnb)) hdots.2.1 (hd.trans_le (hna.trans hnb))
    (fun i ↦ (hb i).trans_le (hna.trans hnb)) htrialBound ((hu one ho).trans hone)
  have htotal : u b.result=∑ i,v (x i) := by
    refine hdots.2.2.trans ?_
    apply Finset.sum_congr rfl
    intro i _
    rw [hwa _ (hx i),hwa one ho,hone,Nat.mul_one]
  have hscore : u a.result=tableScore (fun i j ↦ v (pay i j)) (fun i ↦ v (x i)) :=
    (hub a.result ha.2.1).trans ha.2.2
  have htrial : ∀ i,u ((Fin.cons a.result x : Fin (m+1) → ℕ) i)=
      (Fin.cons (tableScore (fun i j ↦ v (pay i j)) (fun i ↦ v (x i)))
        (fun i ↦ v (x i)) : Fin (m+1) → ℕ) i := by
    intro i
    cases i using Fin.cases with
    | zero => exact hscore
    | succ i => exact hu _ (hx i)
  change (a.commands++(b.commands++
    (chooseTrial one b.result denominator old (Fin.cons a.result x) b.next).commands)).length=_ ∧
      _ ∧ _
  refine ⟨?_,hc.2.1,?_⟩
  · have hla : a.commands.length=2*m+n*(2*m+2) := ha.1
    have hlb : b.commands.length=2*m := hdots.1
    simp only [List.length_append,hla,hlb,hc.1]
    omega
  · intro i
    change evaluate (a.commands++(b.commands++
      (chooseTrial one b.result denominator old (Fin.cons a.result x) b.next).commands)) v
      ((chooseTrial one b.result denominator old (Fin.cons a.result x) b.next).result i)=_
    rw [evaluate_append,evaluate_append]
    change evaluate
      (chooseTrial one b.result denominator old (Fin.cons a.result x) b.next).commands u
      ((chooseTrial one b.result denominator old (Fin.cons a.result x) b.next).result i)=_
    rw [hc.2.2 i,htotal,hu _ hd,hu _ (hb 0),htrial i,hu _ (hb i)]
    simp only [Fin.cons_zero,hscore,trialChoice]
    split_ifs <;> rfl

end MindFormal.A695LogicPaper.IntegerProgram
