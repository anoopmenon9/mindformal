import MindFormal.Tools.A695LogicPaper.CounterTraversal
import MindFormal.Tools.A695LogicPaper.SecurityFold

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.A695LogicPaper.IntegerProgram
open scoped BigOperators

variable {m n : ℕ}

def nativeOptimize (Q : ℕ) (pay : Fin (m+1) → Fin (n+1) → ℕ)
    (zeroReg one : ℕ) : Builder (Fin (m+2) → ℕ) :=
  bind (chain Q one zeroReg) (fun counters ↦
    let first := Fin.cons (counters ⟨Q,by omega⟩) (fun _ : Fin m ↦ zeroReg)
    bind (columnScore first pay zeroReg) (fun score ↦
      optimizeRows pay zeroReg one (counters ⟨Q,by omega⟩)
        (referenceTuples Q (m+1) counters) (Fin.cons score first)))

theorem nativeOptimize_safe (Q : ℕ) (pay : Fin (m+1) → Fin (n+1) → ℕ)
    (zeroReg one : ℕ) : Safe (nativeOptimize Q pay zeroReg one) :=
  safe_bind _ _ (chain_safe _ _ _) (fun _ ↦
    safe_bind _ _ (columnScore_safe _ _ _) (fun _ ↦ optimizeRows_safe _ _ _ _ _ _))

/-- The program starts from the represented table and zero/one constants.
The optimizer and every native counter, column, normalization test and
winner selection are conclusions of its actual arithmetic execution. -/
theorem nativeOptimize_spec (Q : ℕ) (pay : Fin (m+1) → Fin (n+1) → ℕ)
    (table : Fin (m+1) → Fin (n+1) → ℚ) (zeroReg one fresh : ℕ) (v : Values)
    (hp : ∀ i j,pay i j<fresh) (hz : zeroReg<fresh) (ho : one<fresh)
    (hzero : v zeroReg=0) (hone : v one=1)
    (hpay : ∀ i j,v (pay i j)=SecurityProgram.encodedTable table i j) :
    (nativeOptimize Q pay zeroReg one fresh).commands.length=
      Q+(2*(m+1)+n*(2*(m+1)+2))+
        (Q+1)^(m+1)*(n*(2*(m+1)+2)+5*(m+1)+7) ∧
    (∀ i,(nativeOptimize Q pay zeroReg one fresh).result i<
      (nativeOptimize Q pay zeroReg one fresh).next) ∧
    ∀ i,evaluate (nativeOptimize Q pay zeroReg one fresh).commands v
      ((nativeOptimize Q pay zeroReg one fresh).result i)=
        SecurityProgram.pack (SecurityProgram.encodedTable table)
          (SecurityProgram.optimize table Q) i := by
  let a := chain Q one zeroReg fresh
  let w := evaluate a.commands v
  have ha := chain_spec Q one zeroReg fresh ho hz v hone
  have hna := safe_next_le _ (chain_safe Q one zeroReg) fresh
  have hwa : ∀ r,r<fresh → w r=v r := fun r hr ↦
    safe_preserves _ (chain_safe _ _ _) fresh v r hr
  let counters := a.result
  let first : Fin (m+1) → ℕ := Fin.cons (counters ⟨Q,by omega⟩) (fun _ ↦ zeroReg)
  have hcounter : ∀ i,w (counters i)=i.val := by
    intro i
    exact (ha.2.2 i).trans (by rw [hzero]; omega)
  have hfirstBound : ∀ i,first i<a.next := by
    intro i
    cases i using Fin.cases with
    | zero => exact ha.2.1 _
    | succ i => exact hz.trans_le hna
  have hwtable : (fun i j ↦ w (pay i j))=SecurityProgram.encodedTable table := by
    funext i j
    exact (hwa _ (hp i j)).trans (hpay i j)
  have hwfirst : (fun i ↦ w (first i))=SecurityProgram.firstCounts m Q := by
    funext i
    cases i using Fin.cases with
    | zero => exact hcounter _
    | succ i => exact (hwa zeroReg hz).trans hzero
  let b := columnScore first pay zeroReg a.next
  let u := evaluate b.commands w
  have hb := columnScore_spec first pay zeroReg a.next w hfirstBound
    (fun i j ↦ (hp i j).trans_le hna) (hz.trans_le hna) ((hwa zeroReg hz).trans hzero)
  have hnb := safe_next_le _ (columnScore_safe first pay zeroReg) a.next
  have hub : ∀ r,r<a.next → u r=w r := fun r hr ↦
    safe_preserves _ (columnScore_safe _ _ _) a.next w r hr
  have hu : ∀ r,r<fresh → u r=v r := fun r hr ↦
    (hub r (hr.trans_le hna)).trans (hwa r hr)
  have htable : (fun i j ↦ u (pay i j))=SecurityProgram.encodedTable table := by
    funext i j
    exact (hu _ (hp i j)).trans (hpay i j)
  have hcounter' : ∀ i,u (counters i)=i.val := by
    intro i
    exact (hub _ (ha.2.1 i)).trans (hcounter i)
  have hfirst : (fun i ↦ u (first i))=SecurityProgram.firstCounts m Q := by
    funext i
    exact (hub _ (hfirstBound i)).trans (congrFun hwfirst i)
  have hscore : u b.result=tableScore (SecurityProgram.encodedTable table)
      (SecurityProgram.firstCounts m Q) := by
    exact hb.2.2.trans (by rw [hwtable,hwfirst])
  let old : Fin (m+2) → ℕ := Fin.cons b.result first
  have hbest : (fun i ↦ u (old i))=
      SecurityProgram.pack (SecurityProgram.encodedTable table)
        (SecurityProgram.firstCounts m Q) := by
    funext i
    cases i using Fin.cases with
    | zero => exact hscore
    | succ i => exact congrFun hfirst i
  have hbound : ∀ i,old i<b.next := by
    intro i
    cases i using Fin.cases with
    | zero => exact hb.2.1
    | succ i => exact (hfirstBound i).trans_le hnb
  let xs := referenceTuples Q (m+1) counters
  have hx : ∀ x∈xs,∀ i,x i<b.next := referenceTuples_bound Q (m+1) b.next counters
    (fun i ↦ (ha.2.1 i).trans_le hnb)
  have hr := optimizeRows_spec pay zeroReg one (counters ⟨Q,by omega⟩) xs old b.next u
    (fun i j ↦ (hp i j).trans_le (hna.trans hnb)) (hz.trans_le (hna.trans hnb))
    (ho.trans_le (hna.trans hnb)) ((ha.2.1 _).trans_le hnb) hx hbound
    ((hu zeroReg hz).trans hzero) ((hu one ho).trans hone)
  have hvalues : xs.map (fun x ↦ fun i ↦ u (x i))=SecurityProgram.counterTuples Q (m+1) :=
    referenceTuples_values Q (m+1) counters u hcounter'
  change (a.commands++(b.commands++
    (optimizeRows pay zeroReg one (counters ⟨Q,by omega⟩) xs old b.next).commands)).length=_ ∧
      _ ∧ _
  refine ⟨?_,hr.2.1,?_⟩
  · have hla : a.commands.length=Q := ha.1
    have hlb : b.commands.length=2*(m+1)+n*(2*(m+1)+2) := hb.1
    have hlx : xs.length=(Q+1)^(m+1) := referenceTuples_length _ _ _
    simp only [List.length_append,hla,hlb,hr.1,hlx]
    omega
  · intro i
    change evaluate (a.commands++(b.commands++
      (optimizeRows pay zeroReg one (counters ⟨Q,by omega⟩) xs old b.next).commands)) v
      ((optimizeRows pay zeroReg one (counters ⟨Q,by omega⟩) xs old b.next).result i)=_
    rw [evaluate_append,evaluate_append]
    change evaluate
      (optimizeRows pay zeroReg one (counters ⟨Q,by omega⟩) xs old b.next).commands u
      ((optimizeRows pay zeroReg one (counters ⟨Q,by omega⟩) xs old b.next).result i)=_
    rw [hr.2.2 i,htable,hcounter',hvalues,hbest,SecurityProgram.packed_optimizer]

end MindFormal.A695LogicPaper.IntegerProgram
