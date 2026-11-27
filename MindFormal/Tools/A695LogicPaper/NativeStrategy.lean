import MindFormal.Tools.A695LogicPaper.NativeOptimizer
import MindFormal.Tools.A695LogicPaper.NativeSampler

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.A695LogicPaper.IntegerProgram

def nativeStrategy {m n : ℕ} (Q : ℕ) (pay : Fin (m+1) → Fin (n+1) → ℕ)
    (zeroReg one bound : ℕ) (candidates : List ℕ) : Builder (Fin 3 → ℕ) :=
  bind (nativeOptimize Q pay zeroReg one) (fun packed ↦
    nativeSampler (fun i : Fin (m+1) ↦ packed i.succ) zeroReg one bound candidates)

theorem nativeStrategy_safe {m n : ℕ} (Q : ℕ) (pay : Fin (m+1) → Fin (n+1) → ℕ)
    (zeroReg one bound : ℕ) (candidates : List ℕ) :
    Safe (nativeStrategy Q pay zeroReg one bound candidates) :=
  safe_bind _ _ (nativeOptimize_safe _ _ _ _)
    (fun _ ↦ nativeSampler_safe _ _ _ _ _)

/-- A single command list computes the rational-table grid optimizer,
rejects its own candidate words, computes the selected row and writes the
found/sample/action triple. The inputs include no strategy or optimizer. -/
theorem nativeStrategy_spec {m n : ℕ} (Q : ℕ)
    (pay : Fin (m+1) → Fin (n+1) → ℕ) (table : Fin (m+1) → Fin (n+1) → ℚ)
    (zeroReg one bound : ℕ) (candidates : List ℕ) (fresh : ℕ) (v : Values)
    (hp : ∀ i j,pay i j<fresh) (hz : zeroReg<fresh) (ho : one<fresh) (hq : bound<fresh)
    (hx : ∀ r∈candidates,r<fresh) (hzero : v zeroReg=0) (hone : v one=1)
    (hbound : v bound+1=Q)
    (htable : ∀ i j,v (pay i j)=SecurityProgram.encodedTable table i j) :
    (nativeStrategy Q pay zeroReg one bound candidates fresh).commands.length=
      Q+(2*(m+1)+n*(2*(m+1)+2))+
        (Q+1)^(m+1)*(n*(2*(m+1)+2)+5*(m+1)+7)+5*candidates.length+4*m+1 ∧
    (∀ i,(nativeStrategy Q pay zeroReg one bound candidates fresh).result i<
      (nativeStrategy Q pay zeroReg one bound candidates fresh).next) ∧
    let accepted := (candidates.map v).foldl (remember Q) none
    ∀ i,evaluate (nativeStrategy Q pay zeroReg one bound candidates fresh).commands v
      ((nativeStrategy Q pay zeroReg one bound candidates fresh).result i)=
        ![sampleState accepted 0,sampleState accepted 1,
          (SecurityProgram.selectCount (SecurityProgram.optimize table Q)
            (accepted.getD 0)).val] i := by
  let a := nativeOptimize Q pay zeroReg one fresh
  let w := evaluate a.commands v
  have ha := nativeOptimize_spec Q pay table zeroReg one fresh v hp hz ho hzero hone htable
  have hn : fresh≤a.next := safe_next_le _ (nativeOptimize_safe _ _ _ _) fresh
  have hpres : ∀ r,r<fresh → w r=v r := fun r hr ↦
    safe_preserves _ (nativeOptimize_safe _ _ _ _) fresh v r hr
  let counts : Fin (m+1) → ℕ := fun i ↦ a.result i.succ
  have hc : ∀ i,counts i<a.next := fun i ↦ ha.2.1 i.succ
  have hv : (fun i ↦ w (counts i))=SecurityProgram.optimize table Q := by
    funext i
    exact ha.2.2 i.succ
  let b := nativeSampler counts zeroReg one bound candidates a.next
  have hb := nativeSampler_spec counts zeroReg one bound candidates a.next Q w hc
    (hz.trans_le hn) (ho.trans_le hn) (hq.trans_le hn)
    (fun r hr ↦ (hx r hr).trans_le hn) ((hpres _ hz).trans hzero)
    ((hpres _ ho).trans hone) (by rw [hpres bound hq]; exact hbound)
  have hal : a.commands.length=Q+(2*(m+1)+n*(2*(m+1)+2))+
      (Q+1)^(m+1)*(n*(2*(m+1)+2)+5*(m+1)+7) := ha.1
  have hbl : b.commands.length=5*candidates.length+4*m+1 := hb.1
  have hm : candidates.map w=candidates.map v := by
    apply List.map_congr_left
    exact fun r hr ↦ hpres _ (hx r hr)
  change (a.commands++b.commands).length=_ ∧ _ ∧ _
  refine ⟨?_,hb.2.1,?_⟩
  · rw [List.length_append,hal,hbl]
    omega
  · dsimp only
    intro i
    change evaluate (a.commands++b.commands) v (b.result i)=_
    rw [evaluate_append]
    have h := hb.2.2 i
    rw [hm,hv] at h
    exact h

end MindFormal.A695LogicPaper.IntegerProgram
