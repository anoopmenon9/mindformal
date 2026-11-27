import MindFormal.Tools.A695LogicPaper.NativeSelection

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.A695LogicPaper.IntegerProgram

def nativeSampler {m : ℕ} (counts : Fin (m+1) → ℕ) (zeroReg one bound : ℕ)
    (candidates : List ℕ) : Builder (Fin 3 → ℕ) :=
  bind (rejectionLoop zeroReg one bound candidates (fun _ ↦ zeroReg)) (fun state ↦
    bind (nativeSelection counts zeroReg one (state 1)) (fun action ↦
      ret ![state 0,state 1,action]))

theorem nativeSampler_safe {m : ℕ} (counts : Fin (m+1) → ℕ) (zeroReg one bound : ℕ)
    (candidates : List ℕ) : Safe (nativeSampler counts zeroReg one bound candidates) :=
  safe_bind _ _ (rejectionLoop_safe _ _ _ _ _)
    (fun _ ↦ safe_bind _ _ (nativeSelection_safe _ _ _ _) (fun _ ↦ safe_ret _))

/-- The sampler writes its found flag, first accepted integer and selected
action. No part of the candidate loop or cumulative search is omitted. -/
theorem nativeSampler_spec {m : ℕ} (counts : Fin (m+1) → ℕ) (zeroReg one bound : ℕ)
    (candidates : List ℕ) (fresh Q : ℕ) (v : Values)
    (hc : ∀ i,counts i<fresh) (hz : zeroReg<fresh) (ho : one<fresh) (hq : bound<fresh)
    (hx : ∀ r∈candidates,r<fresh) (hzero : v zeroReg=0) (hone : v one=1)
    (hbound : v bound+1=Q) :
    (nativeSampler counts zeroReg one bound candidates fresh).commands.length=
      5*candidates.length+4*m+1 ∧
    (∀ i,(nativeSampler counts zeroReg one bound candidates fresh).result i<
      (nativeSampler counts zeroReg one bound candidates fresh).next) ∧
    let accepted := (candidates.map v).foldl (remember Q) none
    ∀ i,evaluate (nativeSampler counts zeroReg one bound candidates fresh).commands v
      ((nativeSampler counts zeroReg one bound candidates fresh).result i)=
        ![sampleState accepted 0,sampleState accepted 1,
          (SecurityProgram.selectCount (fun j ↦ v (counts j)) (accepted.getD 0)).val] i := by
  let a := rejectionLoop zeroReg one bound candidates (fun _ ↦ zeroReg) fresh
  let w := evaluate a.commands v
  have ha := rejectionLoop_spec zeroReg one bound candidates (fun _ ↦ zeroReg) fresh Q none v
    hz ho hq hx (fun _ ↦ hz) hzero hone hbound
    (fun i ↦ by fin_cases i <;> simpa [sampleState] using hzero)
  have hal : a.commands.length=5*candidates.length := ha.1
  have har : ∀ i,a.result i<a.next := ha.2.1
  have hn : fresh≤a.next := safe_next_le _ (rejectionLoop_safe _ _ _ _ _) fresh
  have hpres : ∀ r,r<fresh → w r=v r := fun r hr ↦
    safe_preserves _ (rejectionLoop_safe _ _ _ _ _) fresh v r hr
  let b := nativeSelection counts zeroReg one (a.result 1) a.next
  have hb := nativeSelection_spec counts zeroReg one (a.result 1) a.next w
    (fun i ↦ (hc i).trans_le hn) (hz.trans_le hn) (ho.trans_le hn) (har 1)
    ((hpres _ hz).trans hzero) ((hpres _ ho).trans hone)
  have hbl : b.commands.length=4*m+1 := hb.1
  have hbr : b.result<b.next := hb.2.1
  have hbn : a.next≤b.next := safe_next_le _ (nativeSelection_safe _ _ _ _) a.next
  have hkeep : ∀ i,evaluate b.commands w (a.result i)=
      sampleState ((candidates.map v).foldl (remember Q) none) i := by
    intro i
    rw [safe_preserves _ (nativeSelection_safe _ _ _ _) a.next w _ (har i)]
    exact ha.2.2 i
  have hcount : (fun j ↦ w (counts j))=(fun j ↦ v (counts j)) := by
    funext j
    exact hpres _ (hc j)
  have hsample : w (a.result 1)=((candidates.map v).foldl (remember Q) none).getD 0 :=
    ha.2.2 1
  have hact : evaluate b.commands w b.result=
      (SecurityProgram.selectCount (fun j ↦ v (counts j))
        (((candidates.map v).foldl (remember Q) none).getD 0)).val := by
    have h := hb.2.2
    rw [hcount,hsample] at h
    exact h
  change (a.commands++(b.commands++[])).length=_ ∧ _ ∧ _
  refine ⟨?_,?_,?_⟩
  · rw [List.length_append,List.length_append,List.length_nil,hal,hbl]
    omega
  · intro i
    fin_cases i
    · change a.result 0<b.next
      exact (har 0).trans_le hbn
    · change a.result 1<b.next
      exact (har 1).trans_le hbn
    · change b.result<b.next
      exact hbr
  · dsimp only
    intro i
    change evaluate (a.commands++(b.commands++[])) v
      ((![a.result 0,a.result 1,b.result] : Fin 3 → ℕ) i)=_
    rw [evaluate_append,evaluate_append]
    fin_cases i
    · exact hkeep 0
    · exact hkeep 1
    · exact hact

end MindFormal.A695LogicPaper.IntegerProgram
