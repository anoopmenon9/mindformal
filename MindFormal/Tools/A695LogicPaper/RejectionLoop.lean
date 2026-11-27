import MindFormal.Tools.A695LogicPaper.RejectionState
import MindFormal.Tools.A695LogicPaper.ColumnMinimum

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.A695LogicPaper.IntegerProgram

def rejectionLoop (zeroReg one bound : ℕ) :
    List ℕ → (Fin 2 → ℕ) → Builder (Fin 2 → ℕ)
  | [],state => ret state
  | candidate::cs,state =>
    bind (rejectionAttempt zeroReg one bound candidate (state 0) (state 1))
      (fun next ↦ rejectionLoop zeroReg one bound cs next)

theorem rejectionLoop_safe (zeroReg one bound : ℕ) (cs : List ℕ) (state : Fin 2 → ℕ) :
    Safe (rejectionLoop zeroReg one bound cs state) := by
  induction cs generalizing state with
  | nil => exact safe_ret _
  | cons c cs ih =>
    exact safe_bind _ _ (rejectionAttempt_safe _ _ _ _ _ _) (fun _ ↦ ih _)

/-- Every candidate is compared, including all candidates after first acceptance.
The two final registers give the actual found flag and first accepted value. -/
theorem rejectionLoop_spec (zeroReg one bound : ℕ) (cs : List ℕ) (state : Fin 2 → ℕ)
    (fresh Q : ℕ) (old : Option ℕ) (v : Values)
    (hz : zeroReg<fresh) (ho : one<fresh) (hq : bound<fresh)
    (hc : ∀ c∈cs,c<fresh) (hs : ∀ i,state i<fresh)
    (hzero : v zeroReg=0) (hone : v one=1) (hbound : v bound+1=Q)
    (hstate : ∀ i,v (state i)=sampleState old i) :
    (rejectionLoop zeroReg one bound cs state fresh).commands.length=5*cs.length ∧
    (∀ i,(rejectionLoop zeroReg one bound cs state fresh).result i<
      (rejectionLoop zeroReg one bound cs state fresh).next) ∧
    ∀ i,evaluate (rejectionLoop zeroReg one bound cs state fresh).commands v
      ((rejectionLoop zeroReg one bound cs state fresh).result i)=
        sampleState ((cs.map v).foldl (remember Q) old) i := by
  induction cs generalizing state fresh old v with
  | nil => simp [rejectionLoop,ret,evaluate,hs,hstate]
  | cons c cs ih =>
    let a := rejectionAttempt zeroReg one bound c (state 0) (state 1) fresh
    let w := evaluate a.commands v
    have ha := rejectionAttempt_spec zeroReg one bound c (state 0) (state 1) fresh v
      hz ho (hc c (by simp)) (hs 0) (hs 1) hzero hone
    have he := rejectionAttempt_state zeroReg one bound c (state 0) (state 1) fresh Q old v
      hz ho (hc c (by simp)) (hs 0) (hs 1) hzero hone hbound (hstate 0) (hstate 1)
    have hn := safe_next_le _ (rejectionAttempt_safe zeroReg one bound c (state 0) (state 1))
      fresh
    have hpres : ∀ r,r<fresh → w r=v r := fun r hr ↦
      safe_preserves _ (rejectionAttempt_safe _ _ _ _ _ _) fresh v r hr
    have hr := ih a.result a.next (remember Q old (v c)) w (hz.trans_le hn)
      (ho.trans_le hn) (hq.trans_le hn) (fun r h ↦ (hc r (by simp [h])).trans_le hn)
      ha.2.1 ((hpres zeroReg hz).trans hzero) ((hpres one ho).trans hone)
      (by rw [hpres bound hq]; exact hbound) he
    change (a.commands++(rejectionLoop zeroReg one bound cs a.result a.next).commands).length=_
      ∧ _ ∧ _
    refine ⟨?_,hr.2.1,?_⟩
    · have hl : a.commands.length=5 := ha.1
      simp only [List.length_append,List.length_cons,hl,hr.1,Nat.mul_add,Nat.mul_one]
      omega
    · intro i
      change evaluate (a.commands++(rejectionLoop zeroReg one bound cs a.result a.next).commands)
        v ((rejectionLoop zeroReg one bound cs a.result a.next).result i)=_
      rw [evaluate_append]
      change evaluate (rejectionLoop zeroReg one bound cs a.result a.next).commands w
        ((rejectionLoop zeroReg one bound cs a.result a.next).result i)=_
      rw [hr.2.2 i]
      have hm : cs.map w=cs.map v := by
        apply List.map_congr_left
        intro r h
        exact hpres r (hc r (by simp [h]))
      rw [hm]
      rfl

end MindFormal.A695LogicPaper.IntegerProgram
