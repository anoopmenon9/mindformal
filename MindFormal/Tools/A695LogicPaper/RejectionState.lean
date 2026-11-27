import MindFormal.Tools.A695LogicPaper.RejectionLatch
import MindFormal.Tools.A695LogicPaper.SecurityRejection

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.A695LogicPaper.IntegerProgram

def remember (Q : ℕ) (old : Option ℕ) (candidate : ℕ) : Option ℕ :=
  match old with
  | some x => some x
  | none => if candidate<Q then some candidate else none

def sampleState (old : Option ℕ) : Fin 2 → ℕ :=
  ![(if old.isSome then 1 else 0),old.getD 0]

theorem remember_some (Q : ℕ) (xs : List ℕ) (x : ℕ) :
    xs.foldl (remember Q) (some x)=some x := by
  induction xs with
  | nil => rfl
  | cons a xs ih => exact ih

theorem remember_firstAccepted {D r : ℕ} (Q : ℕ) (w : Fin r → Fin D) :
    ((List.ofFn w).map Fin.val).foldl (remember Q) none=SecurityProgram.firstAccepted Q w := by
  induction r with
  | zero => simp [SecurityProgram.firstAccepted]
  | succ r ih =>
    rw [List.ofFn_succ,List.map_cons,List.foldl_cons]
    by_cases h : (w 0).val<Q
    · simp only [remember,h,ite_true,remember_some,SecurityProgram.firstAccepted]
    · simp only [remember,h,ite_false,SecurityProgram.firstAccepted]
      exact ih _

/-- The found flag and retained value encode first acceptance. The whole
five-operation latch, including its rejected branch, is evaluated. -/
theorem rejectionAttempt_state (zeroReg one bound candidate found saved fresh Q : ℕ)
    (old : Option ℕ) (v : Values) (hz : zeroReg<fresh) (ho : one<fresh)
    (hc : candidate<fresh) (hf : found<fresh) (hs : saved<fresh)
    (hzero : v zeroReg=0) (hone : v one=1) (hbound : v bound+1=Q)
    (hfound : v found=sampleState old 0) (hsaved : v saved=sampleState old 1) :
    ∀ i,evaluate (rejectionAttempt zeroReg one bound candidate found saved fresh).commands v
      ((rejectionAttempt zeroReg one bound candidate found saved fresh).result i)=
        sampleState (remember Q old (v candidate)) i := by
  have ha := rejectionAttempt_spec zeroReg one bound candidate found saved fresh v
    hz ho hc hf hs hzero hone
  have he : v candidate≤v bound ↔ v candidate<Q := by omega
  intro i
  fin_cases i
  · change evaluate (rejectionAttempt zeroReg one bound candidate found saved fresh).commands v
      ((rejectionAttempt zeroReg one bound candidate found saved fresh).result 0)=
        sampleState (remember Q old (v candidate)) 0
    rw [ha.2.2.1]
    simp only [he,hfound]
    cases old with
    | none => by_cases h : v candidate<Q <;> simp [sampleState,remember,h]
    | some x => simp [sampleState,remember]
  · change evaluate (rejectionAttempt zeroReg one bound candidate found saved fresh).commands v
      ((rejectionAttempt zeroReg one bound candidate found saved fresh).result 1)=
        sampleState (remember Q old (v candidate)) 1
    rw [ha.2.2.2]
    simp only [he,hfound,hsaved]
    cases old with
    | none => by_cases h : v candidate<Q <;> simp [sampleState,remember,h]
    | some x => simp [sampleState,remember]

end MindFormal.A695LogicPaper.IntegerProgram
