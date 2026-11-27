import MindFormal.Tools.A695LogicPaper.Assembly

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.A695LogicPaper.IntegerProgram

/-- Both acceptance and found/not-found tests are performed on paper.
A later accepted word cannot overwrite the first accepted word. -/
def rejectionAttempt (zeroReg one bound candidate found saved : ℕ) : Builder (Fin 2 → ℕ) :=
  bind (put (.ge bound candidate)) (fun accept ↦
    bind (put (.ge zeroReg found)) (fun vacant ↦
      bind (put (.mul accept vacant)) (fun choose ↦
        bind (put (.select choose saved candidate)) (fun value ↦
          bind (put (.select accept found one)) (fun flag ↦ ret ![flag,value])))))

theorem rejectionAttempt_safe (zeroReg one bound candidate found saved : ℕ) :
    Safe (rejectionAttempt zeroReg one bound candidate found saved) :=
  safe_bind _ _ (safe_put _) (fun _ ↦ safe_bind _ _ (safe_put _) (fun _ ↦
    safe_bind _ _ (safe_put _) (fun _ ↦ safe_bind _ _ (safe_put _) (fun _ ↦
      safe_bind _ _ (safe_put _) (fun _ ↦ safe_ret _)))))

theorem rejectionAttempt_spec (zeroReg one bound candidate found saved fresh : ℕ)
    (v : Values) (hz : zeroReg<fresh) (ho : one<fresh)
    (hc : candidate<fresh) (hf : found<fresh) (hs : saved<fresh)
    (hzero : v zeroReg=0) (hone : v one=1) :
    (rejectionAttempt zeroReg one bound candidate found saved fresh).commands.length=5 ∧
      (∀ i,(rejectionAttempt zeroReg one bound candidate found saved fresh).result i<
        (rejectionAttempt zeroReg one bound candidate found saved fresh).next) ∧
      evaluate (rejectionAttempt zeroReg one bound candidate found saved fresh).commands v
        ((rejectionAttempt zeroReg one bound candidate found saved fresh).result 0)=
          (if v candidate≤v bound then 1 else v found) ∧
      evaluate (rejectionAttempt zeroReg one bound candidate found saved fresh).commands v
        ((rejectionAttempt zeroReg one bound candidate found saved fresh).result 1)=
          (if v found=0 ∧ v candidate≤v bound then v candidate else v saved) := by
  dsimp [rejectionAttempt,bind,put,ret]
  refine ⟨rfl,?_,?_,?_⟩
  · intro i
    fin_cases i <;> simp
  all_goals
    by_cases ha : v candidate≤v bound <;> by_cases he : v found=0
    all_goals
      simp (disch := omega) [evaluate,Command.eval,Operation.eval,Function.update_of_ne,
        Function.update_self,hzero,hone,ha,he,show v found≤0 ↔ v found=0 by omega]

end MindFormal.A695LogicPaper.IntegerProgram
