import MindFormal.Tools.A695LogicPaper.IntegerCommands

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.A695LogicPaper.IntegerProgram
open BooleanArithmetic

structure Placement (b : ℕ) where
  fresh : ℕ
  words : Words b

structure Compiled (b : ℕ) where
  code : List Instruction
  placement : Placement b

/-- Every command allocates its actual arithmetic gates. Assignment updates
only the variable's address map, keeping all previously computed registers. -/
def compile (b zeroReg one : ℕ) : List Command → Placement b → Compiled b
  | [],p => ⟨[],p⟩
  | c::cs,p =>
    let first := emit b p.fresh zeroReg one p.words c.operation
    let next := Placement.mk (p.fresh+first.code.length)
      (Function.update p.words c.destination first.word)
    let rest := compile b zeroReg one cs next
    ⟨first.code++rest.code,rest.placement⟩

theorem compile_cost (b zeroReg one : ℕ) (cs : List Command) (p : Placement b) :
    (compile b zeroReg one cs p).code.length≤cs.length*(100*(b+1)^2) := by
  induction cs generalizing p with
  | nil => simp [compile]
  | cons c cs ih =>
    have hr := ih ⟨p.fresh+(emit b p.fresh zeroReg one p.words c.operation).code.length,
      Function.update p.words c.destination (emit b p.fresh zeroReg one p.words c.operation).word⟩
    have hh := emit_count b p.fresh zeroReg one p.words c.operation
    simp only [compile,List.length_append,List.length_cons]
    nlinarith

theorem compile_fresh (b zeroReg one : ℕ) (cs : List Command) (p : Placement b) :
    (compile b zeroReg one cs p).placement.fresh=
      p.fresh+(compile b zeroReg one cs p).code.length := by
  induction cs generalizing p with
  | nil => simp [compile]
  | cons c cs ih =>
    dsimp only [compile]
    rw [ih,List.length_append]
    dsimp only
    omega

theorem compile_destinations (b zeroReg one : ℕ) (cs : List Command) (p : Placement b) :
    ∀ g∈(compile b zeroReg one cs p).code,p.fresh≤g.2.2 := by
  induction cs generalizing p with
  | nil => simp [compile]
  | cons c cs ih =>
    intro g hg
    rcases List.mem_append.mp hg with hf | hr
    · exact emit_destinations b p.fresh zeroReg one p.words c.operation g hf
    · have hh := ih ⟨p.fresh+(emit b p.fresh zeroReg one p.words c.operation).code.length,
        Function.update p.words c.destination (emit b p.fresh zeroReg one p.words c.operation).word⟩
        g hr
      dsimp only at hh
      omega

theorem compile_preserves (b zeroReg one : ℕ) (cs : List Command) (p : Placement b)
    (mem : Memory) (i : ℕ) (hi : i<p.fresh) :
    run (compile b zeroReg one cs p).code mem i=mem i :=
  run_preserves _ _ _ (fun g hg ↦ by
    have hh := compile_destinations b zeroReg one cs p g hg
    omega)

theorem compile_bound (b zeroReg one : ℕ) (cs : List Command) (p : Placement b)
    (hw : ∀ r i,p.words r i<p.fresh) (hz : zeroReg<p.fresh) (ho : one<p.fresh) :
    ∀ r i,(compile b zeroReg one cs p).placement.words r i<
      (compile b zeroReg one cs p).placement.fresh := by
  induction cs generalizing p with
  | nil => exact hw
  | cons c cs ih =>
    let first := emit b p.fresh zeroReg one p.words c.operation
    let next := Placement.mk (p.fresh+first.code.length)
      (Function.update p.words c.destination first.word)
    have hn : ∀ r i,next.words r i<next.fresh := by
      intro r i
      by_cases hr : r=c.destination
      · subst r
        simpa only [next,Function.update_self] using
          emit_bound b p.fresh zeroReg one p.words c.operation hz ho i
      · simpa only [next,Function.update_of_ne hr] using
          (hw r i).trans_le (Nat.le_add_right p.fresh first.code.length)
    exact ih next hn (hz.trans_le (by dsimp [next]; omega))
      (ho.trans_le (by dsimp [next]; omega))

/-- The complete unpruned arithmetic list is executed by the represented
NOR gates. Fits is only the printed width requirement for all intermediates;
no optimizer, sampled integer or successful output is supplied. -/
theorem compile_correct (b zeroReg one : ℕ) (cs : List Command) (p : Placement b)
    (hw : ∀ r i,p.words r i<p.fresh) (hz : zeroReg<p.fresh) (ho : one<p.fresh)
    (mem : Memory) (hzero : mem zeroReg=false) (hone : mem one=true)
    (hfit : Fits b cs (readWords b p.words mem)) :
    readWords b (compile b zeroReg one cs p).placement.words
      (run (compile b zeroReg one cs p).code mem)=
        evaluate cs (readWords b p.words mem) := by
  induction cs generalizing p mem with
  | nil => rfl
  | cons c cs ih =>
    let first := emit b p.fresh zeroReg one p.words c.operation
    let mid := run first.code mem
    let next := Placement.mk (p.fresh+first.code.length)
      (Function.update p.words c.destination first.word)
    have hn : ∀ r i,next.words r i<next.fresh := by
      intro r i
      by_cases hr : r=c.destination
      · subst r
        simpa only [next,Function.update_self] using
          emit_bound b p.fresh zeroReg one p.words c.operation hz ho i
      · simpa only [next,Function.update_of_ne hr] using
          (hw r i).trans_le (Nat.le_add_right p.fresh first.code.length)
    have hm : readWords b next.words mid=c.eval (readWords b p.words mem) := by
      funext r
      by_cases hr : r=c.destination
      · subst r
        simp only [readWords,next,Function.update_self,Command.eval]
        exact emit_correct b p.fresh zeroReg one p.words c.operation hw hz ho mem
          hzero hone hfit.1
      · simp only [readWords,next,Function.update_of_ne hr,Command.eval]
        congr 1
        funext i
        exact emit_preserves b p.fresh zeroReg one p.words c.operation mem _ (hw r i)
    have hzmid : mid zeroReg=false :=
      (emit_preserves b p.fresh zeroReg one p.words c.operation mem zeroReg hz).trans hzero
    have homid : mid one=true :=
      (emit_preserves b p.fresh zeroReg one p.words c.operation mem one ho).trans hone
    have hr := ih next hn (hz.trans_le (by dsimp [next]; omega))
      (ho.trans_le (by dsimp [next]; omega)) mid hzmid homid (hm.symm ▸ hfit.2)
    dsimp only [compile]
    rw [run_append]
    change readWords b (compile b zeroReg one cs next).placement.words
      (run (compile b zeroReg one cs next).code mid)=evaluate cs (c.eval (readWords b p.words mem))
    rw [hr,hm]

theorem evaluate_append (xs ys : List Command) (v : Values) :
    evaluate (xs++ys) v=evaluate ys (evaluate xs v) := by
  induction xs generalizing v with
  | nil => rfl
  | cons c cs ih => exact ih _

end MindFormal.A695LogicPaper.IntegerProgram
