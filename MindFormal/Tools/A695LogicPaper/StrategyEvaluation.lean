import MindFormal.Tools.A695LogicPaper.StrategyInput

set_option linter.style.header false
set_option linter.style.whitespace false
set_option maxRecDepth 4000
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695LogicPaper.IntegerProgram.StrategyInput
noncomputable section

def inputValues {m n : ℕ} (table : Fin (m+1) → Fin (n+1) → ℚ)
    (Q digits attempts : ℕ) (bits : Fin (attempts*digits) → Bool) : Values :=
  InputBank.values (width table Q digits attempts) digits attempts (countRegs m n attempts)
    (value table Q attempts) bits

theorem static_input {m n : ℕ} (table : Fin (m+1) → Fin (n+1) → ℚ)
    (Q digits attempts : ℕ) (bits : Fin (attempts*digits) → Bool) (r : ℕ)
    (hr : attempts≤r) (hv : r<countRegs m n attempts) :
    inputValues table Q digits attempts bits r=value table Q attempts r :=
  InputBank.values_static _ _ _ _ _ _ r hr hv (static_fits table Q digits attempts r hv)

theorem sampled_list {m n : ℕ} (table : Fin (m+1) → Fin (n+1) → ℚ)
    (Q digits attempts : ℕ) (bits : Fin (attempts*digits) → Bool) :
    (candidates attempts).map (inputValues table Q digits attempts bits)=
      (List.ofFn (SecurityProgram.blocksEquiv digits attempts bits)).map Fin.val := by
  simp only [candidates,List.map_ofFn]
  congr 1
  funext i
  exact InputBank.values_candidate _ _ _ _ _ _ i

/-- The entire integer program evaluates its own full grid search and
its own bit words. Its only numerical inputs are the table and constants. -/
theorem assembly_spec {m n : ℕ} (table : Fin (m+1) → Fin (n+1) → ℚ)
    (Q digits attempts : ℕ) (hQ : 0<Q) (bits : Fin (attempts*digits) → Bool) :
    (assembly m n Q attempts).commands.length=
      Q+(2*(m+1)+n*(2*(m+1)+2))+
        (Q+1)^(m+1)*(n*(2*(m+1)+2)+5*(m+1)+7)+5*attempts+4*m+1 ∧
    (∀ i,(assembly m n Q attempts).result i<(assembly m n Q attempts).next) ∧
    let accepted := SecurityProgram.firstAccepted Q
      (SecurityProgram.blocksEquiv digits attempts bits)
    ∀ i,evaluate (assembly m n Q attempts).commands
      (inputValues table Q digits attempts bits) ((assembly m n Q attempts).result i)=
        ![sampleState accepted 0,sampleState accepted 1,
          (SecurityProgram.selectCount (SecurityProgram.optimize table Q)
            (accepted.getD 0)).val] i := by
  let v := inputValues table Q digits attempts bits
  have hc := count_positive m n attempts
  have hz : attempts<countRegs m n attempts := by omega
  have ho : attempts+1<countRegs m n attempts := by omega
  have hx : ∀ r∈candidates attempts,r<countRegs m n attempts := by
    intro r hr
    obtain ⟨i,hi⟩ := List.mem_ofFn.mp hr
    have hh := i.isLt
    omega
  have hzero : v attempts=0 :=
    (static_input table Q digits attempts bits attempts le_rfl hz).trans
      (value_zero table Q attempts)
  have hone : v (attempts+1)=1 :=
    (static_input table Q digits attempts bits _ (by omega) ho).trans
      (value_one table Q attempts)
  have hbound : v (attempts+2)+1=Q := by
    dsimp only [v]
    rw [static_input table Q digits attempts bits _ (by omega) hc,value_bound]
    omega
  have hp : ∀ i j,v (pay m n attempts i j)=SecurityProgram.encodedTable table i j := by
    intro i j
    dsimp only [v]
    rw [static_input table Q digits attempts bits _
      (by have h := (pay_bounds m n attempts i j).1; omega)
      (pay_bounds m n attempts i j).2,value_pay]
  have hs := nativeStrategy_spec Q (pay m n attempts) table attempts (attempts+1)
    (attempts+2) (candidates attempts) (countRegs m n attempts) v
    (fun i j ↦ (pay_bounds m n attempts i j).2) hz ho hc hx hzero hone hbound hp
  have he : ((candidates attempts).map v).foldl (remember Q) none=
      SecurityProgram.firstAccepted Q (SecurityProgram.blocksEquiv digits attempts bits) := by
    rw [sampled_list]
    exact remember_firstAccepted Q _
  refine ⟨?_,hs.2.1,?_⟩
  · simpa only [assembly,candidates,List.length_ofFn] using hs.1
  · dsimp only
    intro i
    simpa only [he,assembly,v] using hs.2.2 i

end
end MindFormal.A695LogicPaper.IntegerProgram.StrategyInput
