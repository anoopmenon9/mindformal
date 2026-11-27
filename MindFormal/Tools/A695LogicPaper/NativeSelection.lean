import MindFormal.Tools.A695LogicPaper.CumulativeSelection
import MindFormal.Tools.A695LogicPaper.Counters

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.A695LogicPaper.IntegerProgram

def nativeSelection {m : ℕ} (counts : Fin (m+1) → ℕ) (zeroReg one sample : ℕ) : Builder ℕ :=
  bind (chain m one zeroReg) (fun labels ↦
    bind (put (.add sample one)) (fun threshold ↦ cumulative counts labels zeroReg threshold))

theorem nativeSelection_safe {m : ℕ} (counts : Fin (m+1) → ℕ) (zeroReg one sample : ℕ) :
    Safe (nativeSelection counts zeroReg one sample) :=
  safe_bind _ _ (chain_safe _ _ _)
    (fun _ ↦ safe_bind _ _ (safe_put _) (fun _ ↦ cumulative_safe _ _ _ _))

/-- Row labels are themselves computed by the addition chain. The final
selected action is written into the result register of the complete program. -/
theorem nativeSelection_spec {m : ℕ} (counts : Fin (m+1) → ℕ)
    (zeroReg one sample fresh : ℕ) (v : Values) (hc : ∀ i,counts i<fresh)
    (hz : zeroReg<fresh) (ho : one<fresh) (hs : sample<fresh)
    (hzero : v zeroReg=0) (hone : v one=1) :
    (nativeSelection counts zeroReg one sample fresh).commands.length=4*m+1 ∧
    (nativeSelection counts zeroReg one sample fresh).result<
      (nativeSelection counts zeroReg one sample fresh).next ∧
    evaluate (nativeSelection counts zeroReg one sample fresh).commands v
      (nativeSelection counts zeroReg one sample fresh).result=
        (SecurityProgram.selectCount (fun i ↦ v (counts i)) (v sample)).val := by
  let a := chain m one zeroReg fresh
  let w := evaluate a.commands v
  have ha := chain_spec m one zeroReg fresh ho hz v hone
  have hal : a.commands.length=m := ha.1
  have har : ∀ i,a.result i<a.next := ha.2.1
  have hn : a.next=fresh+m := by rw [(chain_safe m one zeroReg fresh).1,ha.1]
  have hpres : ∀ r,r<fresh → w r=v r := fun r hr ↦
    safe_preserves _ (chain_safe _ _ _) fresh v r hr
  let u := evaluate (put (.add sample one) a.next).commands w
  have hup : ∀ r,r<a.next → u r=w r := fun r hr ↦
    safe_preserves _ (safe_put _) a.next w r hr
  have hthreshold : u a.next=v sample+1 := by
    change evaluate (put (.add sample one) a.next).commands w
      (put (.add sample one) a.next).result=_
    rw [put_value]
    change w sample+w one=_
    rw [hpres sample hs,hpres one ho,hone]
  have huc : ∀ i,u (counts i)=v (counts i) := fun i ↦
    (hup _ ((hc i).trans_le (by omega))).trans (hpres _ (hc i))
  have hul : ∀ i,u (a.result i)=i.val := fun i ↦ by
    rw [hup _ (ha.2.1 i)]
    have h := ha.2.2 i
    simpa only [hzero,Nat.zero_add] using h
  have huz : u zeroReg=0 :=
    ((hup _ (by omega)).trans (hpres _ hz)).trans hzero
  have hb := cumulative_spec counts a.result zeroReg a.next (a.next+1) u
    (fun i ↦ by have h:=hc i; omega) (fun i ↦ (har i).trans_le (Nat.le_succ _))
    (by omega) (by omega)
  change (a.commands++((put (.add sample one) a.next).commands++_)).length=_ ∧ _ ∧ _
  refine ⟨?_,hb.2.1,?_⟩
  · rw [List.length_append,List.length_append]
    change a.commands.length+(1+
      (cumulative counts a.result zeroReg a.next (a.next+1)).commands.length)=4*m+1
    rw [hal,hb.1]
    omega
  · change evaluate (a.commands++((put (.add sample one) a.next).commands++_)) v
      (cumulative counts a.result zeroReg a.next (a.next+1)).result=_
    rw [evaluate_append,evaluate_append]
    change evaluate (cumulative counts a.result zeroReg a.next (a.next+1)).commands u
      (cumulative counts a.result zeroReg a.next (a.next+1)).result=_
    rw [hb.2.2]
    simp only [huc,hul,huz,hthreshold]
    simpa only [Nat.zero_add] using
      cumulativeChoice_select (fun i ↦ v (counts i)) (fun i ↦ i.val) 0 (v sample)

end MindFormal.A695LogicPaper.IntegerProgram
