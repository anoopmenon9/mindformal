import MindFormal.Tools.A695LogicPaper.NativeCompletion
import MindFormal.Tools.A695LogicPaper.MarkerBound
import MindFormal.Tools.A695LogicPaper.ExecutionBridge

set_option linter.style.header false
set_option linter.style.whitespace false
set_option maxRecDepth 4000
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695LogicPaper.GenericPaper
open A595Paper BooleanArithmetic RandomInput
namespace Program
variable (P : Program)

def commandCap (draws : ℕ) : ℕ :=
  600*(P.code.length+draws+2)*(P.description.span+1)^3+2

theorem input_cost_cap (memory marked : ℕ → Bool) :
    scanCost (P.description.inputCells memory marked) 3 (P.description.begin-3)+
      5*(P.description.begin-4)+15≤11*P.description.span+15 := by
  have hb : P.description.begin≤P.description.span := by
    dsimp only [Description.span,Description.finish]
    omega
  have ha : ∀ a L c : ℕ,a≤L → c≤6*(a-3) → c+5*(a-4)+15≤11*L+15 := by
    intro a L c h h'
    omega
  exact ha _ _ _ hb (scanCost_bounds _ _ _).2

theorem complete_random_cap (u : ℕ → Bool) (memory marked : ℕ → Bool)
    (hzero : marked 0=false) (hcode : 0<P.code.length) (draws : ℕ) :
    let D := P.description
    let filled := D.scannedMemory u 0 memory marked
    ∃ n bit,n+1≤P.commandCap draws ∧
      run P.code filled (P.address (P.code.length-1) 2)=bit ∧
      execute u 0 n (P.initialRandomTape memory marked)=
        P.completedTape (run P.code filled) bit ∧
      drawVisits u 0 n (P.initialRandomTape memory marked)=
        markerCount (D.inputCells memory marked) 3 (D.begin-3) := by
  obtain ⟨n,bit,hn,hbit,he,hcount⟩ := P.complete_random u 0 memory marked hzero hcode
  have hc := P.input_cost_cap memory marked
  have arithmetic : ∀ G K L n pre : ℕ,0<G → pre≤11*L+15 →
      n≤pre+594*(G+2)*(L+1)^3+1 →
        n+1≤600*(G+K+2)*(L+1)^3+2 := by
    intro G K L n pre hG hp hn
    have hpow : L+1≤(L+1)^3 := le_self_pow₀ (by omega) (by decide)
    have hroom : 11*L+15≤6*(G+2)*(L+1)^3 := calc
      _ ≤18*(L+1) := by omega
      _ ≤18*(L+1)^3 := Nat.mul_le_mul_left 18 hpow
      _ ≤_ := Nat.mul_le_mul_right _ (by omega)
    have hpre := hp.trans hroom
    calc
      n+1 ≤ pre+594*(G+2)*(L+1)^3+2 := by omega
      _ ≤ 6*(G+2)*(L+1)^3+594*(G+2)*(L+1)^3+2 := by omega
      _ = 600*(G+2)*(L+1)^3+2 := by ring
      _ ≤ _ := Nat.add_le_add_right (Nat.mul_le_mul_right _
        (Nat.mul_le_mul_left 600 (by omega : G+2≤G+K+2))) 2
  exact ⟨n,bit,arithmetic _ _ _ _ _ hcode hc hn,hbit,he,hcount⟩

/-- Every bit stream reaches a fixed declared deadline. Padding after the
actual halt is charged, leaves the whole result bank intact, and adds no
Draws. Thus the primitive caps are independent of sampled values. -/
theorem complete_random_fixed (u : ℕ → Bool) (memory marked : ℕ → Bool)
    (hzero : marked 0=false) (hcode : 0<P.code.length) (draws : ℕ) :
    let filled := P.description.scannedMemory u 0 memory marked
    ∃ bit,run P.code filled (P.address (P.code.length-1) 2)=bit ∧
      execute u 0 (P.commandCap draws-1) (P.initialRandomTape memory marked)=
        P.completedTape (run P.code filled) bit ∧
      drawVisits u 0 (P.commandCap draws-1) (P.initialRandomTape memory marked)=
        markerCount (P.description.inputCells memory marked) 3 (P.description.begin-3) := by
  obtain ⟨n,bit,hn,hbit,he,hc⟩ := P.complete_random_cap u memory marked hzero hcode draws
  have hsum : n+(P.commandCap draws-1-n)=P.commandCap draws-1 := by omega
  let filled := P.description.scannedMemory u 0 memory marked
  let final := (norConfig (reportData (P.description.data (some ∘ run P.code filled)) bit)
    none none none 1 .halt).mapControl State.compute
  have hd := done_padding u n (P.commandCap draws-1-n) final
  refine ⟨bit,hbit,?_,?_⟩
  · rw [← hsum,RandomInput.execute_append,he]
    change execute u (0+n) (P.commandCap draws-1-n) (doneTape final)=doneTape final
    simpa only [Nat.zero_add] using hd.1
  · rw [← hsum,drawVisits_append,he,hc]
    change markerCount (P.description.inputCells memory marked) 3
      (P.description.begin-3)+drawVisits u (0+n) (P.commandCap draws-1-n)
        (doneTape final)=markerCount (P.description.inputCells memory marked) 3
          (P.description.begin-3)
    rw [Nat.zero_add,hd.2,Nat.add_zero]

theorem private_draw_cap (u : ℕ → Bool) (memory marked : ℕ → Bool) (K : ℕ)
    (hzero : marked 0=false) (hcode : 0<P.code.length)
    (hsupport : ∀ r,marked r=true → r≤K) :
    let s := P.initialRandomTape memory marked
    ((Finset.range (P.commandCap K-1)).filter (fun k ↦
      (PrivatePaper.idealTape s drawView bitGlyph (.write 1 (s.view 1)) table u k).view=
        drawView)).card≤K := by
  dsimp only
  rw [ideal_draw_count]
  obtain ⟨_,_,_,hc⟩ := P.complete_random_fixed u memory marked hzero hcode K
  rw [hc]
  exact P.description.input_marker_bound memory marked K hzero hsupport

end Program
end MindFormal.A695LogicPaper.GenericPaper
