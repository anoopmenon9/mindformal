import MindFormal.Tools.A695LogicPaper.DiagnosticScan

set_option linter.style.header false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695LogicPaper.GenericPaper
open A595Paper BooleanArithmetic RandomInput
namespace Program
variable (P : Program)

/-- The native diagnostic write leaves the same tape in place. Its
subsequent arithmetic, scans and completion execute without a reset. -/
theorem complete_diagnostic (u : ℕ → Bool) (offset : ℕ) (memory : Memory)
    (r : ℕ) (hr : r<P.registers) (hcode : 0<P.code.length) :
    ∃ bit,execute u offset (P.commandCap 0-1) (P.description.diagnosticTape memory r)=
      P.completedTape (run P.code memory) bit := by
  let D := P.description
  let f := D.inputCells memory (fun _ ↦ false)
  let filled := memory
  let t := scanCost f (D.slot r) (D.begin-D.slot r).toNat+5*(D.begin-4)+15
  have hi := D.execute_diagnostic_input u offset memory r hr hcode
  change execute u offset t (scanConfig f (D.slot r)).pack=
    (config (fun z ↦ {atom:=D.data (some ∘ memory) z})
      3 (.compute .findInstruction)).pack at hi
  obtain ⟨n,bit,hn,hbit,hrun⟩ := P.complete filled hcode
  obtain ⟨j,_,hj,hjr⟩ := compile_compute hrun
  let final := norConfig (reportData (D.data (some ∘ run P.code filled)) bit)
    none none none 1 .halt
  have hhalt : norTable final.control (final.tape.cells final.tape.head)=none := rfl
  have hlast := hjr.append (compile_compute_halt final hhalt)
  have hstart : (Configuration.mapControl State.compute
      (norConfig (D.data (some ∘ filled)) none none none 3 .findInstruction)).pack=
        (config (fun z ↦ {atom := D.data (some ∘ filled) z})
          3 (.compute .findInstruction)).pack := by
    have he : paperCells (D.data (some ∘ filled)) none none none=
        (fun z ↦ ({atom := D.data (some ∘ filled) z} : Cell)) := by
      funext z
      simp only [paperCells,markedAt,reduceCtorEq,decide_false]
    change (Configuration.mk (Tape.mk (paperCells (D.data (some ∘ filled))
      none none none) 3) (State.compute .findInstruction)).pack=_
    rw [he]
    rfl
  have hex : execute u offset (t+(j+1)) (D.diagnosticTape memory r)=
      P.completedTape (run P.code filled) bit := by
    rw [RandomInput.execute_append]
    change execute u (offset+t) (j+1) (execute u offset t
      (scanConfig f (D.slot r)).pack)=_
    rw [hi]
    rw [← hstart]
    exact execute_ordinary u (offset+t) hlast
  have hspan : D.begin ≤ D.span := by
    dsimp only [Description.span,Description.finish]
    omega
  have hz:=D.slot_bounds r hr
  have hc:=(scanCost_bounds f (D.slot r) (D.begin-D.slot r).toNat).2
  have hpre : t ≤ 11*D.span+15 := by dsimp only [t];omega
  have hpow : D.span+1 ≤ (D.span+1)^3:=le_self_pow₀ (by omega) (by decide)
  have hroom : 11*D.span+15 ≤ 6*(P.code.length+2)*(D.span+1)^3 := calc
    _ ≤ 18*(D.span+1) := by omega
    _ ≤ 18*(D.span+1)^3 := Nat.mul_le_mul_left 18 hpow
    _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
  have hjbound : j ≤ 594*(P.code.length+2)*(D.span+1)^3 := by nlinarith
  have hcount : t+(j+1) ≤ 600*(P.code.length+2)*(D.span+1)^3+1 := calc
    _ ≤ 6*(P.code.length+2)*(D.span+1)^3+
      594*(P.code.length+2)*(D.span+1)^3+1 := by omega
    _ = _ := by ring
  have hcap : t+(j+1) ≤ P.commandCap 0-1 := by
    change t+(j+1) ≤ 600*(P.code.length+2)*(P.description.span+1)^3+1 at hcount
    change t+(j+1) ≤ 600*(P.code.length+0+2)*(P.description.span+1)^3+2-1
    simp only [Nat.add_zero]
    omega
  have hsum : t+(j+1)+(P.commandCap 0-1-(t+(j+1)))=P.commandCap 0-1 := by omega
  have hd:=done_padding u (offset+(t+(j+1)))
    (P.commandCap 0-1-(t+(j+1))) ((norConfig
      (reportData (D.data (some ∘ run P.code memory)) bit)
      none none none 1 .halt).mapControl State.compute)
  refine ⟨bit,?_⟩
  rw [← hsum,RandomInput.execute_append,hex]
  exact hd.1

end Program
end MindFormal.A695LogicPaper.GenericPaper
