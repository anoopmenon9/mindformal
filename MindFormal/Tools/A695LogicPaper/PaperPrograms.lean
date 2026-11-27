import MindFormal.Tools.A695LogicPaper.PaperArithmetic
import MindFormal.Tools.A695LogicPaper.PaperForecasts

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.A695LogicPaper.PaperGames
noncomputable section
open IntegerProgram

/-- Width bounds are computed from the finite syntax and input bound,
including every intermediate integer. No desired arithmetic answer is given. -/
def boundedArithmetic (cs : List Command) (hc : 0<cs.length)
    (input : Values) (R M : ℕ) (hs : ∀ r,R ≤ r → input r=0)
    (hb : ∀ r,input r ≤ M) : Arithmetic where
  commands:=cs
  positive:=hc
  registers:=R
  input:=input
  supported:=hs
  width:=sufficientWidth M cs
  fits:=sufficientWidth_fits M input hb cs
  input_fits:=by
    intro r
    have hbr:=hb r
    have hl:=growth_lower M cs.length
    have hp:=(growth M cs.length+1).lt_two_pow_self
    dsimp only [sufficientWidth]
    omega

def closenessTail (d : ℕ) : List Command :=
  [⟨80+2*d,.mul 9 8⟩,⟨81+2*d,.mul 10 (80+2*d)⟩,
    ⟨82+2*d,.add (80+2*d) 6⟩,⟨83+2*d,.mul 6 (80+2*d)⟩]

def closenessCommands (d : ℕ) : List Command :=
  forecastHeader++forecastCommands d++closenessTail d

theorem forecast_input_bound (report : Bool) : ∀ r,forecastInput report r ≤ 35 := by
  intro r
  have hb : report.toNat ≤ 1 := by cases report <;> decide
  unfold forecastInput
  split_ifs <;> omega

theorem forecast_input_supported (report : Bool) :
    ∀ r,30 ≤ r → forecastInput report r=0 := by
  intro r hr
  simp [forecastInput,show r≠0 by omega,show r≠1 by omega,show r≠2 by omega,
    show r≠3 by omega,show r≠4 by omega,show r≠5 by omega,show r≠6 by omega,
    show r≠7 by omega,show r≠8 by omega,show r≠9 by omega,show ¬r<30 by omega]

def closenessArithmetic (d : ℕ) (report : Bool) : Arithmetic :=
  boundedArithmetic (closenessCommands d)
    (by simp only [closenessCommands,List.length_append,forecast_header_length];omega)
    (forecastInput report) 30 35 (forecast_input_supported report) (forecast_input_bound report)

theorem closeness_length (d : ℕ) : (closenessCommands d).length=36+2*d := by
  simp only [closenessCommands,List.length_append,forecast_header_length,
    forecast_commands_length,closenessTail,List.length_cons,List.length_nil]
  omega

theorem closeness_retains (d : ℕ) (report : Bool) :
    ∀ j ≤ d,evaluate (closenessCommands d) (forecastInput report) (numeratorReg j)=35*4^j ∧
      evaluate (closenessCommands d) (forecastInput report) (denominatorReg j)=7^j := by
  intro j hj
  have hh:=forecast_header_correct report
  have hc:=forecast_commands_correct _ hh.1 hh.2.1 hh.2.2.1 hh.2.2.2.1 d j hj
  rw [closenessCommands,evaluate_append,evaluate_append]
  have ht : ∀ c∈closenessTail d,80+2*d ≤ c.destination := by
    intro c hc
    simp only [closenessTail,List.mem_cons,List.not_mem_nil,or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl <;> dsimp <;> omega
  have hn:=numerator_reg_bound hj
  have hd:=denominator_reg_bound hj
  rw [evaluate_preserves_below _ _ ht _ _ (by omega),
    evaluate_preserves_below _ _ ht _ _ (by omega)]
  exact hc

theorem closeness_diagnostic (d : ℕ) (report : Bool) :
    let v:=evaluate (closenessCommands d) (forecastInput report)
    v (80+2*d)=20*report.toNat ∧ v (81+2*d)=80*report.toNat ∧
      v (82+2*d)=20*report.toNat ∧ v (83+2*d)=0 ∧ v 61=7 := by
  dsimp only
  rw [closenessCommands,evaluate_append,evaluate_append]
  let v:=evaluate (forecastCommands d) (evaluate forecastHeader (forecastInput report))
  have low (r : ℕ) (hr : r<64) : v r=evaluate forecastHeader (forecastInput report) r :=
    evaluate_preserves_below _ _ (forecast_destinations d) _ _ hr
  have hh:=forecast_header_correct report
  have h9 : v 9=report.toNat := (low 9 (by omega)).trans hh.2.2.2.2.1
  have h8 : v 8=20 := (low 8 (by omega)).trans hh.2.2.2.2.2
  have h10 : v 10=4 := (low 10 (by omega)).trans hh.2.2.1
  have h61 : v 61=7 := (low 61 (by omega)).trans hh.2.2.2.1
  have h6 : v 6=0 := (low 6 (by omega)).trans (by rfl)
  change evaluate (closenessTail d) v (80+2*d)=_ ∧
    evaluate (closenessTail d) v (81+2*d)=_ ∧
    evaluate (closenessTail d) v (82+2*d)=_ ∧
    evaluate (closenessTail d) v (83+2*d)=_ ∧ evaluate (closenessTail d) v 61=_
  simp only [closenessTail,evaluate,Command.eval,Operation.eval,
    Function.update_self,Function.update_of_ne (by omega : 80+2*d≠83+2*d),
    Function.update_of_ne (by omega : 80+2*d≠82+2*d),
    Function.update_of_ne (by omega : 80+2*d≠81+2*d),
    Function.update_of_ne (by omega : 81+2*d≠83+2*d),
    Function.update_of_ne (by omega : 81+2*d≠82+2*d),
    Function.update_of_ne (by omega : 82+2*d≠83+2*d)]
  simp [Function.update_of_ne,show (10 : ℕ)≠80+2*d by omega,
    show (6 : ℕ)≠80+2*d by omega,show (6 : ℕ)≠81+2*d by omega,
    show (6 : ℕ)≠82+2*d by omega,show (61 : ℕ)≠80+2*d by omega,
    show (61 : ℕ)≠81+2*d by omega,show (61 : ℕ)≠82+2*d by omega,
    show (61 : ℕ)≠83+2*d by omega,h9,h8,h10,h61,h6]
  omega

def centipedeInput (report : Bool) (r : ℕ) : ℕ :=
  if r ≤ 6 then r else if r=7 then 1 else if r=8 then report.toNat else 0

/-- Every comparison and conditional forecast is written to its own
register. Registers 19--22 retain the four selfish backward comparisons. -/
def centipedeCommands : List Command :=
  [⟨10,.mul 3 8⟩,⟨11,.add 3 10⟩,⟨12,.ge 11 4⟩,
    ⟨13,.select 12 4 11⟩,⟨14,.select 12 3 5⟩,⟨15,.mul 7 14⟩,
    ⟨16,.add 1 15⟩,⟨17,.ge 16 2⟩,⟨18,.select 12 1 0⟩,
    ⟨19,.ge 5 4⟩,⟨20,.ge 4 3⟩,⟨21,.ge 3 2⟩,⟨22,.ge 2 1⟩]

def centipedeArithmetic (report : Bool) : Arithmetic :=
  boundedArithmetic centipedeCommands (by decide) (centipedeInput report) 9 6
    (by intro r hr;simp [centipedeInput,show ¬r ≤ 6 by omega,
      show r≠7 by omega,show r≠8 by omega])
    (by intro r;have hb : report.toNat ≤ 1:=by cases report <;> decide
        unfold centipedeInput;split_ifs <;> omega)

theorem centipede_commands_correct (report : Bool) :
    let v:=evaluate centipedeCommands (centipedeInput report)
    v 11=3+3*report.toNat ∧ v 13=(if report then 6 else 4) ∧
    v 16=(if report then 6 else 4) ∧ v 17=1 ∧
    v 18=(if report then 0 else 1) ∧ v 19=1 ∧ v 20=1 ∧ v 21=1 ∧ v 22=1 := by
  cases report <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem finite_program_caps (d : ℕ) (report : Bool) :
    (closenessArithmetic d report).compiled.code.length ≤
      1000*(d+10)*((closenessArithmetic d report).width+1)^2 ∧
    (centipedeArithmetic report).compiled.code.length ≤
      10000*((centipedeArithmetic report).width+1)^2 ∧
    (closenessCommands (d+1)).length=(closenessCommands d).length+2 := by
  refine ⟨?_,?_,by rw [closeness_length,closeness_length];omega⟩
  · have h:=(closenessArithmetic d report).gate_cap
    change _ ≤ (closenessCommands d).length*(100*((closenessArithmetic d report).width+1)^2)
      at h
    rw [closeness_length] at h
    calc
      _ ≤ _ := h
      _ = ((36+2*d)*100)*((closenessArithmetic d report).width+1)^2 := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (by omega : (36+2*d)*100 ≤ 1000*(d+10))
  · have h:=(centipedeArithmetic report).gate_cap
    change _ ≤ 13*(100*((centipedeArithmetic report).width+1)^2) at h
    exact h.trans (by omega)

end
end MindFormal.A695LogicPaper.PaperGames
