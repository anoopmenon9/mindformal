import MindFormal.Tools.A695LogicPaper.IntegerWidths
import MindFormal.Tools.A695LogicPaper.CompilePositive

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.A695LogicPaper.PaperGames
open IntegerProgram

/-- Prepared game integers; the report bit represents the disclosed
number 20*b. Numerical meanings are prepared, responses are computed. -/
def forecastInput (report : Bool) (r : ℕ) : ℕ :=
  if r=0 then 35 else if r=1 then 1 else if r=2 then 2 else
  if r=3 then 2 else if r=4 then 3 else if r=5 then 3 else
  if r=6 then 0 else if r=7 then 1 else if r=8 then 20 else
  if r=9 then report.toNat else if 20 ≤ r ∧ r<30 then r-20 else 0

/-- Subtract 2 from the computed 3*3 by testing all ten candidates.
The comparisons and selection are actual operations, with no subtraction
oracle or precomputed response. -/
def differenceCommands (k : ℕ) : List Command :=
  [⟨32+3*k,.add (20+k) 2⟩,⟨33+3*k,.ge 11 (32+3*k)⟩,
    ⟨34+3*k,.select (33+3*k) (if k=0 then 6 else 34+3*(k-1)) (20+k)⟩]

def forecastHeader : List Command :=
  [⟨10,.mul 2 3⟩,⟨11,.mul 4 5⟩]++(List.range 10).flatMap differenceCommands

def numeratorReg (d : ℕ) : ℕ := if d=0 then 0 else 64+2*(d-1)
def denominatorReg (d : ℕ) : ℕ := if d=0 then 1 else 65+2*(d-1)

def forecastCommands : ℕ → List Command
  | 0 => []
  | d+1 => forecastCommands d++
    [⟨64+2*d,.mul (numeratorReg d) 10⟩,
      ⟨65+2*d,.mul (denominatorReg d) 61⟩]

theorem forecast_header_correct (report : Bool) :
    let v := evaluate forecastHeader (forecastInput report)
    v 0=35 ∧ v 1=1 ∧ v 10=4 ∧ v 61=7 ∧ v 9=report.toNat ∧ v 8=20 := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem forecast_header_length : forecastHeader.length=32 := by rfl

theorem forecast_commands_length (d : ℕ) : (forecastCommands d).length=2*d := by
  induction d with
  | zero => rfl
  | succ d ih => simp only [forecastCommands,List.length_append,List.length_cons,
      List.length_nil,ih]; omega

theorem evaluate_preserves_below (cs : List Command) (a : ℕ)
    (hc : ∀ c∈cs,a ≤ c.destination) (v : Values) (r : ℕ) (hr : r<a) :
    evaluate cs v r=v r := by
  induction cs generalizing v with
  | nil => rfl
  | cons c cs ih =>
    change evaluate cs (c.eval v) r=v r
    rw [ih (fun d hd ↦ hc d (List.mem_cons_of_mem _ hd))]
    exact Function.update_of_ne (by have h:=hc c (List.mem_cons_self); omega) _ _

theorem forecast_destinations (d : ℕ) :
    ∀ c∈forecastCommands d,64 ≤ c.destination := by
  induction d with
  | zero => simp [forecastCommands]
  | succ d ih =>
    intro c hc
    rcases List.mem_append.mp hc with h | h
    · exact ih c h
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with rfl | rfl <;> dsimp <;> omega

theorem numerator_reg_bound {j d : ℕ} (hj : j ≤ d) : numeratorReg j<64+2*d := by
  unfold numeratorReg
  split_ifs <;> omega

theorem denominator_reg_bound {j d : ℕ} (hj : j ≤ d) : denominatorReg j<64+2*d := by
  unfold denominatorReg
  split_ifs <;> omega

/-- Every successive forecast is computed from its predecessor and kept
in its own registers. Earlier forecasts are never overwritten. -/
theorem forecast_commands_correct (v : Values) (hnum : v 0=35) (hden : v 1=1)
    (h4 : v 10=4) (h7 : v 61=7) (d : ℕ) :
    ∀ j ≤ d,evaluate (forecastCommands d) v (numeratorReg j)=35*4^j ∧
      evaluate (forecastCommands d) v (denominatorReg j)=7^j := by
  induction d with
  | zero =>
    intro j hj
    have hj0 : j=0 := by omega
    subst j
    simpa only [forecastCommands,evaluate,numeratorReg,denominatorReg,ite_true,
      pow_zero,mul_one] using And.intro hnum hden
  | succ d ih =>
    intro j hj
    rw [forecastCommands,evaluate_append]
    let w := evaluate (forecastCommands d) v
    have h4w : w 10=4 :=
      (evaluate_preserves_below _ 64 (forecast_destinations d) v 10 (by omega)).trans h4
    have h7w : w 61=7 :=
      (evaluate_preserves_below _ 64 (forecast_destinations d) v 61 (by omega)).trans h7
    have hprev := ih d le_rfl
    change w (numeratorReg d)=35*4^d ∧ w (denominatorReg d)=7^d at hprev
    by_cases hle : j ≤ d
    · have hn := numerator_reg_bound hle
      have hd := denominator_reg_bound hle
      simpa only [evaluate,Command.eval,Function.update_of_ne (by omega :
          numeratorReg j≠65+2*d),Function.update_of_ne (by omega :
          numeratorReg j≠64+2*d),Function.update_of_ne (by omega :
          denominatorReg j≠65+2*d),Function.update_of_ne (by omega :
          denominatorReg j≠64+2*d)] using ih j hle
    · have hjs : j=d+1 := by omega
      subst j
      have hnp : numeratorReg (d+1)=64+2*d := by simp [numeratorReg]
      have hdp : denominatorReg (d+1)=65+2*d := by simp [denominatorReg]
      have hdb := denominator_reg_bound (le_refl d)
      rw [hnp,hdp]
      simp only [evaluate,Command.eval,Operation.eval,Function.update_self,
        Function.update_of_ne (by omega : 64+2*d≠65+2*d),
        Function.update_of_ne (by omega : denominatorReg d≠64+2*d),
        Function.update_of_ne (by omega : (61 : ℕ)≠64+2*d)]
      change w (numeratorReg d)*w 10=35*4^(d+1) ∧
        w (denominatorReg d)*w 61=7^(d+1)
      rw [h4w,h7w,hprev.1,hprev.2,pow_succ,pow_succ]
      constructor <;> ring

end MindFormal.A695LogicPaper.PaperGames
