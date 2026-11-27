import MindFormal.Example.Coholding.SourceMind
set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false

/-! L85: the full eighteen-coordinate quadratic comparison for 05.25.
These polynomials are approximate references. Their complete drift residual
must be charged; they are not passed off as exact LearningReferences. -/
namespace MindFormal.CoholdingSource
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators

/-- Constant-in-time coefficient, as a polynomial in epsilon. -/
def coefficient0 (joint : Bool) : Coord → List ℚ
  | .inl (i,j) => if i = 2 then if j = 2 then [1/10] else [0,1] else []
  | .inr (.inl i) => if joint = true ∨ i = 0 then [1/10] else []
  | .inr (.inr (.inl _)) => []
  | .inr (.inr (.inr (i,_))) => if joint = true ∨ i = 0 then [1/10] else []

/-- Linear-in-time coefficient, retaining the first-order epsilon term
of the complete I, II, III and D4 drift. -/
def coefficient1 (joint : Bool) : Coord → List ℚ
  | .inl (i,j) => if joint then
      if i = 2 then if j = 2 then [-1/2000,-1/100] else [9/2000,-3/50]
      else [1/200,1/20]
    else if i = 0 ∧ j = 0 then [1/200,1/20]
      else if i = 2 ∧ j = 0 then [0,-1/200] else []
  | .inr (.inl i) => if joint then
      if i = 2 then [-91/1010,599/61206] else [-1/10,499/606]
    else if i = 0 then [-1/10,5/6] else []
  | .inr (.inr (.inl (i,_,_))) => if joint then [0,1/5]
      else if i = 0 then [0,1/10] else []
  | .inr (.inr (.inr _)) => []

/-- Quadratic-in-time coefficient at epsilon zero. Both complete relation
writers contribute to these coefficients. -/
def coefficient2 (joint : Bool) : Coord → ℚ
  | .inl (i,j) => if joint then
      if i = 2 then if j = 2 then 17493/80800000 else -174607/80800000
      else -213/80000
    else if i = 0 ∧ j = 0 then -211/80000 else 0
  | .inr (.inl i) => if joint then
      if i = 2 then 845573/20606020 else 41/808
    else if i = 0 then 201/4000 else 0
  | .inr (.inr (.inl _)) => 0
  | .inr (.inr (.inr (i,_))) => if joint then
      if i = 2 then -91/2020 else -1/20
    else if i = 0 then -1/20 else 0

def approximate (joint : Bool) (ε t : ℝ) : State := fun c ↦
  reval (coefficient0 joint c) ε +
    t*(reval (coefficient1 joint c) ε+(coefficient2 joint c : ℝ)*t)

def velocity (joint : Bool) (ε t : ℝ) : State := fun c ↦
  reval (coefficient1 joint c) ε+2*(coefficient2 joint c : ℝ)*t

theorem approximate_derivative (joint : Bool) (ε t : ℝ) (c : Coord) :
    HasDerivAt (fun s ↦ approximate joint ε s c) (velocity joint ε t c) t := by
  convert ((hasDerivAt_id t).mul
    ((hasDerivAt_const t (reval (coefficient1 joint c) ε)).add
      ((hasDerivAt_id t).const_mul (coefficient2 joint c : ℝ)))).const_add
        (reval (coefficient0 joint c) ε) using 1
  · funext s
    dsimp [approximate]
  · dsimp [velocity]
    ring

theorem approximate_continuous (joint : Bool) (ε : ℝ) : Continuous (approximate joint ε) := by
  apply continuous_pi
  intro c
  exact continuous_iff_continuousAt.mpr fun t ↦ (approximate_derivative joint ε t c).continuousAt

theorem approximate_initial (joint : Bool) (ε : ℚ) :
    approximate joint ε 0 = (start joint ε).val := by
  funext c
  rcases c with ⟨i,j⟩ | (i | (⟨i,b,t⟩ | ⟨i,l⟩)) <;>
    simp [approximate,coefficient0,reval,start,initialQ] <;>
    split_ifs <;> norm_num [reval]

/-- The two activity polynomials have the exact source leading
difference. No drift-trajectory conclusion is inferred from this identity. -/
theorem item_difference (ε t : ℝ) :
    mindActivity (approximate true ε t) 0-mindActivity (approximate false ε t) 0 =
      -ε*t/101+199*t^2/404000 := by
  norm_num [mindActivity,approximate,coefficient0,coefficient1,coefficient2,reval]
  ring

/-- A strict early deficit and the printed 198/505 late coefficient,
before the residual/noise error bill is applied. -/
theorem comparison_signs (ε : ℝ) (hε : 0 < ε) :
    mindActivity (approximate true ε ε) 0 < mindActivity (approximate false ε ε) 0 ∧
    mindActivity (approximate true ε (40*ε)) 0-
      mindActivity (approximate false ε (40*ε)) 0 = 198*ε^2/505 := by
  constructor
  · have hh := item_difference ε ε
    have hp : 0 < ε^2 := sq_pos_of_pos hε
    nlinarith
  · rw [item_difference]
    ring

/-- Two-variable Horner arithmetic used only for this finite source
calculation: variable zero is epsilon and variable one is time. -/
def hornerE : List ℚ → RExpr (Fin 2)
  | [] => .const 0
  | c::cs => .add (.const c) (.mul (.var 0) (hornerE cs))

theorem eval_hornerE (cs : List ℚ) (ε t : ℝ) :
    (hornerE cs).eval ![ε,t] = reval cs ε := by
  induction cs with
  | nil => simp [hornerE,RExpr.eval,reval]
  | cons c cs ih => simp [hornerE,RExpr.eval,reval,ih]

def approximateE (joint : Bool) (c : Coord) : RExpr (Fin 2) :=
  .add (hornerE (coefficient0 joint c))
    (.mul (.var 1) (.add (hornerE (coefficient1 joint c))
      (.mul (.const (coefficient2 joint c)) (.var 1))))

theorem eval_approximateE (joint : Bool) (c : Coord) (ε t : ℝ) :
    (approximateE joint c).eval ![ε,t] = approximate joint ε t c := by
  simp [approximateE,RExpr.eval,eval_hornerE,approximate]

end
end MindFormal.CoholdingSource
