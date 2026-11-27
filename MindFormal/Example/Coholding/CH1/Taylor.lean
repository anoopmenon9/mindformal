import MindFormal.Example.Coholding.CH1.NativeFamily
import MindFormal.Example.Coholding.SourceBounds
set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false

/-! The CH1 quadratic reference retains both distinct value rates and
the first-order change of the full residual gain. Only coefficient
arithmetic and activity/trace bounds are reused from the older example. -/
namespace MindFormal.CoholdingCH1
noncomputable section
open Set MeasureTheory
open scoped BigOperators NNReal

def oldCoordinate : Coord → CoholdingSource.Coord
  | .inl ij => .inl ij
  | .inr (.inl i) => .inr (.inl i)
  | .inr (.inr (.inl (i,_,t))) => .inr (.inr (.inl (i,0,t)))
  | .inr (.inr (.inr il)) => .inr (.inr (.inr il))

def coefficient0 (joint : Bool) (c : Coord) : List ℚ :=
  CoholdingSource.coefficient0 joint (oldCoordinate c)

def coefficient1 (joint : Bool) : Coord → List ℚ
  | .inl (i,j) => if joint then
      if i = 2 then if j = 2 then [-1/2000,-27/2000] else [9/2000,-57/2000]
      else [1/200,17/200]
    else if i = 0 ∧ j = 0 then [1/200,13/200]
      else if i = 2 ∧ j = 0 then [0,-1/200] else []
  | .inr (.inr (.inl (i,b,_))) => if b = 0 then
      if joint then [0,1/5] else if i = 0 then [0,1/10] else []
    else if joint then [0,1] else if i = 0 then [0,2/5] else []
  | c => CoholdingSource.coefficient1 joint (oldCoordinate c)

def coefficient2 (joint : Bool) (c : Coord) : ℚ :=
  CoholdingSource.coefficient2 joint (oldCoordinate c)

def approximate (joint : Bool) (ε t : ℝ) : State := fun c ↦
  reval (coefficient0 joint c) ε+
    t*(reval (coefficient1 joint c) ε+(coefficient2 joint c : ℝ)*t)

def velocity (joint : Bool) (ε t : ℝ) : State := fun c ↦
  reval (coefficient1 joint c) ε+2*(coefficient2 joint c : ℝ)*t

theorem approximate_derivative (joint : Bool) (ε t : ℝ) (c : Coord) :
    HasDerivAt (fun s ↦ approximate joint ε s c) (velocity joint ε t c) t := by
  convert ((hasDerivAt_id t).mul
    ((hasDerivAt_const t (reval (coefficient1 joint c) ε)).add
      ((hasDerivAt_id t).const_mul (coefficient2 joint c : ℝ)))).const_add
        (reval (coefficient0 joint c) ε) using 1
  · funext s; dsimp [approximate]
  · dsimp [velocity]; ring

theorem approximate_continuous (joint : Bool) (ε : ℝ) : Continuous (approximate joint ε) := by
  apply continuous_pi
  intro c
  exact continuous_iff_continuousAt.mpr fun t ↦ (approximate_derivative joint ε t c).continuousAt

theorem approximate_initial (joint : Bool) (ε : ℚ) :
    approximate joint ε 0 = (start joint ε).val := by
  funext c
  rcases c with ⟨i,j⟩ | (i | (⟨i,b,t⟩ | ⟨i,l⟩)) <;>
    simp [approximate,coefficient0,oldCoordinate,CoholdingSource.coefficient0,
      reval,start,initialQ] <;> split_ifs <;> norm_num [reval]

theorem approximate_activity (joint : Bool) (ε t : ℝ) (i : Fin 3) :
    mindActivity (approximate joint ε t) i =
      mindActivity (CoholdingSource.approximate joint ε t) i := rfl

theorem approximate_trace (joint : Bool) (ε t : ℝ) (i : Fin 3) :
    mindTrace (approximate joint ε t) i () =
      mindTrace (CoholdingSource.approximate joint ε t) i () := rfl

theorem reference_physical (joint : Bool) {ε t : ℝ}
    (hε : ε ∈ Icc (0 : ℝ) (1/1000000)) (ht : t ∈ Icc (0 : ℝ) (1/25000)) :
    PhysicalMindState (approximate joint ε t) := by
  constructor
  · intro i; rw [approximate_activity]; exact (CoholdingSource.reference_physical joint hε ht).1 i
  · intro i l; cases l; rw [approximate_trace]; exact (CoholdingSource.reference_physical joint hε ht).2 i ()

theorem item_difference (ε t : ℝ) :
    mindActivity (approximate true ε t) 0-mindActivity (approximate false ε t) 0 =
      -ε*t/101+199*t^2/404000 := by
  rw [approximate_activity,approximate_activity]
  exact CoholdingSource.item_difference ε t

/-- Scaled time s = t/epsilon keeps the whole short window in a fixed box. -/
def approximateE (joint : Bool) (c : Coord) : RExpr (Fin 2) :=
  .add (CoholdingSource.hornerE (coefficient0 joint c))
    (.mul (.mul (.var 0) (.var 1))
      (.add (CoholdingSource.hornerE (coefficient1 joint c))
        (.mul (.const (coefficient2 joint c)) (.mul (.var 0) (.var 1)))))

def velocityE (joint : Bool) (c : Coord) : RExpr (Fin 2) :=
  .add (CoholdingSource.hornerE (coefficient1 joint c))
    (.mul (.const (2*coefficient2 joint c)) (.mul (.var 0) (.var 1)))

theorem eval_approximateE (joint : Bool) (c : Coord) (ε s : ℝ) :
    (approximateE joint c).eval ![ε,s] = approximate joint ε (ε*s) c := by
  simp [approximateE,RExpr.eval,CoholdingSource.eval_hornerE,approximate]

theorem eval_velocityE (joint : Bool) (c : Coord) (ε s : ℝ) :
    (velocityE joint c).eval ![ε,s] = velocity joint ε (ε*s) c := by
  simp [velocityE,RExpr.eval,CoholdingSource.eval_hornerE,velocity]

end
end MindFormal.CoholdingCH1
