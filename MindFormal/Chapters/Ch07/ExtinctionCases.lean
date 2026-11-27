import MindFormal.Chapters.Ch07.ExtinctionWriter
import MindFormal.Equations.RationalMind
set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false

/-! LI4.1's own strict local case and its nonnegative-forcing control,
as admitted finite rational minds and physical states. These are coefficient
cases, not worked stochastic preparations. -/
namespace MindFormal.ExtinctionCases
noncomputable section
open Set
open scoped BigOperators NNReal

def stateQ (w : ℚ) : CoordinateIndex (Fin 3) 1 Unit Unit → ℚ :=
  Sum.elim (fun ij ↦ if ij.1=0 then (if ij.2=1 then w else 0) else 1/10)
    (Sum.elim (fun i ↦ if i=0 then 1/10 else if i=1 then 2/5 else 3/5)
      (Sum.elim (fun _ ↦ 1/10) (fun il ↦ if il.1=0 then 1/5 else if il.1=1 then 2/5 else 2/5)))

def data (w : ℚ) : RationalMind 3 1 Unit Unit Unit where
  horizons := [()]
  rates := [()]
  ν := 1
  σ := 1
  g := 1/4
  β := 1/2
  η := fun _ ↦ 1
  τ := fun _ ↦ 1
  rate := fun _ ↦ 1
  driveInput := 1
  driveFocus := 1
  residue := fun _ ↦ 1
  presence := fun _ ↦ 1
  delivery := fun _ _ ↦ 1
  response := fun _ _ ↦ 1
  gainFloor := 1
  gainWeight := fun _ _ ↦ 1
  gainCap := 10
  sensed := Finset.univ
  primary := Finset.univ
  attentionActivity := 1
  attentionValue := fun _ _ ↦ 1
  outputActivity := 1
  outputValue := fun _ _ ↦ 1
  outputs := fun i ↦ i=0
  awarenessBar := 1/2
  attentionBar := 1/2
  actionBar := 1/5
  pause := fun _ ↦ 1/10
  loading := Sum.elim (fun _ _ ↦ 1)
    (Sum.elim (fun _ _ ↦ 1) (Sum.elim (fun _ _ ↦ 1) (fun _ _ ↦ 0)))
  start := stateQ w
  schedule := [⟨1,fun i ↦ [if i=2 then 1 else 0],fun i ↦ if i=2 then 1 else 0⟩]

theorem admissible (w : ℚ) : (data w).Admissible := by
  constructor <;> norm_num [data]

def mind (w : ℚ) := (data w).toInstance (admissible w) 1

theorem admission (w : ℚ) : InstanceAdmission (mind w) :=
  (data w).admission (admissible w) (by norm_num)

def state (w : ℚ) : PhysicalState 3 1 Unit Unit :=
  ⟨fun c ↦ (stateQ w c : ℝ), by
    constructor
    · intro i; fin_cases i <;> norm_num [stateQ,mindActivity,mindTrace]
    · intro i l; fin_cases i <;> norm_num [stateQ,mindActivity,mindTrace]⟩

def input (i : Fin 3) : ℝ := if i=2 then 1 else 0
def focus (i : Fin 3) : ℝ := if i=2 then 1 else 0

/-- The full structural brackets in the source's strict and control cases.
The gain stays outside the bracket and is strictly positive by admission. -/
theorem brackets :
    structuralBracket (mind (1/2)).drift input focus (state (1/2)).val 0 2 = -1/50 ∧
    structuralBracket (mind (1/8)).drift input focus (state (1/8)).val 0 2 = 1/100 ∧
    structuralBracket (mind (1/2)).drift input focus (state (1/2)).val 0 1 = -9/200 := by
  norm_num [structuralBracket,mind,RationalMind.toInstance,EquationInstance.drift,
    state,stateQ,mindRelation,mindActivity,mindValue,mindTrace,data,input,focus,
    Fin.sum_univ_succ]

theorem writes :
    assembledDrift (mind (1/2)).drift input focus (state (1/2)).val (.inl (0,2)) < 0 ∧
    0 < assembledDrift (mind (1/8)).drift input focus (state (1/8)).val (.inl (0,2)) ∧
    0 < mindRelation (state (1/2)).val 0 1 ∧
    assembledDrift (mind (1/2)).drift input focus (state (1/2)).val (.inl (0,1)) < 0 := by
  have hM w := currentGain_pos (admission w) input (state w).val
  have hs := brackets
  simp only [relation_drift_eq,hs.1,hs.2.1,hs.2.2]
  refine ⟨mul_neg_of_pos_of_neg (hM _) (by norm_num),mul_pos (hM _) (by norm_num),?_,
    mul_neg_of_pos_of_neg (hM _) (by norm_num)⟩
  norm_num [mindRelation,state,stateQ]

end
end MindFormal.ExtinctionCases
