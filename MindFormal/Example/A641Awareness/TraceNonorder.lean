import MindFormal.Example.A641Awareness.Membership
import MindFormal.Tools.A641Awareness.DerivativeOrder

set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A641Awareness.ParameterFamily
noncomputable section
open Set MeasureTheory Filter Topology
open scoped NNReal BigOperators
variable {Ω : Type*} [MeasurableSpace Ω]

def withTrace (P : Parameters) (ρ : ℝ) (hρ : 0 < ρ) : Parameters :=
  {P with trace:=ρ,trace_pos:=hρ}
def traceX (b : Bool) : ℝ≥0 := if b then 1 else 2
def traceR (b : Bool) : ℝ≥0 := if b then 2 else 1
def traceW (b : Bool) : ℝ := if b then 2/3 else 4/9

theorem trace_quiet (b : Bool) :
    (traceX b:ℝ)+(Real.tanh ((0:Fin 2 → ℝ) 0)+Real.tanh ((0:Fin 2 → ℝ) 1))/10 < 10 := by
  cases b <;> norm_num [traceX]

theorem trace_raw_direction (P : Parameters) (b : Bool) :
    rawDirection (start (traceX b) (traceR b) (traceW b) 0).val
      (assembledDrift (mind (withTrace P 2 (by norm_num))).drift (fun _ ↦ 2) 0
          (start (traceX b) (traceR b) (traceW b) 0).val-
        assembledDrift (mind (withTrace P 1 (by norm_num))).drift (fun _ ↦ 2) 0
          (start (traceX b) (traceR b) (traceW b) 0).val)=
      if b then (-1/9:ℝ) else 1/4 := by
  cases b <;> dsimp [rawDirection,start,traceX,traceR,traceW,mind,withTrace,
    EquationInstance.drift,UnconfinedLearning.mind] <;>
    norm_num [UnconfinedLearning.drive,assembledInputs,rawInput,normalizedTarget,pool,
      assembledDrift,assembledResidual,assembledPresenceRate,mindActivity,mindTrace,mindRelation,
      mindValue,Fin.sum_univ_two,UnconfinedLearning.gain]

theorem trace_raw_derivative (P : Parameters) (G : EquationGround Ω Coord)
    (hG : CompletedEquationGround G) (b : Bool) :
    ∀ᵐ ω ∂G.μ,HasDerivWithinAt
      (fun t ↦ raw ((global (withTrace P 2 (by norm_num)) G hG
        (traceX b) (traceR b) (traceW b) 0 ω).state t)-
        raw ((global (withTrace P 1 (by norm_num)) G hG
          (traceX b) (traceR b) (traceW b) 0 ω).state t))
      (if b then (-1/9:ℝ) else 1/4) (Ici 0) 0 := by
  filter_upwards [quiet_raw_derivative (withTrace P 2 (by norm_num))
    (withTrace P 1 (by norm_num)) G hG rfl (traceX b) (traceR b) (traceW b) 0
      (by cases b <;> norm_num [traceX]) (by norm_num) (trace_quiet b)] with ω hd
  rwa [trace_raw_direction] at hd

def traceAbove (P : Parameters) (b : Bool) : Parameters :=
  if b then withTrace P 1 (by norm_num) else withTrace P 2 (by norm_num)
def traceBelow (P : Parameters) (b : Bool) : Parameters :=
  if b then withTrace P 2 (by norm_num) else withTrace P 1 (by norm_num)

theorem trace_raw_order (P : Parameters) (G : EquationGround Ω Coord)
    (hG : CompletedEquationGround G) (b : Bool) :
    ∀ᵐ ω ∂G.μ,∃ δ : ℝ,0 < δ ∧ ∀ t ∈ Ioo 0 δ,
      raw ((global (traceBelow P b) G hG (traceX b) (traceR b) (traceW b) 0 ω).state t) <
        raw ((global (traceAbove P b) G hG (traceX b) (traceR b) (traceW b) 0 ω).state t) := by
  cases b
  · filter_upwards [trace_raw_derivative P G hG false] with ω hd
    obtain ⟨δ,hδ,hpos⟩ := right_positive_of_derivative hd (by norm_num)
      (by rw [global_start,global_start,sub_self])
    exact ⟨δ,hδ,fun t ht ↦ sub_pos.mp (hpos t ht)⟩
  · filter_upwards [trace_raw_derivative P G hG true] with ω hd
    obtain ⟨δ,hδ,hpos⟩ := right_positive_of_derivative hd.neg (by norm_num) (by
      change -(raw _-raw _)=0
      rw [global_start,global_start,sub_self,neg_zero])
    refine ⟨δ,hδ,fun t ht ↦ ?_⟩
    have hh := hpos t ht
    change 0 < -(raw _-raw _) at hh
    simp only [traceAbove,traceBelow,↓reduceIte]
    linarith only [hh]

/-- Faster original D4 traces have both possible later-awareness
effects on complete native matched-source runs. The signed residue change
is derived from the full writers in two primitive preparations. -/
theorem trace_membership_both_directions (P : Parameters) (G : EquationGround Ω Coord)
    (hG : CompletedEquationGround G) (b : Bool) :
    ∃ (n : ℕ) (q : ℚ),0 < q ∧ 0 < G.μ {ω |
      mindActivity ((withReadBar
        (global (traceBelow P b) G hG (traceX b) (traceR b) (traceW b) 0 ω) q).state
          (1/((n:ℝ)+1))) 0 < q ∧
      (q:ℝ) ≤ mindActivity ((withReadBar
        (global (traceAbove P b) G hG (traceX b) (traceR b) (traceW b) 0 ω) q).state
          (1/((n:ℝ)+1))) 0} := by
  apply select_membership (traceAbove P b) (traceBelow P b) G hG
    (traceX b) (traceR b) (traceW b) 0 (by cases b <;> norm_num [traceX]) (trace_quiet b)
  apply quiet_activity_order_of_raw (traceAbove P b) (traceBelow P b) G hG
    (by cases b <;> rfl) (by cases b <;> rfl)
    (traceX b) (traceR b) (traceW b) 0 (by cases b <;> norm_num [traceX]) (by norm_num)
    (trace_quiet b) (by cases b <;> norm_num [raw,start,traceX,traceR,traceW])
  exact trace_raw_order P G hG b

end
end MindFormal.A641Awareness.ParameterFamily
