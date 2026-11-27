import MindFormal.Example.A641Awareness.HorizonValues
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

def horizonValues (b : Bool) : Fin 2 → ℝ := ![1,if b then -1 else 0]
def horizonRelation (b : Bool) : ℝ := if b then 17/30 else 11/20

theorem horizon_quiet (b : Bool) :
    (2:ℝ)+(Real.tanh (horizonValues b 0)+Real.tanh (horizonValues b 1))/10 < 10 := by
  linarith [Real.tanh_lt_one (horizonValues b 0),Real.tanh_lt_one (horizonValues b 1)]

theorem horizon_raw_direction (P : Parameters) (b : Bool) :
    rawDirection (start 2 2 (horizonRelation b) (horizonValues b)).val
      (assembledDrift (mind (withHorizon P 2 (by norm_num))).drift (fun _ ↦ 2) 0
          (start 2 2 (horizonRelation b) (horizonValues b)).val-
        assembledDrift (mind (withHorizon P 1 (by norm_num))).drift (fun _ ↦ 2) 0
          (start 2 2 (horizonRelation b) (horizonValues b)).val)=
      if b then (-1/54:ℝ) else 1/54 := by
  cases b <;> dsimp [rawDirection,start,horizonRelation,horizonValues,mind,withHorizon,
    EquationInstance.drift,UnconfinedLearning.mind] <;>
    norm_num [UnconfinedLearning.drive,assembledInputs,rawInput,normalizedTarget,pool,
    assembledDrift,assembledResidual,assembledPresenceRate,mindActivity,mindTrace,mindRelation,
    mindValue,Fin.sum_univ_two,UnconfinedLearning.gain]

theorem horizon_raw_derivative (P : Parameters) (G : EquationGround Ω Coord)
    (hG : CompletedEquationGround G) (b : Bool) :
    ∀ᵐ ω ∂G.μ,HasDerivWithinAt
      (fun t ↦ raw ((global (withHorizon P 2 (by norm_num)) G hG
        2 2 (horizonRelation b) (horizonValues b) ω).state t)-
        raw ((global (withHorizon P 1 (by norm_num)) G hG
          2 2 (horizonRelation b) (horizonValues b) ω).state t))
      (if b then (-1/54:ℝ) else 1/54) (Ici 0) 0 := by
  filter_upwards [quiet_raw_derivative (withHorizon P 2 (by norm_num))
    (withHorizon P 1 (by norm_num)) G hG rfl 2 2 (horizonRelation b) (horizonValues b)
      (by norm_num) (by cases b <;> norm_num [horizonValues]) (horizon_quiet b)] with ω hd
  rwa [horizon_raw_direction] at hd


def horizonAbove (P : Parameters) (b : Bool) : Parameters :=
  if b then withHorizon P 1 (by norm_num) else withHorizon P 2 (by norm_num)
def horizonBelow (P : Parameters) (b : Bool) : Parameters :=
  if b then withHorizon P 2 (by norm_num) else withHorizon P 1 (by norm_num)

theorem horizon_raw_order (P : Parameters) (G : EquationGround Ω Coord)
    (hG : CompletedEquationGround G) (b : Bool) :
    ∀ᵐ ω ∂G.μ,∃ δ : ℝ,0 < δ ∧ ∀ t ∈ Ioo 0 δ,
      raw ((global (horizonBelow P b) G hG 2 2 (horizonRelation b) (horizonValues b) ω).state t) <
        raw ((global (horizonAbove P b) G hG 2 2 (horizonRelation b) (horizonValues b) ω).state t) := by
  cases b
  · filter_upwards [horizon_raw_derivative P G hG false] with ω hd
    obtain ⟨δ,hδ,hpos⟩ := right_positive_of_derivative hd (by norm_num)
      (by rw [global_start,global_start,sub_self])
    exact ⟨δ,hδ,fun t ht ↦ sub_pos.mp (hpos t ht)⟩
  · filter_upwards [horizon_raw_derivative P G hG true] with ω hd
    obtain ⟨δ,hδ,hpos⟩ := right_positive_of_derivative hd.neg (by norm_num) (by
      change -(raw _-raw _)=0
      rw [global_start,global_start,sub_self,neg_zero])
    refine ⟨δ,hδ,fun t ht ↦ ?_⟩
    have hh := hpos t ht
    change 0 < -(raw _-raw _) at hh
    simp only [horizonAbove,horizonBelow,↓reduceIte]
    linarith only [hh]

/-- A longer horizon alone has opposite later-awareness effects in two
complete native preparations. The boolean selects the direction; each
witness has a fixed positive native bar and a fixed finite observation
time with nonnull actual membership separation. -/
theorem horizon_membership_both_directions (P : Parameters) (G : EquationGround Ω Coord)
    (hG : CompletedEquationGround G) (b : Bool) :
    ∃ (n : ℕ) (q : ℚ),0 < q ∧ 0 < G.μ {ω |
      mindActivity ((withReadBar
        (global (horizonBelow P b) G hG 2 2 (horizonRelation b) (horizonValues b) ω) q).state
          (1/((n:ℝ)+1))) 0 < q ∧
      (q:ℝ) ≤ mindActivity ((withReadBar
        (global (horizonAbove P b) G hG 2 2 (horizonRelation b) (horizonValues b) ω) q).state
          (1/((n:ℝ)+1))) 0} := by
  apply select_membership (horizonAbove P b) (horizonBelow P b) G hG
    2 2 (horizonRelation b) (horizonValues b) (by norm_num) (horizon_quiet b)
  apply quiet_activity_order_of_raw (horizonAbove P b) (horizonBelow P b) G hG
    (by cases b <;> rfl) (by cases b <;> rfl)
    2 2 (horizonRelation b) (horizonValues b) (by norm_num)
    (by cases b <;> norm_num [horizonValues]) (horizon_quiet b)
    (by cases b <;> norm_num [raw,start,horizonRelation,horizonValues])
  exact horizon_raw_order P G hG b

end
end MindFormal.A641Awareness.ParameterFamily
