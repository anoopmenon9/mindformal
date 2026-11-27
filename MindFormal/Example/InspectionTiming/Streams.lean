import MindFormal.Example.InspectionTiming.Instance
import MindFormal.Run.OwnBox
import MindFormal.Run.HomogeneousActWorld

set_option linter.style.header false
set_option linter.style.whitespace false

/-! SF1 paragraph 8's two presentations and common native-action return.
Both experiments use the same admitted instance and prepared initial state. -/
namespace MindFormal.InspectionTiming
noncomputable section
open Set MeasureTheory
open scoped NNReal
attribute [local instance] Classical.decEq Classical.propDecidable

/-- Sequential onsets are 0, 11/10, 22/10. -/
def onset (i : Fin 4) : ℝ := i.val * (11/10)

/-- True selects sequential, false simultaneous presentation. The primary
input is one and each option's offered amplitude is exactly 4/3. -/
def presentation (sequential : Bool) (t : ℝ) (i : Fin 4) : ℝ :=
  if i = 3 then 1 else
    if sequential then (if t ∈ Icc (onset i) (onset i+1) then 4/3 else 0) else 4/3

theorem presentation_measurable (sequential : Bool) : Measurable (presentation sequential) := by
  apply Measurable.of_eval
  intro i
  dsimp [presentation]
  split_ifs with hi hs
  · exact measurable_const
  · exact Measurable.ite measurableSet_Icc measurable_const measurable_const
  · exact measurable_const

theorem presentation_bounds (sequential : Bool) (t : ℝ) (i : Fin 4) :
    0 ≤ presentation sequential t i ∧ presentation sequential t i ≤ 4/3 := by
  simp only [presentation]
  split_ifs <;> norm_num

/-- The accepted printed label plus one is returned on the primary port;
option presentations end after that first act. -/
def returnVector (label : Fin 4 ⊕ Unit) (i : Fin 4) : ℝ :=
  if i = 3 then match label with | .inl j => j.val+2 | .inr _ => 1 else 0

def received (sequential : Bool) (p : ℝ × FiniteActionHistory (Fin 4)) : Fin 4 → ℝ :=
  if (p.2.val 0).2 = Sum.inr () then presentation sequential p.1
  else returnVector (p.2.val 0).2

theorem received_measurable (sequential : Bool) : Measurable (received sequential) := by
  have hl : Measurable (fun p : ℝ × FiniteActionHistory (Fin 4) ↦ (p.2.val 0).2) :=
    (((measurable_pi_apply 0).comp measurable_subtype_coe).comp measurable_snd).snd
  exact Measurable.ite (hl (measurableSet_singleton _))
    ((presentation_measurable sequential).comp measurable_fst)
    ((Measurable.of_discrete : Measurable returnVector).comp hl)

theorem received_bounds (sequential : Bool) (t : ℝ) (h : FiniteActionHistory (Fin 4))
    (i : Fin 4) : 0 ≤ received sequential (t,h) i ∧ received sequential (t,h) i ≤ 5 := by
  dsimp [received]
  split_ifs
  · have hb := presentation_bounds sequential t i
    constructor <;> linarith [hb.1, hb.2]
  · unfold returnVector
    split_ifs
    · split
      · rename_i j hj
        have hj' : (j.val : ℝ) ≤ 3 := by exact_mod_cast (show j.val ≤ 3 by omega)
        constructor <;> linarith [Nat.cast_nonneg (α := ℝ) j.val]
      · norm_num
    · norm_num

variable {Ω : Type*} [MeasurableSpace Ω]

/-- A causal bounded received stream, over the existing strict-past world
interface. No external transition system or prescribed native focus is added. -/
def world (G : EquationGround Ω Coord) (sequential : Bool) : ConstructedWorld mind G where
  world := fun t h _ ↦ received sequential (t,h)
  causal := {
    joint := (received_measurable sequential).comp
      ((measurable_coe_nnreal_real.comp measurable_fst.fst).prodMk
        (actionPast_measurable.comp
          ((measurable_coe_nnreal_real.comp measurable_fst.fst).prodMk
            (measurable_subtype_coe.comp measurable_fst.snd))))
    history_progressive := fun _ ↦ (received_measurable sequential).comp
      ((measurable_coe_nnreal_real.comp
        (measurable_subtype_coe.comp measurable_fst.fst)).prodMk
        (actionPast_measurable.comp
          ((measurable_coe_nnreal_real.comp
            (measurable_subtype_coe.comp measurable_fst.fst)).prodMk
            (measurable_subtype_coe.comp measurable_fst.snd))))
    common_bound := Filter.Eventually.of_forall fun _ h _ _ _ ↦
      ⟨5, by norm_num, fun t _ ↦
        (pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 5)).mpr fun i ↦ by
          change ‖received sequential (t,actionPast t h) i‖ ≤ 5
          rw [Real.norm_eq_abs, abs_of_nonneg (received_bounds sequential t _ i).1]
          exact (received_bounds sequential t _ i).2⟩ }
  nonnegative := fun _ h _ t _ i ↦ (received_bounds sequential t (actionPast t h) i).1
  off_sensed := fun _ _ _ _ _ i hi ↦ False.elim (hi (Finset.mem_univ i))

/-- The diagonal row's norm used in the noise bill; trace rows contribute zero. -/
def loadingBound (c : Coord) : ℝ := match c with
  | .inr (.inr (.inr _)) => 0
  | _ => epsilon

theorem loading_square (z : InstanceArguments 4 2 Unit Unit) (c : Coord) :
    ∑ j, (mind.amplitude z c j)^2 = loadingBound c ^ 2 := by
  simp_rw [loading]
  rcases c with c | (c | (c | c)) <;> simp [loadingBound]

/-- The common start and primitives are unchanged between streams. The
Brownian ground and its completion are primitive probability-space data. -/
def experiment (G : EquationGround Ω Coord) (hG : CompletedEquationGround G)
    (sequential : Bool) : StateExperiment Ω 4 2 Unit Unit Coord where
  mind := mind
  admission := admission
  ground := G
  completed := hG
  world := world G sequential
  start := ⟨fun _ ↦ start, measurable_const⟩
  start_sq := by let := G.probability; exact memLp_const _
  horizon := 2
  radius := 4
  radius_pos := by norm_num
  inputBound := 5
  allow := fun _ _ ↦ 1/1000000
  allow_pos := fun _ _ _ ↦ by norm_num
  bound := fun _ ↦ epsilon
  bound_pos := fun _ ↦ epsilon_pos
  amp_bound := by
    intro c z _ _ _
    rw [loading_square]
    rcases c with c | (c | (c | c)) <;> norm_num [loadingBound,epsilon]

/-- This equality concerns the original mechanism and the complete initial
state, not merely matching output tables. -/
theorem same_mechanism (G : EquationGround Ω Coord) (hG : CompletedEquationGround G) :
    (experiment G hG true).mind = (experiment G hG false).mind ∧
      (experiment G hG true).start = (experiment G hG false).start := ⟨rfl,rfl⟩

end
end MindFormal.InspectionTiming
