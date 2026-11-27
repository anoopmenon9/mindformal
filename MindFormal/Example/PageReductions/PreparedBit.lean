import MindFormal.Example.PageReductions.NativeBitRun
import MindFormal.Example.PageReductions.ScalarContrast
import MindFormal.Run.RestartedActivity
import MindFormal.Run.RestartedExcursion
set_option linter.style.header false

/-! PAGE1 A6's literal two-content, two-value, covariance-null bit. -/
namespace MindFormal.PageReductions.NativeBit
noncomputable section
open Set MeasureTheory
open scoped NNReal
attribute [local instance] Classical.decEq Classical.propDecidable

def sumPair : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) where
  toFun := fun u _ ↦ u 0 + u 1
  map_add' := by intros; ext; simp; ring
  map_smul' := by intros; ext; simp; ring

def preparedSource (c : Coord 2) : Coord 2 := match c with
  | .inr (.inl _) => .inr (.inl 0)
  | .inr (.inr (.inl (i, _, t))) => .inr (.inr (.inl (i, 0, t)))
  | c => c

def preparedParameters : Parameters 2 where
  activity := ⟨1, 2, 1/2, by norm_num, by norm_num, by norm_num, by norm_num⟩
  β := 1/2
  focus := 1
  residue := 1
  gain := 1
  rate := 1
  saturated := true
  κ := sumPair
  awareness := 1/5
  attention := 1/5
  action := 1/2
  outputs := fun _ ↦ true
  pause := fun _ ↦ 1
  noise := fun _ ↦ 1
  source := preparedSource
  β_pos := by norm_num
  β_lt_one := by norm_num
  focus_pos := by norm_num
  gain_pos := by norm_num
  rate_pos := by norm_num
  awareness_nonneg := by norm_num
  pause_pos := fun _ ↦ by norm_num
  noise_pos := fun _ ↦ by norm_num
  κ_nonnegative := fun u hu _ ↦ add_nonneg (hu 0) (hu 1)

def preparedStart (bit : Bool) : PhysicalState 2 2 Unit Unit :=
  ⟨fun c ↦ match c with
    | .inr (.inr (.inl (i, b, _))) =>
        (if b = 0 then 1 else 0) * (if i = 0 then 1 else -1) *
          (if bit then 1 else -1)
    | _ => 0,
   by constructor <;> intros <;> exact le_rfl⟩

variable {Ω : Type*} [MeasurableSpace Ω]

def preparedWorld (G : EquationGround Ω (Coord 2)) :
    ConstructedWorld (mind preparedParameters) G :=
  world preparedParameters G (fun _ : Fin 1 ↦ 0) (by intros; exact le_rfl)
    (fun _ _ ↦ 0) measurable_const

def preparedExperiment (G : EquationGround Ω (Coord 2)) (hG : CompletedEquationGround G)
    (H : ℝ≥0) (bit : Bool) : StateExperiment Ω 2 2 Unit Unit (Coord 2) :=
  experimentWorld preparedParameters G hG H (preparedWorld G) (preparedStart bit)

/-- The global bounded transform kills every target, for arbitrary full
state, ongoing writes, delivered inputs and native attention pulses. -/
theorem zero_target {N : ℕ} (P : Parameters N)
    (hσ : 2 ≤ P.activity.σ) (hg : 1 / 2 ≤ P.activity.g)
    (u q : Fin N → ℝ) (z : MindState (Fin N) 2 Unit Unit) (i : Fin N) :
    normalizedTarget P.activity.σ P.activity.g
      (assembledInputs (canonicalPresenceData (mind P).drift) u q z) i = 0 := by
  let J := assembledInputs (canonicalPresenceData (mind P).drift) u q z
  have hJ (j : Fin N) : 0 ≤ J j ∧ J j < 1 :=
    Saturation.ratio_bounds (le_max_right _ _)
  have hp : 2 ≤ pool P.activity.σ J := by
    dsimp [pool]
    linarith [Finset.sum_nonneg (fun j (_ : j ∈ Finset.univ) ↦ (hJ j).1)]
  have hh : J i / pool P.activity.σ J ≤ 1/2 := by
    apply (div_le_iff₀ (by linarith : 0 < pool P.activity.σ J)).mpr
    linarith [(hJ i).2]
  exact max_eq_right (by linarith)

theorem prepared_target_zero (G : EquationGround Ω (Coord 2))
    (hG : CompletedEquationGround G) (H : ℝ≥0) (bit : Bool) (ω : Ω) (i : Fin 2) (t : ℝ) :
    ((preparedExperiment G hG H bit).supportHistory ω).target i t = 0 :=
  zero_target preparedParameters (by norm_num [preparedParameters])
    (by norm_num [preparedParameters]) _ _ _ _

/-- Equality of actual innovations is derived from the constant loading,
not assumed of the realized path. -/
theorem prepared_shared_drivers (G : EquationGround Ω (Coord 2))
    (hG : CompletedEquationGround G) (H : ℝ≥0) (bit : Bool) :
    ∀ᵐ ω ∂G.μ, ∀ t ≤ H,
      (((preparedExperiment G hG H bit).supportHistory ω).driver t (.inr (.inl 0)) =
        ((preparedExperiment G hG H bit).supportHistory ω).driver t (.inr (.inl 1))) ∧
      (∀ i, ((preparedExperiment G hG H bit).supportHistory ω).driver t
        (.inr (.inr (.inl (i, 0, ())))) =
        ((preparedExperiment G hG H bit).supportHistory ω).driver t
          (.inr (.inr (.inl (i, 1, ()))))) := by
  let E := preparedExperiment G hG H bit
  filter_upwards [E.ownPath_constant (constantNoise preparedParameters),
    physicalBrownian_good_ae E.own.data.toPhysicalNoiseData] with ω he hω t ht
  constructor
  · rw [E.own_driver_eq hω, E.own_driver_eq hω, he t ht, he t ht]
    rfl
  · intro i
    rw [E.own_driver_eq hω, E.own_driver_eq hω, he t ht, he t ht]
    rfl

end
end MindFormal.PageReductions.NativeBit
