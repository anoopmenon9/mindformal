import MindFormal.Equations.A881AcquiredRoutes.Formation
import MindFormal.Tools.A881AcquiredRoutes.RampRegularity
set_option linter.style.header false

/-! Primitive choices of the homogeneous formation family. No learned
matrix, successful noise path, quiet clock or desired error is a field.
The full row solution, traces and zero III reference are constructed. -/
set_option backward.isDefEq.respectTransparency false
namespace MindFormal.A881AcquiredRoutes
noncomputable section
open Set MeasureTheory
open scoped BigOperators NNReal

structure FormationPlan (N n : ℕ) (T : Type*) where
  activity : ActivityParameters
  β : ℝ
  beta_positive : 0 < β
  beta_lt_one : β < 1
  m : ℝ
  gain_positive : 0 < m
  ρ : ℝ
  rate_positive : 0 < ρ
  d : ℝ
  attention_positive : 0 < d
  t₀ : ℝ
  ramp_positive : 0 < t₀
  η : Fin n → ℝ
  η_positive : ∀ b, 0 < η b
  τ : T → ℝ
  τ_positive : ∀ h, 0 < τ h
  primary : Fin n → Fin N
  a : Fin N → ℝ
  plateau_nonnegative : ∀ i, 0 ≤ a i
  U : Fin N → ℝ
  input_nonnegative : ∀ i, 0 ≤ U i
  presented : Finset (Fin N)
  off_zero : ∀ i, i ∉ presented → U i = 0
  no_primary : ∀ b, U (primary b) = 0

variable {N n : ℕ} {T : Type*}

def FormationPlan.data (F : FormationPlan N n T) :=
  formationData F.activity F.β F.m F.ρ F.d F.η F.τ F.primary

def FormationPlan.state (F : FormationPlan N n T) :=
  formationState (n := n) (T := T) F.m F.β F.ρ F.t₀ F.a F.U

theorem FormationPlan.continuous (F : FormationPlan N n T) : Continuous F.state :=
  formationState_continuous _ _ _ _ _ _

theorem FormationPlan.zero (F : FormationPlan N n T) : F.state 0 = 0 :=
  formationState_zero _ _ _ _ _ _

theorem FormationPlan.physical (F : FormationPlan N n T) {t : ℝ} (ht : 0 ≤ t) :
    PhysicalMindState (F.state t) :=
  formationState_physical F.rate_positive.le F.ramp_positive F.a F.U
    F.plateau_nonnegative ht

theorem FormationPlan.ac (F : FormationPlan N n T) (H : ℝ) (c : CoordinateIndex (Fin N) n T Unit) :
    AbsolutelyContinuousOnInterval (fun t => F.state t c) 0 H := by
  rcases c with ij | (i | (iba | il))
  · have h : ContDiff ℝ 1 (fun t : ℝ => F.a ij.2 * rampRow F.m F.β F.ρ F.t₀ F.a F.U ij.1 t) :=
      contDiff_const.mul (rampRow_contDiff F.m F.β F.ρ F.t₀ F.a F.U ij.1)
    exact h.contDiffOn.absolutelyContinuousOnInterval
  · exact activityRamp_ac (F.a i) F.t₀ H
  · exact contDiff_const.contDiffOn.absolutelyContinuousOnInterval
  · have h : ContDiff ℝ 1 (fun t : ℝ => F.a il.1 * traceRamp F.ρ F.t₀ t) :=
      contDiff_const.mul (traceRamp_contDiff F.ρ F.t₀)
    exact h.contDiffOn.absolutelyContinuousOnInterval

theorem FormationPlan.full_II (F : FormationPlan N n T) (i j : Fin N) (t : ℝ) :
    HasDerivAt (fun s => mindRelation (F.state s) i j)
      (assembledDrift F.data F.U 0 (F.state t) (.inl (i, j))) t :=
  formation_full_II _ _ _ _ _ _ _ _ _ _ _ _ _ _

theorem FormationPlan.full_III (F : FormationPlan N n T) (i : Fin N) (b : Fin n) (h : T) (t : ℝ) :
    HasDerivAt (fun s => mindValue (F.state s) i b h)
      (assembledDrift F.data F.U 0 (F.state t) (.inr (.inr (.inl (i, b, h))))) t :=
  formation_III_zero _ _ _ _ _ _ _ _ _ _ _ F.no_primary _ _ _ _

theorem FormationPlan.full_D4 (F : FormationPlan N n T) (i : Fin N) (t : ℝ) :
    HasDerivAt (fun s => mindTrace (F.state s) i ())
      (assembledDrift F.data F.U 0 (F.state t) (.inr (.inr (.inr (i, ()))))) t :=
  formation_D4 _ _ _ _ _ _ _ _ _ _ _ _ _

end
end MindFormal.A881AcquiredRoutes
