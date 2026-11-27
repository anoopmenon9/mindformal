import MindFormal.Run.A595Carried.Episodes
import MindFormal.Run.PhysicalSolverMeasurability
import MindFormal.Tools.DeterministicBrownianShift.TubePrice

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695LearningValue
noncomputable section
open Set MeasureTheory A595Carried
open scoped NNReal BigOperators

/-- Primitive finite constant-loading data for the measurable native path
map. The input is a causal finite program; the path and both event records
are constructed by the physical solver. -/
structure FinitePathSystem (N n : ℕ) (T Λ J : Type*)
    [Fintype T] [Fintype Λ] [Fintype J] where
  data : MindDriftData (Fin N) n T Λ
  regular : PhysicalCoefficientRegularity data
  rate_nonneg : ∀ l, 0 ≤ data.rate l
  start : PhysicalState N n T Λ
  program : InputProgram N
  pause : Bool → ℝ
  pause_pos : ∀ c, 0 < pause c
  reads : PhysicalNativeReads N n T
  matrix : CoordinateIndex (Fin N) n T Λ → J → ℝ
  trace_zero : ∀ i l j, matrix (.inr (.inr (.inr (i,l)))) j = 0

variable {N n : ℕ} {T Λ J : Type*} [Fintype T] [Fintype Λ] [Fintype J]

abbrev CompactSources (H : ℝ≥0) (J : Type*) := J → C(Icc (0 : ℝ≥0) H, ℝ)

def FinitePathSystem.driver (S : FinitePathSystem N n T Λ J) (H : ℝ≥0)
    (w : CompactSources H J) : C(HorizonTime (H : ℝ), MindState (Fin N) n T Λ) :=
  ⟨fun t c ↦ ∑ j, S.matrix c j *
      (w j ⟨⟨t,t.property.1⟩,bot_le,t.property.2⟩ - w j ⟨0,bot_le,bot_le⟩), by
    apply continuous_pi
    intro c
    apply continuous_finsetSum
    intro j _
    apply Continuous.const_mul
    apply Continuous.sub _ continuous_const
    exact (w j).continuous.comp (by fun_prop)⟩

def FinitePathSystem.finite (S : FinitePathSystem N n T Λ J) (H : ℝ≥0)
    (w : CompactSources H J) : PhysicalCouplingData (H : ℝ) N n T Λ where
  horizon_nonneg := H.coe_nonneg
  data := S.data
  regular := S.regular
  rate_nonneg := S.rate_nonneg
  start := S.start
  driver := S.driver H w
  driver_zero := by
    ext c
    have hz : (⟨⟨(0 : ℝ),le_rfl⟩,bot_le,H.coe_nonneg⟩ : Icc (0 : ℝ≥0) H) =
        ⟨0,bot_le,bot_le⟩ := Subtype.ext (Subtype.ext rfl)
    simp only [driver,ContinuousMap.coe_mk,hz,sub_self,mul_zero,Finset.sum_const_zero,
      Pi.zero_apply]
  driver_trace := by
    intro t i l
    simp [driver,mindTrace,S.trace_zero]
  world := {
    read := fun t h ↦ S.program.read (t,h)
    measurable := fun h _ ↦ S.program.measurable.comp
      ((measurable_id.max measurable_const).prodMk
        (actionPast_measurable.comp
          ((measurable_id.max measurable_const).prodMk measurable_const)))
    nonnegative := fun h _ t _ ↦ S.program.nonnegative (t,actionPast t h)
    bounded := fun h _ ↦ ⟨S.program.bound,S.program.bound_nonneg,
      fun t _ ↦ S.program.bounded (t,actionPast t h)⟩ }
  pause := S.pause
  pause_pos := S.pause_pos
  guard := S.reads.guards
  score := fun c ↦ S.reads.scores (Λ := Λ) c

/-- This native path map includes both release clocks and the complete
physical equations. No prescribed successful record is supplied. -/
def FinitePathSystem.path (S : FinitePathSystem N n T Λ J) (H : ℝ≥0)
    (w : CompactSources H J) : C(HorizonTime (H : ℝ), PhysicalState N n T Λ) :=
  (S.finite H w).coupledPath

theorem FinitePathSystem.driver_measurable (S : FinitePathSystem N n T Λ J) (H : ℝ≥0) :
    Measurable (S.driver H) := by
  apply ContinuousMap.measurable_iff_eval.mpr
  intro t
  apply Measurable.of_eval
  intro c
  change Measurable (fun w : CompactSources H J ↦ ∑ j, S.matrix c j *
    (w j ⟨⟨t,t.property.1⟩,bot_le,t.property.2⟩-w j ⟨0,bot_le,bot_le⟩))
  apply Finset.measurable_sum
  intro j _
  exact (((ContinuousMap.measurable_eval _).comp (measurable_pi_apply j)).sub
    ((ContinuousMap.measurable_eval _).comp (measurable_pi_apply j))).const_mul _

/-- Primitive regularity and joint program measurability make the entire
finite native path a Borel function of the original compact source paths.
Its coupled construction is identified by physical uniqueness. -/
theorem FinitePathSystem.measurable (S : FinitePathSystem N n T Λ J) (H : ℝ≥0) :
    Measurable (S.path H) := by
  have hr := physical_response_measurable_horizon (S.finite H) S.data S.regular
    (fun _ ↦ rfl) H.coe_nonneg
    (by change Measurable (fun _ : CompactSources H J ↦ S.start.val); exact measurable_const)
    (by change Measurable (S.driver H); exact S.driver_measurable H)
    (by change Measurable (fun _ : CompactSources H J ↦ S.pause true); exact measurable_const) (by
      change Measurable (fun p :
        (CompactSources H J × {h : FiniteActionHistory (Fin N) // ChronologicalHistory h}) ×
          HorizonTime (H : ℝ) ↦
        S.program.read (max (p.2 : ℝ) 0, actionPast (max (p.2 : ℝ) 0) p.1.2.val))
      apply S.program.measurable.comp
      have ht : Measurable (fun p :
        (CompactSources H J × {h : FiniteActionHistory (Fin N) // ChronologicalHistory h}) ×
          HorizonTime (H : ℝ) ↦ max (p.2 : ℝ) 0) := by fun_prop
      exact ht.prodMk (actionPast_measurable.comp
        (ht.prodMk (measurable_subtype_coe.comp measurable_fst.snd))))
  exact (physical_coupled_measurable (S.finite H) H.coe_nonneg S.pause S.pause_pos
    S.reads.guards (fun c ↦ S.reads.scores (Λ := Λ) c) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) hr).2

end
end MindFormal.A695LearningValue
