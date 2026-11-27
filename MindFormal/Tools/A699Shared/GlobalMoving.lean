import MindFormal.Tools.A699Shared.GlobalScalar
import MindFormal.Tools.A699Shared.MovingScalar
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A699Shared
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal

def cappedPrimitive (H : ℝ≥0) (f : ℝ → ℝ) (hf : IntervalIntegrable f volume 0 H)
    (t : ℝ≥0) : ℝ :=
  scalarPrimitive H.coe_nonneg f hf ⟨min t H, (min t H).coe_nonneg, min_le_right _ _⟩

theorem cappedPrimitive_continuous (H : ℝ≥0) (f : ℝ → ℝ)
    (hf : IntervalIntegrable f volume 0 H) : Continuous (cappedPrimitive H f hf) :=
  (scalarPrimitive H.coe_nonneg f hf).continuous.comp (by fun_prop)

/-- A causal global continuation of a finite moving-target comparison.
Its forcing primitive is held fixed after the requested horizon; within
that horizon it is exactly the moving scalar solver. -/
def globalMoving (H ν : ℝ≥0) (T : ℝ → ℝ) (hT : IntervalIntegrable T volume 0 H)
    (start : ℝ) (w : ℝ≥0 → ℝ) (hc : Continuous w) : ℝ≥0 → ℝ :=
  globalScalar ν 0 start (fun t ↦ w t + cappedPrimitive H (fun s ↦ ν * T s) (hT.const_mul _) t)
    (hc.add (cappedPrimitive_continuous H _ _))

theorem globalMoving_continuous (H ν : ℝ≥0) (T : ℝ → ℝ)
    (hT : IntervalIntegrable T volume 0 H) {start : ℝ} (hs : 0 ≤ start)
    (w : ℝ≥0 → ℝ) (hc : Continuous w) : Continuous (globalMoving H ν T hT start w hc) :=
  globalScalar_continuous ν 0 hs _ _

theorem restrict_globalMoving (H ν : ℝ≥0) (T : ℝ → ℝ)
    (hT : IntervalIntegrable T volume 0 H) {start : ℝ} (hs : 0 ≤ start)
    (w : ℝ≥0 → ℝ) (hc : Continuous w) :
    restrictScalar H (globalMoving H ν T hT start w hc)
      (globalMoving_continuous H ν T hT hs w hc) =
      movingScalar H.coe_nonneg ν T hT start (restrictScalar H w hc) := by
  unfold globalMoving
  rw [restrict_globalScalar ν 0 hs]
  unfold movingScalar
  congr 1
  ext t
  dsimp only [restrictScalar, cappedPrimitive, ContinuousMap.coe_mk, ContinuousMap.add_apply]
  congr 2
  apply Subtype.ext
  change min ((t : ℝ).toNNReal : ℝ) (H : ℝ) = (t : ℝ)
  rw [Real.coe_toNNReal _ t.property.1, min_eq_left t.property.2]

theorem globalMoving_dynamics (H ν : ℝ≥0) (T : ℝ → ℝ)
    (hT : IntervalIntegrable T volume 0 H) {start : ℝ} (hs : 0 ≤ start)
    (w : ℝ≥0 → ℝ) (hc : Continuous w) :
    ScalarDynamics H.coe_nonneg
      (restrictScalar H (globalMoving H ν T hT start w hc)
        (globalMoving_continuous H ν T hT hs w hc)) (restrictScalar H w hc)
      (fun s ↦ ν * (T s - globalMoving H ν T hT start w hc s.toNNReal)) := by
  have he := movingScalar_dynamics H.coe_nonneg ν T hT hs (restrictScalar H w hc)
  rw [← restrict_globalMoving H ν T hT hs w hc] at he
  apply he.congr_forcing
  intro s hsH
  dsimp only
  rw [ContinuousMap.coe_IccExtend,
    Set.IccExtend_of_mem H.coe_nonneg _ ⟨hsH.1.le, hsH.2.le⟩]
  rfl

theorem globalMoving_adapted {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (ℱ : Filtration ℝ≥0 mΩ) (H ν : ℝ≥0) (T : ℝ → ℝ)
    (hT : IntervalIntegrable T volume 0 H) (start : ℝ)
    (w : ℝ≥0 → Ω → ℝ) (hc : ∀ ω, Continuous fun t ↦ w t ω)
    (ha : StronglyAdapted ℱ w) :
    StronglyAdapted ℱ (fun t ω ↦ globalMoving H ν T hT start (fun s ↦ w s ω) (hc ω) t) := by
  apply globalScalar_adapted
  intro t
  exact (ha t).add stronglyMeasurable_const

end
end MindFormal.A699Shared
