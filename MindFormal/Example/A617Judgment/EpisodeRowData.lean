import MindFormal.Example.A617Judgment.EpisodeRowIntegral
set_option linter.style.header false

/-! Named coefficients evaluated on the original native path. -/
namespace MindFormal.A617Judgment.EpisodeFamily
noncomputable section
open Set MeasureTheory Matrix Episodes
open scoped BigOperators NNReal
attribute [local instance] Classical.decEq Classical.propDecidable
variable {N : ℕ}

def activityPath (R : PhysicalGlobalData N 1 Unit Unit) (t : ℝ) : Fin N → ℝ :=
  mindActivity (R.state t)

def tracePath (R : PhysicalGlobalData N 1 Unit Unit) (t : ℝ) : Fin N → ℝ :=
  fun k ↦ mindTrace (R.state t) k ()

def relationPath (R : PhysicalGlobalData N 1 Unit Unit) (t : ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  mindRelation (R.state t)

def nativeMatrix (P : Parameters) (R : PhysicalGlobalData N 1 Unit Unit)
    (i : Fin N) (t : ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  instantMatrix P.β (activityPath R t) (tracePath R t) i

def nativeForce (P : Parameters) (R : PhysicalGlobalData N 1 Unit Unit) (U : ℝ)
    (world : ℝ → Fin N) (i : Fin N) (t : ℝ) : Fin N → ℝ :=
  instantForce P.β (fun k ↦ portSignal U world k t) (activityPath R t) (tracePath R t) i

theorem activityPath_continuous (R : PhysicalGlobalData N 1 Unit Unit) :
    Continuous (activityPath R) := by
  apply continuous_pi
  intro i
  change Continuous (fun t ↦ R.state t (.inr (.inl i)))
  exact (continuous_apply _).comp R.state.continuous

theorem tracePath_continuous (R : PhysicalGlobalData N 1 Unit Unit) :
    Continuous (tracePath R) := by
  apply continuous_pi
  intro i
  change Continuous (fun t ↦ R.state t (.inr (.inr (.inr (i, ())))))
  exact (continuous_apply _).comp R.state.continuous

theorem relationPath_continuous (R : PhysicalGlobalData N 1 Unit Unit) :
    Continuous (relationPath R) := by
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  change Continuous (fun t ↦ R.state t (.inl (i, j)))
  exact (continuous_apply _).comp R.state.continuous

theorem nativeMatrix_continuousOn (P : Parameters) (R : PhysicalGlobalData N 1 Unit Unit)
    (a b : ℝ) (i j k : Fin N) :
    ContinuousOn (fun t ↦ nativeMatrix P R i t j k) (uIcc a b) :=
  instantMatrix_continuousOn (activityPath R) (tracePath R)
    (fun k ↦ ((continuous_apply k).comp (activityPath_continuous R)).continuousOn)
    (fun k ↦ ((continuous_apply k).comp (tracePath_continuous R)).continuousOn) i j k

theorem nativeForce_integrable (P : Parameters) (R : PhysicalGlobalData N 1 Unit Unit)
    (U : ℝ) (world : ℝ → Fin N) (hm : ∀ i, MeasurableSet {t | world t=i})
    (a b : ℝ) (i : Fin N) :
    IntervalIntegrable (nativeForce P R U world i) volume a b :=
  instantForce_integrable (fun t k ↦ portSignal U world k t)
    (activityPath R) (tracePath R) (fun k ↦ portSignal_integrable U world hm k a b)
    (fun k ↦ ((continuous_apply k).comp (activityPath_continuous R)).continuousOn)
    (fun k ↦ ((continuous_apply k).comp (tracePath_continuous R)).continuousOn) i

theorem native_row_drift_integrable (P : Parameters) (R : PhysicalGlobalData N 1 Unit Unit)
    (U : ℝ) (world : ℝ → Fin N) (hm : ∀ i, MeasurableSet {t | world t=i})
    (a b : ℝ) (i : Fin N) :
    IntervalIntegrable (fun t ↦ nativeForce P R U world i t -
      nativeMatrix P R i t *ᵥ relationPath R t i) volume a b :=
  (nativeForce_integrable P R U world hm a b i).sub
    (matrix_product_integrable (nativeMatrix P R i) (fun t ↦ relationPath R t i)
      (nativeMatrix_continuousOn P R a b i)
      (fun k ↦ ((continuous_apply k).comp
        ((continuous_apply i).comp (relationPath_continuous R))).continuousOn))

end
end MindFormal.A617Judgment.EpisodeFamily
