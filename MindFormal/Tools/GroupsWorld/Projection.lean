import MindFormal.Tools.GroupsWorld.HilbertPredictable
set_option linter.style.header false
set_option maxSynthPendingDepth 5

/-! Coordinate restriction preserves the original source coordinates and
commutes with the minimal product floor reflection. -/

namespace MindFormal.GroupsWorld
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology
open ItoFiltration

variable {I K J : Type*}

def stateSelect (e : K → I) : (I → ℝ) →L[ℝ] (K → ℝ) :=
  ContinuousLinearMap.pi fun k ↦ ContinuousLinearMap.proj (e k)

theorem stateSelect_apply (e : K → I) (x : I → ℝ) (k : K) : stateSelect e x k = x (e k) := rfl

def loadingSelect (e : K → I) : HilbertLoading I J →L[ℝ] HilbertLoading K J where
  toLinearMap :=
    { toFun := fun a ↦ WithLp.toLp 2 (fun k ↦ a (e k))
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  cont := (PiLp.continuous_toLp 2 _).comp
    (continuous_pi fun k ↦ PiLp.continuous_apply 2 _ (e k))

theorem loadingSelect_apply (e : K → I) (a : HilbertLoading I J) (k : K) (j : J) :
    loadingSelect e a k j = a (e k) j := rfl

variable [Fintype I] [Fintype K]

theorem stateSelect_norm_le (e : K → I) (x : I → ℝ) : ‖stateSelect e x‖ ≤ ‖x‖ := by
  apply pi_norm_le_iff_of_nonneg (norm_nonneg _)|>.mpr
  intro k
  exact norm_le_pi_norm x (e k)

theorem stateSelect_reflectPath_floor (e : K → I) (mask : I → Bool) (T : ℝ≥0)
    {p : ℝ≥0 → I → ℝ} (hp : Continuous p) (t : ℝ≥0) :
    stateSelect e (reflectPath (.floor mask) T p t) =
      reflectPath (.floor (mask ∘ e)) T (fun s ↦ stateSelect e (p s)) t := by
  have hq : Continuous fun s ↦ stateSelect e (p s) := (stateSelect e).continuous.comp hp
  rw [reflectPath_of_continuous (.floor mask) T hp,
    reflectPath_of_continuous (.floor (mask ∘ e)) T hq]
  funext k
  have hcoord : pathCoordinate (toHorizon T (fun s ↦ stateSelect e (p s)) hq) k =
      pathCoordinate (toHorizon T p hp) (e k) := by
    ext s
    rfl
  change (if mask (e k) = true then floorReflection
      (pathCoordinate (toHorizon T p hp) (e k)) else
        pathCoordinate (toHorizon T p hp) (e k)) (horizonPoint T t) =
      (if mask (e k) = true then floorReflection
      (pathCoordinate (toHorizon T (fun s ↦ stateSelect e (p s)) hq) k) else
        pathCoordinate (toHorizon T (fun s ↦ stateSelect e (p s)) hq) k) (horizonPoint T t)
  rw [hcoord]

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] [Countable J]
  {μ : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {T : ℝ≥0}

theorem hilbertLoading_rows_select (e : K → I)
    (a : ℝ≥0 × Ω → HilbertLoading I J) (hp : StronglyMeasurable[ℱ.predictable] a)
    (ha : MemLp a 2 (predMeasure ℱ μ T)) (k : K) :
    hilbertLoading_rows (fun z ↦ loadingSelect e (a z))
      ((loadingSelect e).continuous.comp_stronglyMeasurable hp)
      (ha.continuousLinearMap_comp (loadingSelect e)) k =
        hilbertLoading_rows a hp ha (e k) := by
  apply Subtype.ext
  funext j
  apply Lp.ext
  filter_upwards [hilbertLoading_rows_ae (fun z ↦ loadingSelect e (a z))
    ((loadingSelect e).continuous.comp_stronglyMeasurable hp)
    (ha.continuousLinearMap_comp (loadingSelect e)), hilbertLoading_rows_ae a hp ha]
    with z h1 h2
  exact (h1 k j).trans (h2 (e k) j).symm

end
end MindFormal.GroupsWorld
