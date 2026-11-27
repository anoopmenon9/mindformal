import MindFormal.Tools.A699Shared.ScalarPrefix
import MindFormal.Tools.A699Shared.ScalarRestriction
import MindFormal.Tools.A699Shared.PassageTime
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A699Shared
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal

/-- The global reflected OU path, constructed from the installed compact
solver. Each time is evaluated on its own past horizon; prefix uniqueness
below proves that these evaluations form one continuous causal path. -/
def globalScalar (ν : ℝ≥0) (T start : ℝ) (w : ℝ≥0 → ℝ)
    (hc : Continuous w) (t : ℝ≥0) : ℝ :=
  scalarOU t.coe_nonneg ν T start (restrictScalar t w hc)
    ⟨t, t.coe_nonneg, le_rfl⟩

theorem globalScalar_on_horizon (ν : ℝ≥0) (T : ℝ) {start : ℝ} (hs : 0 ≤ start)
    (w : ℝ≥0 → ℝ) (hc : Continuous w) (H t : ℝ≥0) (ht : t ≤ H) :
    globalScalar ν T start w hc t =
      scalarOU H.coe_nonneg ν T start (restrictScalar H w hc) ⟨t, t.coe_nonneg, ht⟩ := by
  have h := scalarOU_prefix t.coe_nonneg (show (t : ℝ) ≤ H from ht) ν T hs
    (restrictScalar H w hc)
  have he : prefixPath (show (t : ℝ) ≤ H from ht) (restrictScalar H w hc) =
      restrictScalar t w hc := by ext s; rfl
  rw [he] at h
  exact (congrArg (fun z : C(HorizonTime (t : ℝ), ℝ) ↦ z ⟨t, t.coe_nonneg, le_rfl⟩) h).symm

theorem globalScalar_continuous (ν : ℝ≥0) (T : ℝ) {start : ℝ} (hs : 0 ≤ start)
    (w : ℝ≥0 → ℝ) (hc : Continuous w) : Continuous (globalScalar ν T start w hc) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  let H : ℝ≥0 := t + 1
  let x := scalarOU H.coe_nonneg ν T start (restrictScalar H w hc)
  have hx : Continuous (fun s : ℝ≥0 ↦ x.IccExtend H.coe_nonneg s) :=
    (x.IccExtend H.coe_nonneg).continuous.comp NNReal.continuous_coe
  apply hx.continuousAt.congr
  filter_upwards [gt_mem_nhds (show t < H by dsimp [H]; simp)] with s hsH
  rw [globalScalar_on_horizon ν T hs w hc H s hsH.le]
  exact Set.IccExtend_val H.coe_nonneg x ⟨s, s.coe_nonneg, hsH.le⟩

theorem restrict_globalScalar (ν : ℝ≥0) (T : ℝ) {start : ℝ} (hs : 0 ≤ start)
    (w : ℝ≥0 → ℝ) (hc : Continuous w) (H : ℝ≥0) :
    restrictScalar H (globalScalar ν T start w hc) (globalScalar_continuous ν T hs w hc) =
      scalarOU H.coe_nonneg ν T start (restrictScalar H w hc) := by
  ext t
  change globalScalar ν T start w hc t.val.toNNReal = _
  have ht : t.val.toNNReal ≤ H := Real.toNNReal_le_iff_le_coe.mpr t.property.2
  rw [globalScalar_on_horizon ν T hs w hc H _ ht]
  congr 1
  exact Subtype.ext (Real.coe_toNNReal _ t.property.1)

theorem globalScalar_zero (ν : ℝ≥0) (T : ℝ) {start : ℝ} (hs : 0 ≤ start)
    (w : ℝ≥0 → ℝ) (hc : Continuous w) : globalScalar ν T start w hc 0 = start :=
  scalarOU_initial (by norm_num) ν T hs _

theorem globalScalar_nonneg (ν : ℝ≥0) (T : ℝ) {start : ℝ} (hs : 0 ≤ start)
    (w : ℝ≥0 → ℝ) (hc : Continuous w) (t : ℝ≥0) :
    0 ≤ globalScalar ν T start w hc t :=
  (scalarOU_dynamics t.coe_nonneg ν T hs _).nonnegative _

/-- Global existence at the physical floor from a continuous driver,
with the actual scalar integral equation on every compact horizon. This
provides all-horizon consistency rather than a family of supplied laws. -/
theorem globalScalar_dynamics (ν : ℝ≥0) (T : ℝ) {start : ℝ} (hs : 0 ≤ start)
    (w : ℝ≥0 → ℝ) (hc : Continuous w) (H : ℝ≥0) :
    ScalarDynamics H.coe_nonneg
      (restrictScalar H (globalScalar ν T start w hc) (globalScalar_continuous ν T hs w hc))
      (restrictScalar H w hc)
      (fun s ↦ ν * (T - globalScalar ν T start w hc s.toNNReal)) := by
  let x := globalScalar ν T start w hc
  have hx := globalScalar_continuous ν T hs w hc
  have he := scalarOU_dynamics H.coe_nonneg ν T hs (restrictScalar H w hc)
  rw [← restrict_globalScalar ν T hs w hc H] at he
  apply he.congr_forcing
  intro s hsH
  dsimp only
  rw [ContinuousMap.coe_IccExtend,
    Set.IccExtend_of_mem H.coe_nonneg _ ⟨hsH.1.le, hsH.2.le⟩]
  rfl

/-- The constructed global scalar is adapted to the driver's original
filtration. No completed or right-continuous enlargement is used. -/
theorem globalScalar_adapted {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (ℱ : Filtration ℝ≥0 mΩ) (ν : ℝ≥0) (T start : ℝ)
    (w : ℝ≥0 → Ω → ℝ) (hc : ∀ ω, Continuous fun t ↦ w t ω)
    (ha : StronglyAdapted ℱ w) :
    StronglyAdapted ℱ (fun t ω ↦ globalScalar ν T start (fun s ↦ w s ω) (hc ω) t) := by
  intro t
  let : MeasurableSpace Ω := ℱ t
  have hw : Measurable (fun ω ↦ restrictScalar t (fun s ↦ w s ω) (hc ω)) := by
    apply ContinuousMap.measurable_iff_eval.mpr
    intro s
    exact ((ha s.val.toNNReal).mono
      (ℱ.mono (Real.toNNReal_le_iff_le_coe.mpr s.property.2))).measurable
  have hm := @ou_path_measurable Ω (ℱ t) _ t.coe_nonneg ν T
    (fun _ ↦ start) _ measurable_const hw
  exact ((ContinuousMap.measurable_eval (Y := ℝ)
    (⟨t, t.coe_nonneg, le_rfl⟩ : HorizonTime (t : ℝ))).comp hm).stronglyMeasurable

end
end MindFormal.A699Shared
