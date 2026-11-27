import MindFormal.Tools.ReflectedRestart
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import Mathlib.Topology.ContinuousMap.Ordered
set_option linter.style.header false

namespace MindFormal
noncomputable section
open Set MeasureTheory Filter
open scoped NNReal Topology

/-- 02.12: a positive integer horizon strictly beyond any nonnegative time. -/
def timeCeiling (t : ℝ≥0) : ℝ≥0 := ⟨(⌈(t : ℝ)⌉₊ : ℝ)+1, by positivity⟩

/-- 02.12, constant-additive global patching: the chosen integer horizon
strictly exceeds its nonnegative time, including zero. No path is involved. -/
theorem timeCeiling_gt (t : ℝ≥0) : t < timeCeiling t := by
  have h := Nat.le_ceil (t : ℝ)
  change (t : ℝ) < (⌈(t : ℝ)⌉₊ : ℝ)+1
  linarith

variable {E : Type*} [TopologicalSpace E]

/-- 02.12: evaluate a family of finite paths at a fixed integer horizon
beyond the requested time. Compatibility below removes this choice. -/
def horizonGluedValue (f : ∀ H : ℝ≥0, C(HorizonTime (H : ℝ), E)) (t : ℝ≥0) : E :=
  f (timeCeiling t) ⟨t, t.property, (timeCeiling_gt t).le⟩

/-- 02.12, constant-additive global patching: finite continuous paths
compatible under closed-horizon restriction determine a value which equals
every finite path at every time on that horizon. This is a general gluing
lemma; the physical constructor proves its compatibility premise separately. -/
theorem horizonGluedValue_eq (f : ∀ H : ℝ≥0, C(HorizonTime (H : ℝ), E))
    (hf : ∀ H K : ℝ≥0, ∀ h : H ≤ K,
      prefixPath ⟨H, H.property, h⟩ (f K) = f H)
    (H t : ℝ≥0) (ht : t ≤ H) : horizonGluedValue f t = f H ⟨t, t.property, ht⟩ := by
  rcases le_total (timeCeiling t) H with h | h
  · exact (congrArg (fun p : C(HorizonTime (timeCeiling t : ℝ), E) ↦
      p ⟨t, t.property, (timeCeiling_gt t).le⟩) (hf (timeCeiling t) H h)).symm
  · exact congrArg (fun p : C(HorizonTime (H : ℝ), E) ↦ p ⟨t, t.property, ht⟩)
      (hf H (timeCeiling t) h)

/-- 02.12, constant-additive global patching: a restriction-compatible
family of continuous finite paths glues to a continuous path on R>=0. Local
agreement with one longer finite path supplies continuity, including at zero;
no uniform bound over horizons is required. -/
theorem horizonGluedValue_continuous (f : ∀ H : ℝ≥0, C(HorizonTime (H : ℝ), E))
    (hf : ∀ H K : ℝ≥0, ∀ h : H ≤ K,
      prefixPath ⟨H, H.property, h⟩ (f K) = f H) : Continuous (horizonGluedValue f) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  let H := timeCeiling t
  have hc : Continuous (fun s : ℝ≥0 ↦ (f H).IccExtend H.property s) := by fun_prop
  apply hc.continuousAt.congr_of_eventuallyEq
  filter_upwards [Iio_mem_nhds (timeCeiling_gt t)] with s hs
  exact (horizonGluedValue_eq f hf H s hs.le).trans
    (Set.IccExtend_val H.property (f H) ⟨s, s.property, hs.le⟩).symm

/-- 02.12: the continuous global path determined by compatible horizons. -/
def horizonGluedPath (f : ∀ H : ℝ≥0, C(HorizonTime (H : ℝ), E))
    (hf : ∀ H K : ℝ≥0, ∀ h : H ≤ K,
      prefixPath ⟨H, H.property, h⟩ (f K) = f H) : C(ℝ≥0, E) :=
  ⟨horizonGluedValue f, horizonGluedValue_continuous f hf⟩

end
end MindFormal
