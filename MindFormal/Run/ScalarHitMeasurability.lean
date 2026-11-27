import MindFormal.Run.ScalarOUDeviation
import MindFormal.Tools.SolverMeasurability
import MindFormal.Equations.NativeMeasurability
set_option linter.style.header false

namespace MindFormal
noncomputable section
open Set MeasureTheory
open scoped NNReal

/-- 02.20 / SE1, B5--B6: the finite-horizon scalar threshold event in continuous-path
space. The non-strict threshold includes contact exactly at the horizon. -/
def scalarHit {H : ℝ} (a : ℝ) (x : C(HorizonTime H, ℝ)) : Prop := ∃ t, a ≤ x t

/-- 02.20 / SE1, B5--B6. For a finite real horizon and arbitrary real level, the set of
continuous scalar paths hitting that level is closed, hence Borel measurable.
Compact projection supplies attainment; no countable-time equality test is
substituted for hitting a closed threshold. -/
theorem scalarHit_closed {H : ℝ} (a : ℝ) :
    IsClosed {x : C(HorizonTime H, ℝ) | scalarHit a x} := by
  have hc : IsClosed {p : C(HorizonTime H, ℝ) × HorizonTime H | a ≤ p.1 p.2} :=
    isClosed_le continuous_const (by fun_prop)
  convert isClosedMap_fst_of_compactSpace _ hc using 1
  ext x
  simp [scalarHit]

/-- 02.20 / SE1, B5--B6. Every measurable family of continuous scalar paths has a
measurable finite-horizon hit event at every fixed real level, with no
probability, adaptation or Brownian hypothesis. -/
theorem scalarHit_measurable {Ω : Type*} [MeasurableSpace Ω] {H : ℝ}
    {x : Ω → C(HorizonTime H, ℝ)} (hx : Measurable x) (a : ℝ) :
    MeasurableSet {z | scalarHit a (x z)} := by
  exact (scalarHit_closed a).measurableSet.preimage hx

/-- 02.20 / SE1, B5--B6. The compact threshold event equals existence of a hit by the
constant endpoint extension on [0,H]. Assumptions: H>=0, continuous scalar
path and arbitrary level. This identifies the ScalarPassage event exactly. -/
theorem scalarHit_iff_extension {H : ℝ} (hH : 0 ≤ H) (a : ℝ)
    (x : C(HorizonTime H, ℝ)) :
    scalarHit a x ↔ ∃ t ∈ Icc 0 H, a ≤ x.IccExtend hH t := by
  constructor
  · rintro ⟨t,ht⟩
    exact ⟨t,t.property,by rw [show x.IccExtend hH t = x t from Set.IccExtend_val hH x t]; exact ht⟩
  · rintro ⟨t,ht,ha⟩
    exact ⟨⟨t,ht⟩,by
      rwa [show x.IccExtend hH t = x ⟨t,ht⟩ from Set.IccExtend_val hH x ⟨t,ht⟩] at ha⟩

/-- 02.20 / SE1, B5: the native search of a compact scalar threshold path, with release
zero, that same path as its ranking score, and the usual H+1 defer sentinel. -/
def scalarNativeSearch {H : ℝ} (hH : 0 ≤ H) (a : ℝ)
    (x : C(HorizonTime H, ℝ)) :
    NativeSearch (fun t (_ : Fin 1) ↦ x.IccExtend hH t-a)
      (fun t (_ : Fin 1) ↦ x.IccExtend hH t) 0 H :=
  Classical.choice (native_search_exists _ _ 0 H (fun _ ↦ by fun_prop))

/-- 02.20 / SE1, B5--B6. At H>=0 and a fixed nonnegative rate/real target, the reflected
OU solver is measurable jointly in a measurable real start and continuous
driver, on an arbitrary measurable parameter space. This includes random
F0 starts; measurability follows from Picard iterates and their limit. -/
theorem scalarOU_measurable {Ω : Type*} [MeasurableSpace Ω] {H : ℝ}
    (hH : 0 ≤ H) (ν : ℝ≥0) (target : ℝ) (start : Ω → ℝ)
    (w : Ω → C(HorizonTime H, ℝ)) (hs : Measurable start) (hw : Measurable w) :
    Measurable (fun z ↦ scalarOU hH ν target (start z) (w z)) := by
  let b := fun (_ : Ω) (_ : ℝ) ↦ scalarOUDrift ν target
  have hi (z : Ω) (x : C(HorizonTime H, Fin 1 → ℝ)) :
      IntervalIntegrable (fun t ↦ b z t (x.IccExtend hH t)) volume 0 H :=
    ((scalarOUDrift_lipschitz ν target).continuous.comp
      (x.IccExtend hH).continuous).intervalIntegrable _ _
  have hv := timeReflectedSolution_measurable hH (fun _ : Fin 1 ↦ true) b
    ((scalarOUDrift_lipschitz ν target).continuous.measurable.comp measurable_snd) hi
    (fun _ ↦ ⟨ν,fun _ _ ↦ scalarOUDrift_lipschitz ν target⟩)
    (fun z _ ↦ start z) (fun z ↦ scalarOUDriver hH (w z))
    (fun z ↦ scalarOUVector hH ν target (start z) (w z))
    (Measurable.of_eval (fun _ ↦ hs)) (by
      apply ContinuousMap.measurable_iff_eval.mpr
      intro t
      apply Measurable.of_eval
      intro i
      change Measurable (fun z ↦ w z t-w z ⟨0,le_rfl,hH⟩)
      exact ((ContinuousMap.measurable_eval t).comp hw).sub
        ((ContinuousMap.measurable_eval (⟨0,le_rfl,hH⟩ : HorizonTime H)).comp hw))
    (fun z ↦ scalarOU_fixed hH ν target (start z) (w z))
  apply ContinuousMap.measurable_iff_eval.mpr
  intro t
  exact (measurable_pi_apply 0).comp ((ContinuousMap.measurable_eval t).comp hv)

end
end MindFormal
