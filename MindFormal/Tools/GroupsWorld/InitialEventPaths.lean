import MindFormal.Tools.GroupsWorld.InitialRowAgreement
import MindFormal.Tools.GroupsWorld.HilbertGlobal
import MindFormal.Tools.ReflectedProcess
set_option linter.style.header false
set_option maxSynthPendingDepth 5

/-! A free reflected-equation input respects events known at time zero.
Its stochastic part is identified by original-row multiplication. -/

namespace MindFormal.GroupsWorld
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal Topology
open ItoFiltration
open MathFin.ItoIntegralL2 (timeMeasure)

variable {Ω I J : Type*} [mΩ : MeasurableSpace Ω] [Fintype I] [Countable J]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ}

namespace HSLipschitzCoeff

theorem freePath_eq_on_initial (c : HSLipschitzCoeff ℱ I J)
    (hB : BrownianFiltration μ ℱ B) {T : ℝ≥0}
    (E : Set Ω) (hE : MeasurableSet[ℱ 0] E) (x₀ y₀ : Ω → I → ℝ)
    (X Y : Lp (I → ℝ) 2 (predMeasure ℱ μ T))
    (hi : ∀ᵐ ω ∂μ, ω ∈ E → x₀ ω = y₀ ω)
    (hXY : ∀ᵐ z ∂(predMeasure ℱ μ T), z.2 ∈ E → X z = Y z) :
    ∀ᵐ ω ∂μ, ω ∈ E → ∀ t, c.freePath hB x₀ X t ω = c.freePath hB y₀ Y t ω := by
  classical
  let S : Set (ℝ≥0 × Ω) := {z | z.2 ∈ E}
  have hS : MeasurableSet[ℱ.predictable] S := measurableSet_initial_event E hE
  have hb : ∀ᵐ z ∂(predMeasure ℱ μ T),
      S.indicator (fun z ↦ c.drift z (X z)) z = S.indicator (fun z ↦ c.drift z (Y z)) z := by
    filter_upwards [hXY] with z hz
    by_cases h : z.2 ∈ E
    · simp only [indicator_of_mem (show z ∈ S from h), hz h]
    · simp only [indicator_of_notMem (show z ∉ S from h)]
  have hbsection := ae_ae_of_ae_predMeasure (ℱ := ℱ) (by
    let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
    exact ((c.stronglyMeasurable_drift (Lp.stronglyMeasurable X).measurable).indicator hS)
      |>.measurableSet_eq_fun
        ((c.stronglyMeasurable_drift (Lp.stronglyMeasurable Y).measurable).indicator hS)) hb
  have hr (i : I) := rowCont_eq_on_initial hB T E hE (c.ampRows X i) (c.ampRows Y i) (by
    filter_upwards [c.coeFn_ampRows X, c.coeFn_ampRows Y, hXY] with z hx hy he hω j
    rw [hx i j, hy i j, he hω])
  filter_upwards [hi, hbsection, ae_all_iff.mpr hr] with ω hiω hbω hrω hω t
  have hd : driftPath (fun z ↦ c.drift z (X z)) T t ω =
      driftPath (fun z ↦ c.drift z (Y z)) T t ω := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae_restrict_of_subset
      (Ioc_subset_Ioc_right (min_le_right t T)) hbω] with s hs
    simpa only [indicator_of_mem (show (s, ω) ∈ S from hω)] using hs
  have hm : rowVector hB T (c.ampRows X) t ω = rowVector hB T (c.ampRows Y) t ω :=
    funext fun i ↦ hrω i hω t
  simp only [freePath, hiω hω, hd, hm]

theorem IsSolution.congr_coeff {c d : HSLipschitzCoeff ℱ I J}
    {hB : BrownianFiltration μ ℱ B} {T : ℝ≥0} {reflect : PathReflection I}
    {x₀ y₀ : Ω → I → ℝ} {Z : ℝ≥0 → Ω → I → ℝ}
    (hZ : c.IsSolution (T := T) hB reflect x₀ Z)
    (hi : x₀ =ᵐ[μ] y₀)
    (hβ : ∀ z x, c.drift z x = d.drift z x)
    (ha : ∀ z x, c.amp z x = d.amp z x) :
    d.IsSolution (T := T) hB reflect y₀ Z := by
  obtain ⟨hc, had, hm, he⟩ := hZ
  let X := hm.toLp (fun z : ℝ≥0 × Ω ↦ Z z.1 z.2)
  have hr : ∀ i, c.ampRows X i = d.ampRows X i := by
    intro i
    apply Subtype.ext
    funext j
    apply Lp.ext
    filter_upwards [c.coeFn_ampRows X, d.coeFn_ampRows X] with z hx hy
    rw [hx i j, hy i j, ha]
  refine ⟨hc, had, hm, ?_⟩
  filter_upwards [he, hi] with ω hω hiω t
  rw [hω t]
  change reflectPath reflect T (fun s ↦ c.freePath hB x₀ X s ω) t =
    reflectPath reflect T (fun s ↦ d.freePath hB y₀ X s ω) t
  congr 1
  funext s
  have hrall : c.ampRows X = d.ampRows X := funext hr
  simp only [freePath, hiω, hβ, hrall]

end HSLipschitzCoeff
end
end MindFormal.GroupsWorld
