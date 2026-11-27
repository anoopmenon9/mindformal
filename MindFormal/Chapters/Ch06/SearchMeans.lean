import MindFormal.Chapters.Ch06.SearchPassage
import MindFormal.Run.SearchData
set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal
noncomputable section
open Set MeasureTheory
open scoped NNReal ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]
  {𝒩 : NoiseCase Ω (CoordinateIndex (Fin N) n T Λ) J}

/-- SE1 SE14--SE16, SI1 SI5--SI6: actual global continuous activity. -/
def LiveSearchData.globalActivity (P : LiveSearchData (Ω := Ω) (N := N) (n := n)
    (T := T) (Λ := Λ) (J := J) (𝒩 := 𝒩)) (z : Ω) : C(ℝ≥0, ℝ) :=
  ⟨fun t ↦ ((P.C.data.toPhysicalNoiseData.globalData z).state t) (.inr (.inl P.item)), by
    fun_prop⟩

/-- SE1 SE14--SE16, SI1 SI5--SI6: actual uncensored awareness time,
with infinity retained on permanent absence. -/
def LiveSearchData.wait (P : LiveSearchData (Ω := Ω) (N := N) (n := n)
    (T := T) (Λ := Λ) (J := J) (𝒩 := 𝒩)) (z : Ω) : ℝ≥0∞ :=
  scalarGlobalHit P.need (P.globalActivity z)

/-- SE1, SI1: the exact global primitive innovation projected to the
activity coordinate. This is the same driver as the actual constructed run. -/
def LiveSearchData.globalDriver (P : LiveSearchData (Ω := Ω) (N := N) (n := n)
    (T := T) (Λ := Λ) (J := J) (𝒩 := 𝒩)) (z : Ω) : C(ℝ≥0, ℝ) :=
  ⟨fun t ↦ (P.C.data.toPhysicalNoiseData.globalData z).driver t (.inr (.inl P.item)), by
    fun_prop⟩

/-- SE1, SI1: a constructed all-time same-driver OU comparison time;
its exact mean is not assumed by defining it. -/
def LiveSearchData.comparisonWait (P : LiveSearchData (Ω := Ω) (N := N) (n := n)
    (T := T) (Λ := Λ) (J := J) (𝒩 := 𝒩)) (target : ℝ) (z : Ω) : ℝ≥0∞ :=
  scalarGlobalHit P.need (scalarGlobalOU (actualScalarRate P.C.data.toPhysicalNoiseData)
    target P.start_nonneg (P.globalDriver z))

/-- SE1 SE15, SI1 SI5: the printed double-integral candidate mean for
the reflected constant-target scalar process, from start below need. -/
def searchReflectedMean (rate target sigma start need : ℝ) : ℝ :=
  2/sigma^2 * ∫ z in start..need, ∫ w in (0 : ℝ)..z,
    Real.exp (rate/sigma^2*(z^2-w^2-2*target*(z-w)))

/-- SE1 SE14, SI1 SI2: actual finite-horizon awareness equals a sublevel
of its actual uncensored global time, including endpoint contact. No tail,
mean, or exact Gaussian distribution assumption is used for this bridge. -/
theorem live_search_wait_hit (P : LiveSearchData (Ω := Ω) (N := N) (n := n)
    (T := T) (Λ := Λ) (J := J) (𝒩 := 𝒩)) (z : Ω) :
    P.wait z ≤ P.C.horizon ↔ z ∈ P.hit := by
  rw [LiveSearchData.wait,scalarGlobalHit_le_iff]
  constructor
  · rintro ⟨s,hs,ha⟩
    exact ⟨s,⟨s.coe_nonneg,hs⟩,ha⟩
  · rintro ⟨s,hs,ha⟩
    exact ⟨⟨s,hs.1⟩,hs.2,ha⟩

/-- SE1 SE15, SI1 SI6: all-future complete target enclosure is separate
from a finite corridor. It must hold almost surely before every first hit,
at every horizon, with all native modes and writers retained. -/
def GlobalSearchTargetEnclosure (P : LiveSearchData (Ω := Ω) (N := N) (n := n)
    (T := T) (Λ := Λ) (J := J) (𝒩 := 𝒩)) : Prop :=
  ∀ᵐ z ∂P.C.data.μ, ∀ H : ℝ≥0, ∀ t : HorizonTime (H : ℝ),
    (∀ s : HorizonTime (H : ℝ), s < t →
      actualScalarPath P.C.data.toPhysicalNoiseData H P.item z s < P.need) →
    let D := (P.C.data.toPhysicalNoiseData.globalData z).toFinite H
    P.lo ≤ D.scalarTarget D.coupledHistory P.item t ∧
      D.scalarTarget D.coupledHistory P.item t ≤ P.hi

/-- SI1 SI6 unrestricted mean, also SE1 SE15: the all-future target
enclosure, finite comparison tail and three explicit integrability/UI
hypotheses are separate from live_SI1's finite bound. The exact missing
globalTargetToHitComparison supplies extended-time ordering from that global
enclosure; stoppedItoMeanIdentification supplies ONLY the two constructed
OU mean integrals. Neither missing step nor any actual mean is proved or
assumed from a finite corridor. The actual mean sandwich follows below. -/
theorem live_SI1_mean (P : LiveSearchData (Ω := Ω) (N := N) (n := n)
    (T := T) (Λ := Λ) (J := J) (𝒩 := 𝒩)) (_hstart : P.start < P.need)
    (globalEnclosure : GlobalSearchTargetEnclosure P)
    (globalTargetToHitComparison : GlobalSearchTargetEnclosure P →
      ∀ᵐ z ∂P.C.data.μ, P.comparisonWait P.hi z ≤ P.wait z ∧
        P.wait z ≤ P.comparisonWait P.lo z)
    (comparisonFiniteTail : ∀ᵐ z ∂P.C.data.μ, P.comparisonWait P.lo z ≠ ∞)
    (actualUI : Integrable (fun z ↦ (P.wait z).toReal) P.C.data.μ)
    (lowerComparisonUI : Integrable (fun z ↦ (P.comparisonWait P.hi z).toReal) P.C.data.μ)
    (upperComparisonUI : Integrable (fun z ↦ (P.comparisonWait P.lo z).toReal) P.C.data.μ)
    (stoppedItoMeanIdentification :
      (∫ z, (P.comparisonWait P.hi z).toReal ∂P.C.data.μ) =
        searchReflectedMean (actualScalarRate P.C.data.toPhysicalNoiseData)
          P.hi P.sigma P.start P.need ∧
      (∫ z, (P.comparisonWait P.lo z).toReal ∂P.C.data.μ) =
        searchReflectedMean (actualScalarRate P.C.data.toPhysicalNoiseData)
          P.lo P.sigma P.start P.need) :
    searchReflectedMean (actualScalarRate P.C.data.toPhysicalNoiseData)
      P.hi P.sigma P.start P.need ≤ (∫ z, (P.wait z).toReal ∂P.C.data.μ) ∧
    (∫ z, (P.wait z).toReal ∂P.C.data.μ) ≤
      searchReflectedMean (actualScalarRate P.C.data.toPhysicalNoiseData)
        P.lo P.sigma P.start P.need ∧
    ∀ᵐ z ∂P.C.data.μ, P.wait z ≠ ∞ := by
  have ho := globalTargetToHitComparison globalEnclosure
  have hf : ∀ᵐ z ∂P.C.data.μ, P.wait z ≠ ∞ := by
    filter_upwards [ho,comparisonFiniteTail] with z hz ht
    exact ne_top_of_le_ne_top ht hz.2
  have hlo : (∫ z, (P.comparisonWait P.hi z).toReal ∂P.C.data.μ) ≤
      ∫ z, (P.wait z).toReal ∂P.C.data.μ := by
    apply integral_mono_ae lowerComparisonUI actualUI
    filter_upwards [ho,hf] with z hz ht
    exact ENNReal.toReal_mono ht hz.1
  have hhi : (∫ z, (P.wait z).toReal ∂P.C.data.μ) ≤
      ∫ z, (P.comparisonWait P.lo z).toReal ∂P.C.data.μ := by
    apply integral_mono_ae actualUI upperComparisonUI
    filter_upwards [ho,comparisonFiniteTail] with z hz ht
    exact ENNReal.toReal_mono ht hz.2
  rw [stoppedItoMeanIdentification.1] at hlo
  rw [stoppedItoMeanIdentification.2] at hhi
  exact ⟨hlo,hhi,hf⟩

end
end MindFormal
