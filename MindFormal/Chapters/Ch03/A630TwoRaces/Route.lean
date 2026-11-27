import MindFormal.Chapters.Ch03.A630TwoRaces.Depth
import MindFormal.Example.A630TwoRaces.RouteNative
import MindTag
set_option linter.style.header false

namespace MindFormal.A630TwoRaces
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld CountableContinuationRepair FiniteData
open scoped NNReal

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Finite J]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  {E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB}
  {a : A} {H : ℝ≥0} {P : Prefix.Parameters E a H}

/-- 03.20.16. P: the complete native finite-run certificate and the
constructed held reference, including a depth-positive output. H: all
stream, original bracket, complete writer and trace bounds; verified
signed native pulse contributions; the strict terminal lower and every
rival's upper score margin. C: the deeper output acts first with the
finite-event probability. Its held depth cost remains explicit, and the
native pulse is a separate contribution. The companion native example
below discharges these effects internally on a positive-probability run;
no awareness, pulse time or desired first label is assigned to that run. -/
@[clause "03.20" 16]
theorem result_03_20_16_L633 (C : FiniteData P) (R : C.RouteData)
    (Q : Prefix.Noise P) (D : PulseControl P) {Lv : ℝ} (hLv : 0 ≤ Lv)
    (hread : OutputValueControl P Lv) (w : Fin (N a))
    (hdepth : 0 < R.depth w) (hout : (E.observed.member a).reads.outputs w = true)
    (hdeadline : (E.observed.member a).reads.actionBar < C.lowerScore D.bound Lv D.lo H w)
    (hrivals : ∀ t ∈ Icc 0 (H : ℝ), ∀ j, j ≠ w →
      (E.observed.member a).reads.outputs j = true →
        C.upperScore D.bound Lv D.hi t j < (E.observed.member a).reads.actionBar) :
    (1 - Q.failure ≤ μ.real (C.winner w)) ∧ 0 < R.depth w ∧
      ∀ t ∈ Icc 0 (H : ℝ), C.reference t w ≤
        (1 - (E.observed.member a).activity.g) * C.routeGain ^ R.depth w *
          depthKernel (E.observed.member a).activity.ν (R.depth w) t :=
  ⟨C.winner_probability D hLv hread w hout hdeadline hrivals Q,hdepth,
    fun t ht ↦ C.reference_depth R C.routeGain_nonneg C.routeGain_row t ht w⟩

section NativeExample
variable {Ω : Type*} [mΩ : MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  [ℱ.IsRightContinuous] {B : RaceCoord → ℝ≥0 → Ω → ℝ}
  (hB : BrownianFiltration μ ℱ B)
  (hnull : ∀ s : Set Ω, μ s = 0 → MeasurableSet[ℱ 0] s)

/-- From rest with a positive initial H→L link, L has no direct input.
Its actual focus occurs at zero and its first act at a strictly positive
time by 1/100. The shared pool, every moving writer, all original noise
rows and both native clocks are the experiment's own. -/
theorem route_native_example_L633 :
    ∃ good : Set Ω, MeasurableSet good ∧ 1 - racePrice ≤ μ.real good ∧
      ∀ ω ∈ good, (firstSearch (raceRouteExperiment hB hnull
        (by norm_num [raceSmall] : (0 : ℝ) < (raceSmall : ℝ))).observed
          (1 / 100) ω () true rfl).event = some (0,1) ∧
        ∃ T, 0 < T ∧ T ≤ 1 / 100 ∧
          (firstSearch (raceRouteExperiment hB hnull
            (by norm_num [raceSmall] : (0 : ℝ) < (raceSmall : ℝ))).observed
              (1 / 100) ω () false rfl).event = some (T,1) := raceRoute_good hB hnull

end NativeExample
end
end MindFormal.A630TwoRaces
