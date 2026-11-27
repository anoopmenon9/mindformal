import MindFormal.Chapters.Ch15.ContrastMargin
import MindFormal.Tools.ItoStopping
import MindFormal.Tools.StoppedNeighbourhood
set_option linter.style.header false

namespace MindFormal.Transactions
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped BigOperators NNReal ENNReal
open ItoFiltration
variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]

/-- The coupling's difference innovation, stopped at the declared native stop.
The reference integrand is primitive coupling data; it is not an extra run. -/
def comparisonInnovation (E : StateExperiment Ω N n T Λ J)
    (a : CoordinateIndex (Fin N) n T Λ → ℝ)
    (f : J → Lp ℝ 2 (predMeasure E.ground.filtration E.ground.μ E.horizon))
    (τ : Ω → WithTop ℝ≥0) (t : ℝ≥0) (z : Ω) : ℝ :=
  haveI := E.ground.probability
  E.linearNoise a (stopTime (τ z) t) z -
    itoVecCont E.ground.brownian E.horizon f (stopTime (τ z) t) z

/-- The accumulated energy of that difference, with coordinates summed before squaring. -/
def comparisonBracket (E : StateExperiment Ω N n T Λ J)
    (a : CoordinateIndex (Fin N) n T Λ → ℝ)
    (f : J → Lp ℝ 2 (predMeasure E.ground.filtration E.ground.μ E.horizon))
    (τ : Ω → WithTop ℝ≥0) (H : ℝ≥0) (z : Ω) : ℝ≥0∞ :=
  sqIntegral H (fun p j ↦ (stopSet τ).indicator
    (fun q ↦ (∑ c, a c * E.ownLoading q.2 q.1 c j) - f j q) p) z

/-- TX1.10's stopped, state-dependent *difference* bracket bound. The stop and
the reference loading share the original Brownian filtration. The native
integrand is derived by localization of the original experiment. -/
theorem comparison_innovation_tail (E : StateExperiment Ω N n T Λ J)
    (a : CoordinateIndex (Fin N) n T Λ → ℝ)
    (f : J → Lp ℝ 2 (predMeasure E.ground.filtration E.ground.μ E.horizon))
    (τ : Ω → WithTop ℝ≥0) (hτ : IsStoppingTime E.ground.filtration τ)
    {H : ℝ≥0} (hH : H ≤ E.horizon) {b Q : ℝ}
    (hQ : 0 ≤ Q) (hb : 0 ≤ b) (hpos : Q ≠ 0 → 0 < b) :
    E.ground.μ.real {z | (∃ t ≤ H, b < |comparisonInnovation E a f τ t z|) ∧
      comparisonBracket E a f τ H z ≤ ENNReal.ofReal Q} ≤ bracketPrice b Q := by
  have := E.ground.probability
  have hB : BrownianFiltration E.ground.μ E.ground.filtration E.ground.brownian :=
    E.bridge.brownian
  apply E.probability_le_of_levels
  intro k
  let g := fun j ↦ E.levelLinearRow a k j - f j
  let cut := fun j ↦ restrictPred (stopSet τ) (measurableSet_stopSet hτ) (g j)
  have hid : ∀ᵐ z ∂E.ground.μ,
      (E.horizon : WithTop ℝ≥0) ≤ (E.bridge.level k).ownExit z →
      (∀ t ≤ H, comparisonInnovation E a f τ t z =
        itoVecCont E.ground.brownian E.horizon cut t z) ∧
      sqIntegral H (fun p j ↦ cut j p) z = comparisonBracket E a f τ H z := by
    have hcoe (j : J) : ∀ᵐ z ∂E.ground.μ,
        ∀ᵐ s ∂MathFin.ItoIntegralCLM.timeMeasure_T E.horizon,
          cut j (s,z) = (stopSet τ).indicator
            (fun p ↦ E.levelLinearRow a k j p - f j p) (s,z) := by
      apply ae_ae_of_ae_predMeasure
        (P := fun p ↦ cut j p = (stopSet τ).indicator
          (fun p ↦ E.levelLinearRow a k j p - f j p) p)
      · let : MeasurableSpace (ℝ≥0 × Ω) := E.ground.filtration.predictable
        exact (Lp.stronglyMeasurable (cut j)).measurableSet_eq_fun
          (((Lp.stronglyMeasurable (E.levelLinearRow a k j)).sub
            (Lp.stronglyMeasurable (f j))).indicator (measurableSet_stopSet hτ))
      · filter_upwards [coeFn_indicatorCLM (stopSet τ) (measurableSet_stopSet hτ) (g j),
          Lp.coeFn_sub (E.levelLinearRow a k j) (f j)] with p hp hs
        change cut j p = (stopSet τ).indicator (g j) p at hp
        rw [hp]
        by_cases ht : p ∈ stopSet τ
        · rw [Set.indicator_of_mem ht, Set.indicator_of_mem ht]
          exact hs
        · rw [Set.indicator_of_notMem ht, Set.indicator_of_notMem ht]
    filter_upwards [E.levelLinear_ident a k, itoVecCont_sub hB E.horizon
      (E.levelLinearRow a k) f, itoVecCont_stopSet hB E.horizon g hτ,
      ae_all_iff.mpr hcoe] with z hi hsub hstop hc hk
    constructor
    · intro t _
      rw [hstop t]
      change _ = itoVecCont E.ground.brownian E.horizon g (stopTime (τ z) t) z
      calc
        _ = itoVecCont E.ground.brownian E.horizon (E.levelLinearRow a k)
            (stopTime (τ z) t) z -
            itoVecCont E.ground.brownian E.horizon f (stopTime (τ z) t) z := by
          unfold comparisonInnovation
          rw [(hi hk).1]
        _ = _ := hsub (stopTime (τ z) t)
    · apply lintegral_congr_ae
      have hc' := ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc_right hH)
        (ae_all_iff.mpr hc)
      have hl := ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc_right hH) (hi hk).2
      filter_upwards [hc', hl] with s hs hl
      simp only [hs]
      by_cases ht : (s,z) ∈ stopSet τ
      · simp only [Set.indicator_of_mem ht, hl]
      · simp only [Set.indicator_of_notMem ht]
  let bad : Set Ω := {z | (∃ t ≤ H, b <
    |itoVecCont E.ground.brownian E.horizon cut t z|) ∧
    sqIntegral H (fun p j ↦ cut j p) z ≤ ENNReal.ofReal Q}
  have hbad : E.ground.μ.real bad ≤ bracketPrice b Q :=
    ito_bracket_tail hB cut hH hQ hb hpos
  have hinc : {z | (∃ t ≤ H, b < |comparisonInnovation E a f τ t z|) ∧
      comparisonBracket E a f τ H z ≤ ENNReal.ofReal Q} ≤ᵐ[E.ground.μ]
      bad ∪ {z | (E.bridge.level k).ownExit z < E.horizon} := by
    filter_upwards [hid] with z hz hb
    by_cases hk : (E.horizon : WithTop ℝ≥0) ≤ (E.bridge.level k).ownExit z
    · left
      obtain ⟨⟨t,ht,hb⟩,hq⟩ := hb
      exact ⟨⟨t,ht,by rw [← (hz hk).1 t ht]; exact hb⟩, (hz hk).2.symm ▸ hq⟩
    · exact Or.inr (not_le.mp hk)
  exact (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hinc)).trans
    ((measureReal_union_le _ _).trans (add_le_add hbad le_rfl))

/-- One common finite-battery event, with entry/mode failure paid once.
Each cap is on the stopped accumulated difference energy, not its maximum
instantaneous loading. No independence between coordinates is used. -/
theorem comparison_innovation_event (E : StateExperiment Ω N n T Λ J)
    {K : Type*} [Fintype K] (a : K → CoordinateIndex (Fin N) n T Λ → ℝ)
    (f : K → J → Lp ℝ 2 (predMeasure E.ground.filtration E.ground.μ E.horizon))
    (τ : Ω → WithTop ℝ≥0) (hτ : IsStoppingTime E.ground.filtration τ)
    {H : ℝ≥0} (hH : H ≤ E.horizon) (b Q : K → ℝ)
    (hQ : ∀ k, 0 ≤ Q k) (hb : ∀ k, 0 ≤ b k)
    (hpos : ∀ k, Q k ≠ 0 → 0 < b k)
    (cap : Set Ω) (hm : MeasurableSet cap) {epsilon : ℝ}
    (hcap : 1 - epsilon ≤ E.ground.μ.real cap)
    (budget : ∀ z ∈ cap, ∀ k,
      comparisonBracket E (a k) (f k) τ H z ≤ ENNReal.ofReal (Q k)) :
    ∃ good : Set Ω, MeasurableSet good ∧ good ⊆ cap ∧
      (∀ z ∈ good, E.own.data.toPhysicalNoiseData.Good z) ∧
      1 - min 1 (epsilon + ∑ k, bracketPrice (b k) (Q k)) ≤ E.ground.μ.real good ∧
      ∀ z ∈ good, ∀ k, ∀ t ≤ H, |comparisonInnovation E (a k) (f k) τ t z| ≤ b k := by
  have := E.ground.probability
  obtain ⟨good, hgm, hgc, hgp, hmass⟩ := finite_certificate_event E.ground.μ cap hm hcap
    (fun k ↦ {z | (∃ t ≤ H, b k < |comparisonInnovation E (a k) (f k) τ t z|) ∧
      comparisonBracket E (a k) (f k) τ H z ≤ ENNReal.ofReal (Q k)})
    (fun k ↦ bracketPrice (b k) (Q k))
    (fun k ↦ comparison_innovation_tail E (a k) (f k) τ hτ hH (hQ k) (hb k) (hpos k))
    (physicalBrownian_good_ae E.own.data.toPhysicalNoiseData)
  refine ⟨good, hgm, hgc, fun z hz ↦ (hgp z hz).1, hmass, ?_⟩
  intro z hz k t ht
  by_contra hn
  exact (hgp z hz).2 k ⟨⟨t, ht, lt_of_not_ge hn⟩, budget z (hgc hz) k⟩

end
end MindFormal.Transactions
