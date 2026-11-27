import MindFormal.Run.CountableScopeRepair.History
import MindFormal.Tools.SequentialEvents
import MindFormal.Tools.StoppedNeighbourhood
set_option linter.style.header false
set_option linter.style.longLine false

namespace MindFormal.CountableScopeRepair
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology BigOperators
open ItoFiltration GroupsWorld

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Countable J]

theorem ae_time_of_pred {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℝ≥0 mΩ} {H : ℝ≥0} {P : ℝ≥0 × Ω → Prop}
    (h : ∀ᵐ z ∂predMeasure ℱ μ H, P z) :
    ∀ᵐ ω ∂μ, ∀ᵐ t ∂MathFin.ItoIntegralL2.timeMeasure.restrict (Ioc 0 H), P (t, ω) := by
  have hp : ∀ᵐ z ∂(MathFin.ItoIntegralCLM.timeMeasure_T H).prod μ, P z :=
    ae_of_ae_trim ℱ.predictable_le_prod h
  exact Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae hp)

def linearNoise (E : NativeHistory Ω N n T Λ J)
    (a : CoordinateIndex (Fin N) n T Λ → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  ∑ c, a c * (E.supportHistory ω).driver t c

def innovation (E : NativeHistory Ω N n T Λ J)
    (a : CoordinateIndex (Fin N) n T Λ → ℝ) (H : ℝ≥0)
    (r : OriginalRow E.ground.filtration E.ground.μ H J)
    (τ : Ω → WithTop ℝ≥0) (t : ℝ≥0) (ω : Ω) : ℝ :=
  have := E.ground.probability
  linearNoise E a (stopTime (τ ω) t) ω - rowCont E.brownian H r (stopTime (τ ω) t) ω

def innovationBracket (E : NativeHistory Ω N n T Λ J)
    (a : CoordinateIndex (Fin N) n T Λ → ℝ) (H : ℝ≥0)
    (r : OriginalRow E.ground.filtration E.ground.μ H J)
    (τ : Ω → WithTop ℝ≥0) (ω : Ω) : ℝ≥0∞ :=
  ∫⁻ t in Ioc 0 H, ∑' j, ‖(stopSet τ).indicator
    (fun z ↦ (∑ c, a c * E.ownLoading z.2 z.1 c j) - r j z) (t, ω)‖ₑ ^ 2
      ∂MathFin.ItoIntegralL2.timeMeasure

/-- A bounded price passes through exhausting original localizations. -/
theorem price_of_eventual {μ : Measure Ω} [IsProbabilityMeasure μ]
    (A : Set Ω) (An : ℕ → Set Ω) {p : ℝ} (hp : ∀ k, μ.real (An k) ≤ p)
    (h : ∀ᵐ ω ∂μ, ω ∈ A → ∃ K, ∀ k ≥ K, ω ∈ An k) : μ.real A ≤ p := by
  have hp0 : 0 ≤ p := measureReal_nonneg.trans (hp 0)
  have hn : ∀ k, μ (An k) ≤ ENNReal.ofReal p := by
    intro k
    rw [← ENNReal.ofReal_toReal (measure_ne_top μ (An k))]
    exact ENNReal.ofReal_le_ofReal (hp k)
  have hm : Monotone fun K : ℕ ↦ ⋂ k ≥ K, An k := fun K L hKL ↦
    biInter_subset_biInter_left fun k hk ↦ hKL.trans hk
  have hs : A ≤ᵐ[μ] ⋃ K : ℕ, ⋂ k ≥ K, An k := by
    filter_upwards [h] with ω hω ha
    obtain ⟨K, hK⟩ := hω ha
    exact mem_iUnion.mpr ⟨K, mem_iInter₂.mpr hK⟩
  have hb : μ A ≤ ENNReal.ofReal p := calc
    μ A ≤ μ (⋃ K : ℕ, ⋂ k ≥ K, An k) := measure_mono_ae hs
    _ = ⨆ K : ℕ, μ (⋂ k ≥ K, An k) := hm.directed_le.measure_iUnion
    _ ≤ _ := iSup_le fun K ↦ (measure_mono (biInter_subset_of_mem (le_refl K))).trans (hn K)
  simpa only [measureReal_def, ENNReal.toReal_ofReal hp0] using
    ENNReal.toReal_mono ENNReal.ofReal_ne_top hb

/-- The actual stopped innovation and its complete source energy on each
original localization that covers the horizon. -/
theorem native_innovation_local_identity (E : NativeHistory Ω N n T Λ J)
    (a : CoordinateIndex (Fin N) n T Λ → ℝ) (H : ℝ≥0)
    (r : OriginalRow E.ground.filtration E.ground.μ H J)
    (τ : Ω → WithTop ℝ≥0) (hτ : IsStoppingTime E.ground.filtration τ) (k : ℕ) :
    letI := E.ground.probability
    let cut := restrictRow H (stopSet τ) (measurableSet_stopSet hτ)
      (projectedRow H a (E.localRow H k) - r)
    ∀ᵐ ω ∂E.ground.μ, E.localTime H k ω = H →
      (∀ t ≤ H, innovation E a H r τ t ω = rowCont E.brownian H cut t ω) ∧
        sourceEnergy H cut ω = innovationBracket E a H r τ ω := by
  have := E.ground.probability
  let g := fun k ↦ projectedRow H a (E.localRow H k) - r
  let cut := fun k ↦ restrictRow H (stopSet τ) (measurableSet_stopSet hτ) (g k)
  have hc : ∀ᵐ z ∂predMeasure E.ground.filtration E.ground.μ H, ∀ j,
      cut k j z = (stopSet τ).indicator
        (fun z ↦ (∑ c, a c * E.localRow H k c j z) - r j z) z := by
    filter_upwards [projectedRow_coe H a (E.localRow H k),
      ae_all_iff.mpr fun j ↦ coeFn_indicatorCLM (stopSet τ) (measurableSet_stopSet hτ) (g k j),
      ae_all_iff.mpr fun j ↦ Lp.coeFn_sub (projectedRow H a (E.localRow H k) j) (r j)]
      with z hz hi hd j
    change restrictPred (stopSet τ) (measurableSet_stopSet hτ) (g k j) z = _
    rw [hi j]
    by_cases hm : z ∈ stopSet τ
    · rw [indicator_of_mem hm, indicator_of_mem hm]
      exact (hd j).trans (congrArg (· - r j z) (hz j))
    · rw [indicator_of_notMem hm, indicator_of_notMem hm]
  filter_upwards [E.driver_native H k, rowCont_projected E.brownian H a (E.localRow H k),
    rowCont_sub E.brownian H (projectedRow H a (E.localRow H k)) r,
    rowCont_stopSet E.brownian H (g k) hτ, ae_time_of_pred hc,
    ae_time_of_pred (E.localRow_native H k)] with ω hd hp hsub hstop hc hn hsurv
  constructor
  · intro t ht
    rw [hstop t]
    change _ = rowCont E.brownian H (g k) (stopTime (τ ω) t) ω
    change _ = rowCont E.brownian H (projectedRow H a (E.localRow H k) - r)
      (stopTime (τ ω) t) ω
    rw [← hsub _, hp _]
    unfold innovation linearNoise
    apply congrArg (fun x : ℝ ↦ x - rowCont E.brownian H r (stopTime (τ ω) t) ω)
    apply Finset.sum_congr rfl
    intro c _
    have hsH := (stopTime_le (τ ω) t).trans ht
    have hi := hd (stopTime (τ ω) t) hsH c
    rw [hsurv, min_eq_left hsH] at hi
    rw [hi]
  · apply lintegral_congr_ae
    filter_upwards [hc, hn, ae_restrict_mem measurableSet_Ioc] with t hc hn ht
    apply tsum_congr
    intro j
    rw [hc j]
    congr 2
    by_cases hm : (t, ω) ∈ stopSet τ
    · rw [indicator_of_mem hm, indicator_of_mem hm]
      congr 1
      apply Finset.sum_congr rfl
      intro c _
      rw [hn c j, hsurv, ite_eq_left ht.2]
      rfl
    · rw [indicator_of_notMem hm, indicator_of_notMem hm]

/-- Stopped combined-loading tail on the original native filtration. The
complete coordinate projection is formed before taking any source square. -/
theorem native_innovation_tail (E : NativeHistory Ω N n T Λ J)
    (a : CoordinateIndex (Fin N) n T Λ → ℝ) (H : ℝ≥0)
    (r : OriginalRow E.ground.filtration E.ground.μ H J)
    (τ : Ω → WithTop ℝ≥0) (hτ : IsStoppingTime E.ground.filtration τ)
    {b V : ℝ} (hV : 0 ≤ V) (hb : 0 ≤ b) (hpos : V ≠ 0 → 0 < b) :
    E.ground.μ.real {ω | (∃ t ≤ H, b < |innovation E a H r τ t ω|) ∧
      innovationBracket E a H r τ ω ≤ ENNReal.ofReal V} ≤ rowPrice b V := by
  have := E.ground.probability
  let g := fun k ↦ projectedRow H a (E.localRow H k) - r
  let cut := fun k ↦ restrictRow H (stopSet τ) (measurableSet_stopSet hτ) (g k)
  let A := {ω | (∃ t ≤ H, b < |innovation E a H r τ t ω|) ∧
    innovationBracket E a H r τ ω ≤ ENNReal.ofReal V}
  let An := fun k ↦ {ω | (∃ t ≤ H, b < |rowCont E.brownian H (cut k) t ω|) ∧
    sourceEnergy H (cut k) ω ≤ ENNReal.ofReal V}
  apply price_of_eventual A An (fun k ↦ row_bracket_tail E.brownian H (cut k) hV hb hpos)
  have ident := native_innovation_local_identity E a H r τ hτ
  filter_upwards [E.localTime_exhausts H, ae_all_iff.mpr ident] with ω he hi hA
  obtain ⟨K, hK⟩ := he
  refine ⟨K, fun k hk ↦ ?_⟩
  obtain ⟨hp, hq⟩ := hi k (hK k hk)
  obtain ⟨⟨t, ht, hbig⟩, hV⟩ := hA
  exact ⟨⟨t, ht, by rwa [← hp t ht]⟩, by rwa [hq]⟩

end
end MindFormal.CountableScopeRepair
