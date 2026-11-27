import MindFormal.Tools.A699Shared.EventBracket
import MindFormal.Tools.GroupsWorld.EnergyBand
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A699Shared
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology ItoFiltration GroupsWorld
open A617Settling
open MathFin.ItoIntegralL2 (timeMeasure)
open scoped NNReal ENNReal

variable {Ω J : Type*} [mΩ : MeasurableSpace Ω] [Finite J]
  {ℱ : Filtration ℝ≥0 mΩ} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {B : J → ℝ≥0 → Ω → ℝ}

theorem rowBand_energy_path {T a b : ℝ≥0} (hab : a ≤ b) (hbT : b ≤ T)
    (Z : Ω → ℝ) (hZ : Measurable[ℱ a] Z) {C : ℝ} (hC : ∀ ω, |Z ω| ≤ C)
    (f : OriginalRow ℱ μ T J) :
    rowEnergyPath (rowBand T hab Z hZ hC f) T =ᵐ[μ]
      fun ω ↦ Z ω ^ 2 * (rowEnergyPath f b ω - rowEnergyPath f a ω) := by
  let g := fun z : ℝ≥0 × Ω ↦ bandWeight a b Z z ^ 2 * rowEnergyDensity f z
  have he := driftPath_congr_pred T (rowEnergyDensity_measurable _)
    (((measurable_bandWeight hab hZ).pow_const 2).mul (rowEnergyDensity_measurable f))
    (rowEnergyDensity_band_ae hab Z hZ hC f)
  filter_upwards [he, rowEnergyPath_increment hab hbT f] with ω heω hi
  change driftPath _ T T ω = _
  rw [heω T]
  change (∫ s in Ioc 0 (min T T), g (s, ω) ∂timeMeasure) = _
  rw [min_self]
  have hg : (fun s ↦ g (s, ω)) =
      (Ioc a b).indicator (fun s ↦ Z ω ^ 2 * rowEnergyDensity f (s, ω)) := by
    funext s
    by_cases hs : s ∈ Ioc a b <;> simp [g, bandWeight, hs]
  have hsub : Ioc a b ⊆ Ioc 0 T :=
    fun _ hs ↦ ⟨bot_le.trans_lt hs.1, hs.2.trans hbT⟩
  rw [hg, setIntegral_indicator measurableSet_Ioc, inter_eq_right.mpr hsub,
    integral_const_mul, hi]

/-- A bounded original row with deterministic energy increment over a
deterministic time band has its centered Gaussian increment distribution
after conditioning on any positive-probability event in the full entering
filtration. The row itself may depend on every original source and state. -/
theorem band_gaussian_conditional (hB : BrownianFiltration μ ℱ B)
    {T a b : ℝ≥0} (hab : a ≤ b) (hbT : b ≤ T)
    (f : OriginalRow ℱ μ T J) (K : ℝ) (hK : 0 ≤ K)
    (hf : ∀ j, ∀ᵐ p ∂predMeasure ℱ μ T, |f j p| ≤ K)
    (Q : ℝ≥0) (hQ : (fun ω ↦ rowEnergyPath f b ω - rowEnergyPath f a ω) =ᵐ[μ]
      fun _ ↦ (Q : ℝ)) {A : Set Ω} (hA : MeasurableSet[ℱ a] A) (hpos : μ A ≠ 0) :
    HasLaw (fun ω ↦ rowCont hB T f b ω - rowCont hB T f a ω)
      (gaussianReal 0 Q) μ[|A] := by
  classical
  let : Fintype J := Fintype.ofFinite J
  let Z := A.indicator (fun _ ↦ (1 : ℝ))
  have hZ : Measurable[ℱ a] Z := measurable_const.indicator hA
  have hC (ω : Ω) : |Z ω| ≤ 1 := by dsimp [Z]; by_cases h : ω ∈ A <;> simp [h]
  let g := rowBand T hab Z hZ hC f
  have hg (j : J) : ∀ᵐ p ∂predMeasure ℱ μ T, |g j p| ≤ K := by
    filter_upwards [coeFn_mulBand T hab Z hZ hC (f j), hf j] with p he hp
    change |mulBand T hab Z hZ hC (f j) p| ≤ K
    rw [he]
    by_cases ht : p.1 ∈ Ioc a b <;> by_cases ha : p.2 ∈ A
    · simpa [bandWeight, ht, Z, ha] using hp
    · simpa [bandWeight, ht, Z, ha] using hK
    · simpa [bandWeight, ht] using hK
    · simpa [bandWeight, ht] using hK
  have hfg : finiteRow T (fun j ↦ g j) = g := by apply Subtype.ext; rfl
  have hm : AEMeasurable (fun ω ↦ rowCont hB T f b ω - rowCont hB T f a ω) μ :=
    (((rowCont_martingale hB T f).stronglyAdapted b).measurable.mono
      (ℱ.le b) le_rfl |>.sub
        (((rowCont_martingale hB T f).stronglyAdapted a).measurable.mono
          (ℱ.le a) le_rfl)).aemeasurable
  refine event_bracket_hasLaw hB T (fun j ↦ g j) K hK hg
    (ℱ.le a A hA) hpos _ hm Q ?_ ?_
  · have hi := rowIntegral_band_ae hB hab hbT Z hZ hC f
    rw [rowIntegral_finite] at hi
    filter_upwards [hi] with ω hω
    change (itoVec hB T (fun j ↦ g j) : Ω → ℝ) ω = _
    rw [hω]
    by_cases ha : ω ∈ A <;> simp [Z, ha]
  · rw [hfg]
    filter_upwards [rowBand_energy_path hab hbT Z hZ hC f, hQ] with ω he hq
    rw [he, hq]
    by_cases ha : ω ∈ A <;> simp [Z, ha]

end
end MindFormal.A699Shared
