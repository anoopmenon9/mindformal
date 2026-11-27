import MindFormal.Tools.SparseAgreement.Product
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Measure.Continuity
set_option linter.style.header false

/-! Extended first-hit waiting, counted by its actual survivor indicators.
Never hitting has value infinity, even though that event may be null. -/

namespace MindFormal.SparseAgreement
noncomputable section
open MeasureTheory Filter Set
open scoped BigOperators Topology ENNReal NNReal

def firstSurvivors {Ω Y : Type*} (owner : ℕ → Ω → Y) (target : Y) (m : ℕ) : Set Ω :=
  {ω | ∀ k ≤ m, owner k ω ≠ target}

theorem firstSurvivors_antitone {Ω Y : Type*} (owner : ℕ → Ω → Y) (target : Y) :
    Antitone (firstSurvivors owner target) :=
  fun _ _ h _ hω k hk ↦ hω k (hk.trans h)

theorem firstSurvivors_measurable {Ω Y : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {owner : ℕ → Ω → Y} (ho : ∀ k, Measurable (owner k)) (target : Y) (m : ℕ) :
    MeasurableSet (firstSurvivors owner target m) := by
  convert MeasurableSet.iInter (fun (k : ℕ) ↦ MeasurableSet.iInter fun (_ : k ≤ m) ↦
    (ho k (measurableSet_singleton target)).compl) using 1
  ext ω
  simp [firstSurvivors]

def extendedWait {Ω : Type*} (E : ℕ → Set Ω) (ω : Ω) : ENNReal :=
  ∑' m, (E m).indicator (fun _ ↦ (1 : ENNReal)) ω

theorem extendedWait_le_of_exit {Ω : Type*} {E : ℕ → Set Ω} (hE : Antitone E)
    {ω : Ω} {m : ℕ} (hm : ω ∉ E m) : extendedWait E ω ≤ m := by
  classical
  have he : extendedWait E ω =
      ∑ k ∈ Finset.range m, (E k).indicator (fun _ ↦ (1 : ENNReal)) ω := by
    apply tsum_eq_sum
    intro k hk
    apply indicator_of_notMem
    exact fun hh ↦ hm (hE (Nat.le_of_not_gt (by simpa using hk)) hh)
  rw [he]
  calc
    _ ≤ ∑ _k ∈ Finset.range m, (1 : ENNReal) := by
      apply Finset.sum_le_sum
      intro k _
      by_cases hk : ω ∈ E k <;> simp [hk]
    _ = m := by simp

theorem extendedWait_eq_top_iff {Ω : Type*} {E : ℕ → Set Ω} (hE : Antitone E) (ω : Ω) :
    extendedWait E ω = ⊤ ↔ ∀ m, ω ∈ E m := by
  constructor
  · intro ht m
    by_contra hm
    have hb := extendedWait_le_of_exit hE hm
    rw [ht] at hb
    exact (ENNReal.natCast_ne_top m) (top_unique hb)
  · intro h
    simp only [extendedWait, indicator_of_mem (h _),
      ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero]

theorem extendedWait_eq_first_hit {Ω : Type*} {E : ℕ → Set Ω} {ω : Ω} {m : ℕ}
    (h : ∀ k, ω ∈ E k ↔ k < m) : extendedWait E ω = m := by
  classical
  unfold extendedWait
  rw [tsum_eq_sum (s := Finset.range m) (fun k hk ↦
    indicator_of_notMem (fun he ↦ hk (Finset.mem_range.mpr ((h k).mp he))) _)]
  simp only [Finset.sum_congr rfl (fun k hk ↦ indicator_of_mem
    ((h k).mpr (Finset.mem_range.mp hk)) _), Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, mul_one]

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

omit [IsProbabilityMeasure μ] in
theorem lintegral_extendedWait {E : ℕ → Set Ω} (hE : ∀ m, MeasurableSet (E m)) :
    ∫⁻ ω, extendedWait E ω ∂μ = ∑' m, μ (E m) := by
  simp only [extendedWait]
  rw [lintegral_tsum (fun m ↦ (measurable_const.indicator (hE m)).aemeasurable)]
  apply tsum_congr
  intro m
  rw [lintegral_indicator (hE m)]
  simp

theorem measure_zero_of_real_bounds {S : Set Ω} {f : ℕ → ℝ}
    (hf : Tendsto f atTop (𝓝 0)) (hb : ∀ m, μ.real S ≤ f m) : μ S = 0 := by
  apply (measureReal_eq_zero_iff).mp
  exact le_antisymm (ge_of_tendsto' hf hb) measureReal_nonneg

theorem intersection_zero_of_product_bound {E : ℕ → Set Ω} {p : ℕ → ℝ}
    (hb : ∀ m, μ.real (E m) ≤ survivalProduct p m)
    (hz : Tendsto (survivalProduct p) atTop (𝓝 0)) : μ (⋂ m, E m) = 0 := by
  apply measure_zero_of_real_bounds hz
  intro m
  exact (measureReal_mono (iInter_subset E m)).trans (hb m)

theorem product_zero_iff_intersection_zero {E : ℕ → Set Ω} {p : ℕ → ℝ}
    (hE : ∀ m, MeasurableSet (E m)) (hm : Antitone E)
    (he : ∀ m, μ.real (E m) = survivalProduct p m) :
    Tendsto (survivalProduct p) atTop (𝓝 0) ↔ μ (⋂ m, E m) = 0 := by
  constructor
  · exact fun hz ↦ intersection_zero_of_product_bound (fun m ↦ (he m).le) hz
  · intro hz
    have hc := tendsto_measure_iInter_atTop (fun m ↦ (hE m).nullMeasurableSet) hm
      ⟨0, measure_ne_top μ _⟩
    have hr := (ENNReal.tendsto_toReal (measure_ne_top μ _)).comp hc
    change Tendsto (fun m ↦ μ.real (E m)) atTop (𝓝 ((μ (⋂ m, E m)).toReal)) at hr
    simpa only [he, hz, ENNReal.toReal_zero] using hr

theorem mean_wait_le_geometric {E : ℕ → Set Ω} (hE : ∀ m, MeasurableSet (E m))
    {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1)
    (hb : ∀ m, μ.real (E m) ≤ (1 - p) ^ m) :
    (∫⁻ ω, extendedWait E ω ∂μ) ≤ ENNReal.ofReal (1 / p) := by
  rw [lintegral_extendedWait hE]
  have hr : 0 ≤ 1 - p := sub_nonneg.mpr hp1
  calc
    ∑' m, μ (E m) ≤ ∑' m, ENNReal.ofReal ((1 - p) ^ m) := by
      apply ENNReal.tsum_le_tsum
      intro m
      rw [← ofReal_measureReal]
      exact ENNReal.ofReal_le_ofReal (hb m)
    _ = ∑' m, (ENNReal.ofReal (1 - p)) ^ m := by simp only [ENNReal.ofReal_pow hr]
    _ = ENNReal.ofReal (1 / p) := by
      rw [ENNReal.tsum_geometric, ← ENNReal.ofReal_one,
        ← ENNReal.ofReal_sub 1 hr, sub_sub_cancel, ← ENNReal.ofReal_inv_of_pos hp, one_div]

end
end MindFormal.SparseAgreement
