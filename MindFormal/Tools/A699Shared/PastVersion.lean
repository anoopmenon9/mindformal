import MindFormal.Tools.BrownianStopping
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
set_option linter.style.header false

namespace MindFormal.A699Shared
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal

def lowerTime (n : ℕ) (t : ℝ≥0) : ℝ≥0 :=
  (Nat.floor ((t : ℝ) * (n + 1)) : ℝ≥0) / (n + 1)

theorem lowerTime_le (n : ℕ) (t : ℝ≥0) : lowerTime n t ≤ t := by
  have hp : (0 : ℝ) < n + 1 := by positivity
  change ((Nat.floor ((t : ℝ) * (n + 1)) : ℝ≥0) / (n + 1)) ≤ t
  apply NNReal.coe_le_coe.mp
  change (⌊(t : ℝ) * (n + 1)⌋₊ : ℝ) / (n + 1) ≤ t
  exact (div_le_iff₀ hp).2 (Nat.floor_le (by positivity))

theorem le_lowerTime_add (n : ℕ) (t : ℝ≥0) :
    (t : ℝ) ≤ lowerTime n t + 1 / (n + 1) := by
  have hp : (0 : ℝ) < n + 1 := by positivity
  have h := (Nat.lt_floor_add_one ((t : ℝ) * (n + 1))).le
  change (t : ℝ) ≤ (⌊(t : ℝ) * (n + 1)⌋₊ : ℝ) / (n + 1) + 1 / (n + 1)
  rw [← add_div, le_div_iff₀ hp]
  exact h

theorem tendsto_lowerTime (t : ℝ≥0) :
    Tendsto (fun n ↦ lowerTime n t) atTop (𝓝 t) := by
  apply NNReal.tendsto_coe.mp
  have h : Tendsto (fun n : ℕ ↦ (t : ℝ) - 1 / ((n : ℝ) + 1)) atTop (𝓝 (t : ℝ)) := by
    simpa only [sub_zero] using
      tendsto_const_nhds.sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le h tendsto_const_nhds
    (fun n ↦ by linarith [le_lowerTime_add n t])
    (fun n ↦ by exact_mod_cast lowerTime_le n t)

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]
  {ℱ : Filtration ℝ≥0 mΩ} {X : ℝ≥0 → Ω → ℝ}

/-- A past grid sample is progressive on the original filtration. The
grid always lies at or before the evaluation time; no completion or
right-continuity of the filtration is used. -/
theorem lowerSample_progressive (ha : StronglyAdapted ℱ X) (n : ℕ) :
    IsStronglyProgressive ℱ (fun t ω ↦ X (lowerTime n t) ω) := by
  intro T
  let : MeasurableSpace Ω := ℱ T
  let Y : ℕ → Ω → ℝ := fun k ω ↦
    if (k : ℝ≥0) / (n + 1) ≤ T then X ((k : ℝ≥0) / (n + 1)) ω else 0
  have hm : @Measurable (ℕ × Ω) ℝ
      (MeasurableSpace.prod inferInstance (ℱ T)) inferInstance (fun z ↦ Y z.1 z.2) := by
    apply measurable_from_prod_countable_right
    intro k
    dsimp [Y]
    split_ifs with hk
    · exact (ha _).measurable.mono (ℱ.mono hk) le_rfl
    · exact measurable_const
  have ht : Measurable (fun z : Iic T × Ω ↦ ((z.1 : ℝ≥0) : ℝ)) :=
    measurable_coe_nnreal_real.comp (measurable_subtype_coe.comp measurable_fst)
  have hindex : @Measurable (Iic T × Ω) ℕ
      (MeasurableSpace.prod inferInstance (ℱ T)) inferInstance
      (fun z ↦ Nat.floor (((z.1 : ℝ≥0) : ℝ) * (n + 1))) :=
    (ht.mul_const _).nat_floor
  have h := hm.comp (hindex.prodMk measurable_snd)
  have he : (fun z : Iic T × Ω ↦ Y (Nat.floor (((z.1 : ℝ≥0) : ℝ) * (n + 1))) z.2) =
      fun z ↦ X (lowerTime n z.1) z.2 := by
    funext z
    change (if lowerTime n z.1 ≤ T then X (lowerTime n z.1) z.2 else 0) = _
    exact ite_eq_left ((lowerTime_le n z.1).trans z.1.property)
  change Measurable (fun z : Iic T × Ω ↦
    Y (Nat.floor (((z.1 : ℝ≥0) : ℝ) * (n + 1))) z.2) at h
  rw [he] at h
  exact h.stronglyMeasurable

/-- A canonical progressive version obtained only from past evaluations.
The total real limsup specifies exceptional samples measurably, without
revealing future path information in an initial sigma algebra. -/
def pastVersion (X : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  limsup (fun n ↦ X (lowerTime n t) ω) atTop

theorem pastVersion_progressive (ha : StronglyAdapted ℱ X) :
    IsStronglyProgressive ℱ (pastVersion X) := by
  intro T
  exact (Measurable.limsup (fun n ↦ (lowerSample_progressive ha n T).measurable)).stronglyMeasurable

omit mΩ in
theorem pastVersion_eq {ω : Ω} (hc : Continuous (fun t ↦ X t ω)) (t : ℝ≥0) :
    pastVersion X t ω = X t ω := by
  exact (hc.continuousAt.tendsto.comp (tendsto_lowerTime t)).limsup_eq

theorem pastVersion_ae {μ : Measure Ω}
    (hc : ∀ᵐ ω ∂μ, Continuous (fun t ↦ X t ω)) :
    ∀ᵐ ω ∂μ, ∀ t, pastVersion X t ω = X t ω := by
  filter_upwards [hc] with ω hω using pastVersion_eq hω

end
end MindFormal.A699Shared
