import MindFormal.Chapters.Ch13.A783TwiceDynkin.FamilyArms
import MindTag
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

/-! **15.7.4–6 on the admitted floor family.** At the entering state the arm coefficients are
`(3/2)(T(J + z) - T(J))`: above the floor (`J = 2`) the balanced coefficient is `-1/224 < 0`;
straddling it (`J = 9/10`) the decrement coefficient is `0` and the increment coefficient
`1/28 > 0`. H01 turns each into the sign of the conditional forecast means for every short
horizon, on a preparation of full probability; no focus or action is ever recorded. -/

namespace MindFormal.A783TwiceDynkin.Family
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter GroupsWorld
open scoped NNReal ENNReal Topology
attribute [local instance] Classical.propDecidable

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} [ℱ.IsRightContinuous] {B : Coord → ℝ≥0 → Ω → ℝ}
  (hB : BrownianFiltration μ ℱ B) (hnull : ∀ s : Set Ω, μ s = 0 → MeasurableSet[ℱ 0] s)
  {e : ℝ} (he : 0 < e)

theorem coef_cross_dec : (setting hB hnull he true).coef 0 start = 0 := by
  rw [coef_start]
  norm_num [armU, armShift, center, max_def]

theorem coef_cross_inc : (setting hB hnull he true).coef 2 start = 1 / 28 := by
  rw [coef_start]
  norm_num [armU, armShift, center, max_def]

theorem coef_above_central :
    (setting hB hnull he false).coef 0 start + (setting hB hnull he false).coef 2 start =
      -1 / 224 := by
  rw [coef_start, coef_start]
  norm_num [armU, armShift, center, max_def]

/-- **H01 on the family's arms at the entering state**, on the full-probability preparation. -/
theorem side_bounds (s : Bool) {ε : ℝ} (hε : 0 < ε) :
    ∃ t₀ : ℝ≥0, 0 < t₀ ∧ ∀ t : ℝ≥0, 0 < t → t ≤ t₀ → ∀ᵐ ω ∂μ, ω ∈ prep hB hnull he → ∀ i,
      |(setting hB hnull he s).mean i t ω - ((setting hB hnull he s).common t start +
        (t : ℝ) ^ 2 / 2 * (setting hB hnull he s).coef i start)| ≤ ε * (t : ℝ) ^ 2 := by
  obtain ⟨t₀, ht₀, hb⟩ := (setting hB hnull he s).all_arms hnull hε
  refine ⟨t₀, ht₀, fun t ht htt ↦ ?_⟩
  filter_upwards [hb t ht htt] with ω hω hωP i
  have hP : ω ∈ ((setting hB hnull he s).Q 1).P := by
    rw [show ((setting hB hnull he s).Q 1).P = prep hB hnull he from protocol_P hB hnull he s 1]
    exact hωP
  have hx : (arm hB hnull he s 1).observed.path () 0 ω = start := hωP s 1
  have := hω hP i
  rwa [show ((fun i ↦ arm hB hnull he s i) 1).observed.path () 0 ω = start from hx] at this

/-- The family's action records are empty in every arm, at every horizon, on every path. -/
theorem action_empty (s : Bool) (i : Fin 3) (H : ℝ≥0) (ω : Ω) (k : ℕ) :
    ((arm hB hnull he s i).observed.records H ω () false).val.val k = emptyActionSlot (Fin 2) :=
  record_empty () false (fun x k ↦ guards_neg e false x k) H ω k


end
end MindFormal.A783TwiceDynkin.Family

namespace MindFormal.A783TwiceDynkin
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter GroupsWorld Family
open scoped NNReal ENNReal Topology
attribute [local instance] Classical.propDecidable

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} [ℱ.IsRightContinuous] {B : Family.Coord → ℝ≥0 → Ω → ℝ}
  (hB : BrownianFiltration μ ℱ B) (hnull : ∀ s : Set Ω, μ s = 0 → MeasurableSet[ℱ 0] s)
  {e : ℝ} (he : 0 < e)

/-- 15.7.4; L783 H01. P: any ground (finitely many original Brownian sources indexed by the
mind's coordinates, right-continuous filtration, null events known at zero) and any noise size
`e > 0`; the proof's own admitted reflected family on EQUATIONS' mind — receiver on a nonprimary
channel, one additional primary content live on its port with zero delivered input and
self-weight `-1` in the shared pool, `D = u + q`, `ψ = [·]₊`, zero residue, `c(r) = r`, scalar
identity response, constant gain, `0 < β = 1/2 < 1`, positive rates, constant positive independent
activity noise with reflection at zero and constant nonzero link and value noise, constant reads
below the positive focus and action bars, an initially zero receiver row and positive entering
activities, traces and projected values — its complete native experiments for the receiver's
input `u⁰ - h, u⁰, u⁰ + h` (`h = 1/5`) at the above-floor center `u⁰ = 2` and the floor-straddling
center `u⁰ = 9/10` (`J_* = 1`), sharing the functions, the entering state and the noise. H: none
beyond the ground. C: the shared preparation has probability one; for every short horizon,
almost surely on it, the conditional forecast means given the start satisfy
`(E₋ + E₊)/2 < E₀` at the above-floor center and `E₀ < (E₋ + E₊)/2` at the floor-straddling center:
the activity floor reverses the balanced forecast contrast. The admission, the native runs, the
local domain (every activity and trace positive on the region) and both signed means are derived.
Supplied steps: none. -/
@[clause "15.7" 4]
theorem result_15_7_4_L783 :
    μ (prep hB hnull he) = 1 ∧
    (∃ t₀ : ℝ≥0, 0 < t₀ ∧ ∀ t : ℝ≥0, 0 < t → t ≤ t₀ → ∀ᵐ ω ∂μ, ω ∈ prep hB hnull he →
      ((setting hB hnull he false).mean 0 t ω + (setting hB hnull he false).mean 2 t ω) / 2 <
        (setting hB hnull he false).mean 1 t ω) ∧
    (∃ t₀ : ℝ≥0, 0 < t₀ ∧ ∀ t : ℝ≥0, 0 < t → t ≤ t₀ → ∀ᵐ ω ∂μ, ω ∈ prep hB hnull he →
      (setting hB hnull he true).mean 1 t ω <
        ((setting hB hnull he true).mean 0 t ω + (setting hB hnull he true).mean 2 t ω) / 2) := by
  refine ⟨prep_full hB hnull he, ?_, ?_⟩
  · obtain ⟨t₀, ht₀, hb⟩ := side_bounds hB hnull he false (ε := 1 / 4000) (by norm_num)
    refine ⟨t₀, ht₀, fun t ht htt ↦ ?_⟩
    filter_upwards [hb t ht htt] with ω hω hωP
    have hc := coef_above_central hB hnull he
    have h1 := (setting hB hnull he false).coef_one start
    obtain ⟨a0, a0'⟩ := abs_le.mp (hω hωP 0)
    obtain ⟨a1, a1'⟩ := abs_le.mp (hω hωP 1)
    obtain ⟨a2, a2'⟩ := abs_le.mp (hω hωP 2)
    rw [h1, mul_zero, add_zero] at a1 a1'
    have ht2 : 0 < (t : ℝ) ^ 2 := by positivity
    nlinarith
  · obtain ⟨t₀, ht₀, hb⟩ := side_bounds hB hnull he true (ε := 1 / 4000) (by norm_num)
    refine ⟨t₀, ht₀, fun t ht htt ↦ ?_⟩
    filter_upwards [hb t ht htt] with ω hω hωP
    have h0 := coef_cross_dec hB hnull he
    have h2 := coef_cross_inc hB hnull he
    have h1 := (setting hB hnull he true).coef_one start
    obtain ⟨a0, a0'⟩ := abs_le.mp (hω hωP 0)
    obtain ⟨a1, a1'⟩ := abs_le.mp (hω hωP 1)
    obtain ⟨a2, a2'⟩ := abs_le.mp (hω hωP 2)
    rw [h1, mul_zero, add_zero] at a1 a1'
    rw [h0, mul_zero, add_zero] at a0 a0'
    rw [h2] at a2 a2'
    have ht2 : 0 < (t : ℝ) ^ 2 := by positivity
    nlinarith

/-- 15.7.5; L783 H01. P: as 15.7.4, the floor-straddling center. H: none beyond the ground.
C: the preparation has probability one, and for every short horizon, almost surely on it, the
decrement response of the conditional forecast means is strictly below the increment response,
`E₀ - E₋ < E₊ - E₀`: the floor counterexample prevents universal decrement dominance. Derived
from H01's actual means on the admitted family (decrement coefficient `0`, increment `1/28`).
Supplied steps: none. -/
@[clause "15.7" 5]
theorem result_15_7_5_L783 :
    μ (prep hB hnull he) = 1 ∧
    ∃ t₀ : ℝ≥0, 0 < t₀ ∧ ∀ t : ℝ≥0, 0 < t → t ≤ t₀ → ∀ᵐ ω ∂μ, ω ∈ prep hB hnull he →
      (setting hB hnull he true).mean 1 t ω - (setting hB hnull he true).mean 0 t ω <
        (setting hB hnull he true).mean 2 t ω - (setting hB hnull he true).mean 1 t ω := by
  refine ⟨prep_full hB hnull he, ?_⟩
  obtain ⟨t₀, ht₀, hb⟩ := side_bounds hB hnull he true (ε := 1 / 4000) (by norm_num)
  refine ⟨t₀, ht₀, fun t ht htt ↦ ?_⟩
  filter_upwards [hb t ht htt] with ω hω hωP
  have h0 := coef_cross_dec hB hnull he
  have h2 := coef_cross_inc hB hnull he
  have h1 := (setting hB hnull he true).coef_one start
  obtain ⟨a0, a0'⟩ := abs_le.mp (hω hωP 0)
  obtain ⟨a1, a1'⟩ := abs_le.mp (hω hωP 1)
  obtain ⟨a2, a2'⟩ := abs_le.mp (hω hωP 2)
  rw [h1, mul_zero, add_zero] at a1 a1'
  rw [h0, mul_zero, add_zero] at a0 a0'
  rw [h2] at a2 a2'
  have ht2 : 0 < (t : ℝ) ^ 2 := by positivity
  nlinarith

/-- 15.7.6; L783 H01. P: as 15.7.4, the floor-straddling center. H: none beyond the ground.
C: the preparation has probability one; for every short horizon, almost surely on it, the
internal forecast contrast is nonzero, `(E₋ + E₊)/2 ≠ E₀` for the conditional means given the
start; and yet in every arm, at every horizon, the native action record is exactly empty on every
path, so its law is the same in every arm: the internal contrast does not imply a changed native
action distribution. Both native races run their searches; the constant reads below the positive
bars give the guard margins. Supplied steps: none. -/
@[clause "15.7" 6]
theorem result_15_7_6_L783 :
    μ (prep hB hnull he) = 1 ∧
    (∃ t₀ : ℝ≥0, 0 < t₀ ∧ ∀ t : ℝ≥0, 0 < t → t ≤ t₀ → ∀ᵐ ω ∂μ, ω ∈ prep hB hnull he →
      ((setting hB hnull he true).mean 0 t ω + (setting hB hnull he true).mean 2 t ω) / 2 ≠
        (setting hB hnull he true).mean 1 t ω) ∧
    (∀ (H : ℝ≥0) (i : Fin 3) (ω : Ω) (k : ℕ),
      ((arm hB hnull he true i).observed.records H ω () false).val.val k =
        emptyActionSlot (Fin 2)) ∧
    ∀ (H : ℝ≥0) (i : Fin 3),
      Measure.map (fun ω ↦ ((arm hB hnull he true i).observed.records H ω () false).val) μ =
        Measure.map (fun ω ↦ ((arm hB hnull he true 1).observed.records H ω () false).val) μ := by
  obtain ⟨-, -, hcross⟩ := result_15_7_4_L783 hB hnull he
  refine ⟨prep_full hB hnull he, ?_, fun H i ω k ↦ action_empty hB hnull he true i H ω k,
    fun H i ↦ ?_⟩
  · obtain ⟨t₀, ht₀, hb⟩ := hcross
    exact ⟨t₀, ht₀, fun t ht htt ↦ (hb t ht htt).mono fun ω h hω ↦ (h hω).ne'⟩
  · have heq : (fun ω ↦ ((arm hB hnull he true i).observed.records H ω () false).val) =
        fun ω ↦ ((arm hB hnull he true 1).observed.records H ω () false).val := by
      funext ω
      exact Subtype.ext (funext fun k ↦ (action_empty hB hnull he true i H ω k).trans
        (action_empty hB hnull he true 1 H ω k).symm)
    rw [heq]

end
end MindFormal.A783TwiceDynkin
