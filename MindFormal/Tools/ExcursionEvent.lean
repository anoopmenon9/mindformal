import MindFormal.Tools.BrownianMaximal
set_option linter.style.header false

namespace MindFormal
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators

/-- 02.20 RP6--RP7: scalar failure allowance, with zero loading contributing
exactly zero even when its permitted excursion is zero. -/
def excursionFailure (H : ℝ≥0) (G a : ℝ) : ℝ :=
  if G = 0 then 0 else 2 * Real.exp (-a^2 / (2*G^2*H))

/-- 02.20 RP6--RP7: for a supplied Brownian coordinate on a probability
space, H>0, G>=0 and a>=0 with a>0 whenever G>0, the probability of exceeding
the loaded excursion allowance is bounded by excursionFailure. This derives
the event estimate from B2; zero loading and zero allowance have empty failure
event. No completeness or independence between coordinates is needed. -/
theorem brownian_excursion_failure {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B μ) (H : ℝ≥0) (hH : 0 < H)
    (G a : ℝ) (hG : 0 ≤ G) (ha : 0 ≤ a) (hpos : G ≠ 0 → 0 < a) :
    μ.real {z | ∃ t ≤ H, a < |G * B t z|} ≤ excursionFailure H G a := by
  classical
  by_cases hg : G = 0
  · subst G
    simp [excursionFailure, ha.not_gt]
  · have hgg : 0 < G := lt_of_le_of_ne hG (Ne.symm hg)
    have hsub : {z | ∃ t ≤ H, a < |G * B t z|} ≤ᵐ[μ]
        {z | a ≤ pathSupAbs B H G z} := by
      filter_upwards [hB.cont] with z hz
      rintro ⟨t, ht, hat⟩
      exact (continuous_sup_crossing_iff (hz.const_mul G).abs H a).mpr ⟨t, ht, hat.le⟩
    have hb := brownian_maximal_bound hB H hH G a hgg (hpos hg)
    have hm : μ.real {z | ∃ t ≤ H, a < |G * B t z|} ≤
        μ.real {z | a ≤ pathSupAbs B H G z} := by
      simpa only [measureReal_def] using
        ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hsub)
    exact hm.trans (by simpa only [excursionFailure, hg, ite_false] using hb)

/-- 02.20 RP6--RP7: finite-coordinate failure union for supplied Brownian
coordinates on ONE probability space, H>0, nonnegative constant loadings and
levels, and positive levels at nonzero loadings. The complement of the event
that ALL innovations stay within their levels has probability at most the
SUM of the scalar failures, with exact zero contributions at zero loadings.
No coordinate independence is assumed; this theorem supplies the probability
part only, not RP7's still separate stopped box-closure argument. -/
theorem brownian_excursion_union {Ω I : Type*} [MeasurableSpace Ω] [Fintype I]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (B : I → ℝ≥0 → Ω → ℝ)
    (hB : ∀ i, IsBrownianReal (B i) μ) (H : ℝ≥0) (hH : 0 < H)
    (G a : I → ℝ) (hG : ∀ i, 0 ≤ G i) (ha : ∀ i, 0 ≤ a i)
    (hpos : ∀ i, G i ≠ 0 → 0 < a i) :
    μ.real {z | ¬ ∀ i t, t ≤ H → |G i * B i t z| ≤ a i} ≤
      ∑ i, excursionFailure H (G i) (a i) := by
  have he : {z | ¬ ∀ i t, t ≤ H → |G i * B i t z| ≤ a i} =
      ⋃ i, {z | ∃ t ≤ H, a i < |G i * B i t z|} := by
    ext z
    simp only [mem_ofPred_eq, mem_iUnion, not_forall, not_le, exists_prop]
  rw [he]
  exact (measureReal_iUnion_fintype_le _).trans (Finset.sum_le_sum fun i _ ↦
    brownian_excursion_failure (hB i) H hH (G i) (a i) (hG i) (ha i) (hpos i))

/-- 02.20 RP6--RP7: on a zero horizon, any finite supplied Brownian family
with arbitrary constant real loadings and nonnegative excursion levels has
zero probability of an excursion failure, including zero levels. The common
AE zero-start event is the control; no positive horizon or independence is used. -/
theorem brownian_excursion_zero_horizon {Ω I : Type*} [MeasurableSpace Ω] [Finite I]
    {μ : Measure Ω} (B : I → ℝ≥0 → Ω → ℝ) (hB : ∀ i, IsBrownianReal (B i) μ)
    (G a : I → ℝ) (ha : ∀ i, 0 ≤ a i) :
    μ {z | ¬ ∀ i t, t ≤ 0 → |G i * B i t z| ≤ a i} = 0 := by
  apply ae_iff.mp
  filter_upwards [ae_all_iff.mpr (fun i ↦ (hB i).eval_zero_ae_eq_zero)] with z hz
  intro i t ht
  have he : t = 0 := le_antisymm ht bot_le
  simp only [he, hz i, mul_zero, abs_zero]
  exact ha i

end
end MindFormal
