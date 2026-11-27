import MindFormal.Tools.A617Settling.ConeDrift
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A699Shared
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology A617Settling
open scoped NNReal ENNReal

def orthantMargin (J : Type*) : Set (J → ℝ) := {z | ∀ j, 1 < z j}

theorem measurableSet_orthantMargin (J : Type*) [Finite J] :
    MeasurableSet (orthantMargin J) := by
  have he : orthantMargin J = ⋂ j, {z : J → ℝ | 1 < z j} := by
    ext z
    simp only [orthantMargin, mem_ofPred_eq, mem_iInter]
  rw [he]
  exact MeasurableSet.iInter fun j ↦ measurableSet_lt measurable_const (measurable_pi_apply j)

variable {Ω J : Type*} [mΩ : MeasurableSpace Ω] [Finite J]
  {ℱ : Filtration ℝ≥0 mΩ} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {B : J → ℝ≥0 → Ω → ℝ}

omit [IsProbabilityMeasure μ] in
theorem orthantMargin_mass (hB : BrownianFiltration μ ℱ B) :
    0 < μ {ω | (fun j ↦ B j 1 ω) ∈ orthantMargin J} := by
  have hp := BrownianTube.joint_brownian_translatedTube hB.brownian hB.joint_independent
    (fun _ t ↦ 4 * (t : ℝ)) (fun _ ↦ by fun_prop) (fun _ ↦ by simp)
    1 (fun _ ↦ (1 / 4 : ℝ)) (fun _ ↦ by norm_num)
  apply hp.trans_le (measure_mono ?_)
  intro ω hω j
  have hh := (abs_lt.mp (hω j 1 le_rfl)).1
  norm_num only [NNReal.coe_one, mul_one] at hh
  linarith

def orthantRecurrence (J : Type*) : Set (J → ℝ≥0 → ℝ) :=
  tailEvent (fun n b j ↦ (Real.sqrt (shrinkingTimes n))⁻¹ * b j (shrinkingTimes n))
    (orthantMargin J)

theorem measurableSet_orthantRecurrence : MeasurableSet (orthantRecurrence J) := by
  apply measurableSet_tailEvent _ _ 0 (fun n _ ↦ ?_) (measurableSet_orthantMargin J)
  exact Measurable.of_eval fun j ↦ measurable_const.mul
    ((measurable_pi_apply _).comp (measurable_pi_apply j))

theorem source_orthant_recurrence (hB : BrownianFiltration μ ℱ B) :
    ∀ᵐ ω ∂μ, (fun j t ↦ B j t ω) ∈ orthantRecurrence J := by
  have hrec := source_transformed_near_zero_recurrence hB shrinkingTimes shrinkingTimes_tendsto
    shrinkingTimes_antitone (fun n z j ↦ (Real.sqrt (shrinkingTimes n))⁻¹ * z j)
    (fun _ ↦ Measurable.of_eval fun j ↦ measurable_const.mul (measurable_pi_apply j))
    _ (measurableSet_orthantMargin J) _ (orthantMargin_mass hB)
    (fun n ↦ ((scaled_endpoint_law hB (shrinkingTimes_pos n).ne').measure_mem_eq
      (measurableSet_orthantMargin J)).ge)
  simpa only [orthantRecurrence, tailEvent, mem_iInter, mem_iUnion, mem_preimage] using hrec

theorem stopping_orthant_recurrence (hB : BrownianFiltration μ ℱ B) {τ : Ω → ℝ≥0}
    (hτ : IsStoppingTime ℱ (fun ω ↦ (τ ω : WithTop ℝ≥0))) :
    ∀ᵐ ω ∂μ, BrownianFiltration.futureAt B τ ω ∈ orthantRecurrence J := by
  have hid : IdentDistrib (BrownianFiltration.futureAt B τ)
      (fun ω j t ↦ B j t ω) μ μ :=
    ⟨hB.aemeasurable_futureAt hτ,
      (Measurable.of_eval fun j ↦ Measurable.of_eval fun t ↦ hB.measurable j t).aemeasurable,
      hB.map_futureAt_eq_paths hτ⟩
  exact hid.symm.ae_mem_snd measurableSet_orthantRecurrence (source_orthant_recurrence hB)

theorem orthantRecurrence_dominates (b : J → ℝ≥0 → ℝ) (hb : b ∈ orthantRecurrence J)
    (ε K : J → ℝ) (hε : ∀ j, 0 < ε j) (δ : ℝ≥0) (hδ : 0 < δ) :
    ∃ t : ℝ≥0, 0 < t ∧ t < δ ∧ ∀ j, K j * (t : ℝ) < ε j * b j t := by
  have hs : Tendsto (fun n ↦ Real.sqrt (shrinkingTimes n)) atTop (𝓝 (0 : ℝ)) := by
    simpa only [Real.sqrt_zero, NNReal.coe_zero, Function.comp_def] using
      Real.continuous_sqrt.continuousAt.tendsto.comp
        (NNReal.tendsto_coe.mpr shrinkingTimes_tendsto)
  have he : ∀ᶠ n in atTop, ∀ j, K j * Real.sqrt (shrinkingTimes n) < ε j :=
    eventually_all.mpr fun j ↦ (tendsto_const_nhds.mul hs).eventually
      (gt_mem_nhds (by simpa only [mul_zero] using hε j))
  have hd := shrinkingTimes_tendsto.eventually (gt_mem_nhds hδ)
  obtain ⟨N, hN⟩ := eventually_atTop.mp (he.and hd)
  have hb' : ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧
      (fun j ↦ (Real.sqrt (shrinkingTimes n))⁻¹ * b j (shrinkingTimes n)) ∈ orthantMargin J := by
    simp only [orthantRecurrence, tailEvent, mem_iInter, mem_iUnion, mem_preimage] at hb
    intro N
    obtain ⟨n, hn, hc⟩ := hb N
    exact ⟨n, hn, hc⟩
  obtain ⟨n, hn, hc⟩ := hb' N
  have ht : (0 : ℝ) < shrinkingTimes n := by exact_mod_cast shrinkingTimes_pos n
  have hsp : 0 < Real.sqrt (shrinkingTimes n) := Real.sqrt_pos.mpr ht
  refine ⟨shrinkingTimes n, shrinkingTimes_pos n, (hN n hn).2, fun j ↦ ?_⟩
  have hm := mul_lt_mul_of_pos_right ((hN n hn).1 j) hsp
  have hsquare := Real.sq_sqrt (shrinkingTimes n).coe_nonneg
  rw [mul_assoc, ← pow_two, hsquare] at hm
  have hraw : Real.sqrt (shrinkingTimes n) < b j (shrinkingTimes n) := by
    have hh : 1 < b j (shrinkingTimes n) / Real.sqrt (shrinkingTimes n) := by
      simpa only [div_eq_mul_inv, mul_comm] using hc j
    simpa only [one_mul] using (lt_div_iff₀ hsp).mp hh
  nlinarith [mul_lt_mul_of_pos_left hraw (hε j)]

/-- Independent nondegenerate Brownian coordinates enter the adjacent
open orthant arbitrarily soon after any finite stopping time, despite
arbitrary finite coordinatewise linear drift bounds. The source germ and
stopped future law prove this; immediate entrance is not a premise. -/
theorem stopping_orthant_dominates (hB : BrownianFiltration μ ℱ B) {τ : Ω → ℝ≥0}
    (hτ : IsStoppingTime ℱ (fun ω ↦ (τ ω : WithTop ℝ≥0))) :
    ∀ᵐ ω ∂μ, ∀ ε K : J → ℝ, (∀ j, 0 < ε j) → ∀ δ : ℝ≥0, 0 < δ →
      ∃ t : ℝ≥0, 0 < t ∧ t < δ ∧ ∀ j,
        K j * (t : ℝ) < ε j * (B j (τ ω + t) ω - B j (τ ω) ω) := by
  filter_upwards [stopping_orthant_recurrence hB hτ] with ω hω ε K hε δ hδ
  exact orthantRecurrence_dominates _ hω ε K hε δ hδ

end
end MindFormal.A699Shared
