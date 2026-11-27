import MindFormal.Tools.A699Shared.ReferenceRace
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A699Shared
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open DeterministicBrownianShift.Joint
open scoped NNReal ENNReal

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {n : ℕ} {B : Fin (n + 1) → ℝ≥0 → Ω → ℝ}

def pathTimes (H : ℝ≥0) (α : ℝ) (i : Fin (n + 1))
    (x : Fin (n + 1) → C(HorizonTime (H : ℝ), ℝ)) : ℝ≥0∞ :=
  compactFirstHit H.coe_nonneg α (x i)

theorem pathTimes_measurable (H : ℝ≥0) (α : ℝ) (i : Fin (n + 1)) :
    Measurable (pathTimes H α i) :=
  (compactFirstHit_measurable H.coe_nonneg α).comp (measurable_pi_apply i)

theorem pathArrival_measurable (H : ℝ≥0) (α : ℝ) :
    MeasurableSet {x : Fin (n + 1) → C(HorizonTime (H : ℝ), ℝ) |
      ∃ i, pathTimes H α i x ≤ H} := by
  simp only [ofPred_exists]
  exact MeasurableSet.iUnion fun i ↦ measurableSet_le (pathTimes_measurable H α i) measurable_const

/-- An equivalent native path law transfers both the equal reference
race mass and its no-finite-tie theorem. Every event error is priced on the
original probability space. No independence of the original activities is
assumed. Native consumers obtain the law from `native_output_change_law`. -/
theorem race_change_bounds (hB : BrownianFiltration μ ℱ B)
    {ν : ℝ≥0} (hν : 0 < ν) {G α : ℝ} (hG : 0 < G) (hα : 0 < α)
    (H : ℝ≥0) (x : Ω → Fin (n + 1) → C(HorizonTime (H : ℝ), ℝ)) (hm : Measurable x)
    (Q : Measure Ω) [IsProbabilityMeasure Q] (hμQ : μ ≪ Q)
    {ε : ℝ} (hp : ∀ S : Set Ω, MeasurableSet S → |Q.real S - μ.real S| ≤ ε)
    (hd : IdentDistrib x (fun ω i ↦ referencePath ν G H (sourcePaths hB H ω i)) Q μ) :
    let τ := fun i ω ↦ pathTimes H α i (x ω)
    let q := μ.real {ω | ∃ i, referenceTimes hB ν G H α i ω ≤ H}
    (∀ i, |μ.real (strictFirst τ i H) - q / (n + 1)| ≤ ε) ∧
    |μ.real {ω | ∃ i, τ i ω ≤ H} - q| ≤ ε ∧
    (∀ᵐ ω ∂μ, ∀ i j, τ i ω ≤ H → τ i ω = τ j ω → i = j) := by
  intro τ q
  have he (S : Set (Fin (n + 1) → C(HorizonTime (H : ℝ), ℝ))) (hS : MeasurableSet S) :
      |μ.real (x ⁻¹' S) - μ.real ((fun ω i ↦ referencePath ν G H
        (sourcePaths hB H ω i)) ⁻¹' S)| ≤ ε := by
    have h := hp (x ⁻¹' S) (hS.preimage hm)
    have heq := congrArg ENNReal.toReal (hd.measure_mem_eq hS)
    change Q.real (x ⁻¹' S) = _ at heq
    rw [heq, abs_sub_comm] at h
    exact h
  refine ⟨?_, he _ (pathArrival_measurable H α), ?_⟩
  · intro i
    have hh := he (strictFirst (pathTimes H α) i H)
      (strictFirst_measurable _ (pathTimes_measurable H α) i H)
    have hs := symmetric_first_mass (referenceTimes hB ν G H α)
      (referenceTimes_measurable hB ν G H α) (referenceTimes_independent hB ν G H α)
      (referenceTimes_identical hB ν G H α) H
      (referenceTimes_atom_null hB hν hG hα H) i
    change |μ.real (strictFirst τ i H) - μ.real
      (strictFirst (referenceTimes hB ν G H α) i H)| ≤ ε at hh
    rw [hs] at hh
    exact hh
  · apply ae_all_iff.mpr
    intro i
    apply ae_all_iff.mpr
    intro j
    by_cases hij : i = j
    · exact Eventually.of_forall fun _ _ _ ↦ hij
    · have hz := independent_finite_tie_null
        (referenceTimes_measurable hB ν G H α i) (referenceTimes_measurable hB ν G H α j)
        ((referenceTimes_independent hB ν G H α).indepFun hij) H
        (referenceTimes_atom_null hB hν hG hα H j)
      let S := {y : Fin (n + 1) → C(HorizonTime (H : ℝ), ℝ) |
        pathTimes H α i y ≤ H ∧ pathTimes H α i y = pathTimes H α j y}
      have hS : MeasurableSet S :=
        (measurableSet_le (pathTimes_measurable H α i) measurable_const).inter
          (measurableSet_eq_fun (pathTimes_measurable H α i) (pathTimes_measurable H α j))
      have hq : Q (x ⁻¹' S) = 0 := (hd.measure_mem_eq hS).trans hz
      have hn0 : μ {ω | τ i ω ≤ H ∧ τ i ω = τ j ω} = 0 := by
        change μ (x ⁻¹' S) = 0
        exact hμQ hq
      have hn : ∀ᵐ ω ∂μ, ¬ (τ i ω ≤ H ∧ τ i ω = τ j ω) :=
        ae_iff.mpr (by simpa only [not_not] using hn0)
      filter_upwards [hn] with ω hω h1 h2
      exact (hω ⟨h1, h2⟩).elim

/-- Two vanishing errors suffice for a full first-label limit: the
short-horizon change-of-measure price and its no-arrival probability.
The latter is allowed to depend on both horizon and the shrinking bar. -/
theorem short_horizon_limit (p : ℝ → ℝ) (q : ℝ≥0 → ℝ → ℝ)
    (e : ℝ≥0 → ℝ) (c : ℝ)
    (he : Tendsto e (𝓝[>] (0 : ℝ≥0)) (𝓝 0))
    (hq : ∀ H > 0, Tendsto (q H) (𝓝[>] (0 : ℝ)) (𝓝 1))
    (hb : ∀ H > 0, ∀ α > 0, |p α - c| ≤ 2 * e H + 2 * (1 - q H α)) :
    Tendsto p (𝓝[>] (0 : ℝ)) (𝓝 c) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hevent := ((tendsto_order.mp he).2 (ε / 8) (by linarith)).and
    self_mem_nhdsWithin
  obtain ⟨H, hHe, hH⟩ := hevent.exists
  have hqevent := (Metric.tendsto_nhds.mp (hq H hH)) (ε / 8) (by positivity)
  filter_upwards [hqevent, self_mem_nhdsWithin] with α hqα hα
  rw [Real.dist_eq] at hqα ⊢
  have hh := (abs_lt.mp hqα).1
  exact (hb H hH α hα).trans_lt (by linarith)

theorem change_price_small_horizon (ν : ℝ≥0) (G : ℝ) (m : ℕ) :
    Tendsto (fun H : ℝ≥0 ↦ Real.sqrt
      (Real.exp ((H : ℝ) * m * ((ν : ℝ) / G) ^ 2) - 1))
      (𝓝[>] (0 : ℝ≥0)) (𝓝 0) := by
  have hc : Continuous (fun H : ℝ≥0 ↦ Real.sqrt
      (Real.exp ((H : ℝ) * m * ((ν : ℝ) / G) ^ 2) - 1)) := by fun_prop
  simpa only [NNReal.coe_zero, zero_mul, Real.exp_zero, sub_self, Real.sqrt_zero] using
    (hc.continuousAt (x := 0)).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Ioi 0))

end
end MindFormal.A699Shared
