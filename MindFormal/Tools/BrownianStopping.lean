import MindFormal.Tools.BrownianRestart
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Probability.Process.Stopping
import Mathlib.Probability.Independence.BoundedContinuousFunction
set_option linter.style.header false
set_option linter.unusedSectionVars false

/-!
Countably valued upper approximations to finite stopping times on the ground's filtration,
and conditional integrals of the whole source family at those approximations.
-/

namespace MindFormal.BrownianFiltration
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set Function
open scoped NNReal ENNReal BoundedContinuousFunction

variable {Ω J : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
  {ℱ : Filtration ℝ≥0 mΩ} {B : J → ℝ≥0 → Ω → ℝ}

/-- Rounding a nonnegative time upward to the grid of spacing `1/(n+1)`. -/
def upperIndex (n : ℕ) (t : ℝ≥0) : ℕ := Nat.ceil ((t : ℝ) * (n + 1))

def upperTime (n : ℕ) (t : ℝ≥0) : ℝ≥0 := (upperIndex n t : ℝ≥0) / (n + 1)

theorem upperIndex_le_iff (n k : ℕ) (t : ℝ≥0) :
    upperIndex n t ≤ k ↔ t ≤ (k : ℝ≥0) / (n + 1) := by
  rw [upperIndex, Nat.ceil_le]
  have hp : (0 : ℝ) < n + 1 := by positivity
  rw [← le_div_iff₀ hp]
  exact_mod_cast Iff.rfl

theorem le_upperTime (n : ℕ) (t : ℝ≥0) : t ≤ upperTime n t :=
  (upperIndex_le_iff n (upperIndex n t) t).mp le_rfl

theorem upperTime_le (n : ℕ) (t : ℝ≥0) :
    (upperTime n t : ℝ) ≤ t + 1 / (n + 1) := by
  have hp : (0 : ℝ) < n + 1 := by positivity
  have h := (Nat.ceil_lt_add_one (show (0 : ℝ) ≤ (t : ℝ) * (n + 1) by positivity)).le
  change ((upperIndex n t : ℕ) : ℝ) / ((n : ℝ) + 1) ≤ _
  rw [div_le_iff₀ hp]
  dsimp [upperIndex]
  calc (⌈(t : ℝ) * (n + 1)⌉₊ : ℝ) ≤ (t : ℝ) * (n + 1) + 1 := h
    _ = ((t : ℝ) + 1 / (n + 1)) * (n + 1) := by field_simp

theorem tendsto_upperTime (t : ℝ≥0) : Tendsto (fun n ↦ upperTime n t) atTop (𝓝 t) := by
  apply NNReal.tendsto_coe.mp
  have h : Tendsto (fun n : ℕ ↦ (t : ℝ) + 1 / ((n : ℝ) + 1)) atTop (𝓝 (t : ℝ)) := by
    simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one, add_zero] using
      (tendsto_const_nhds (x := (t : ℝ))).add
        ((tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).comp (tendsto_add_atTop_nat 1))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (fun n ↦ by exact_mod_cast le_upperTime n t) (fun n ↦ upperTime_le n t)

/-- Finite-valued stopping times are measurable as nonnegative real random variables. -/
theorem measurable_finiteTime {τ : Ω → ℝ≥0}
    (hτ : IsStoppingTime ℱ (fun ω ↦ (τ ω : WithTop ℝ≥0))) : Measurable τ := by
  simpa only [WithTop.untopD_coe] using hτ.measurable'.untopD 0

theorem measurable_upperIndex (n : ℕ) {τ : Ω → ℝ≥0}
    (hτ : IsStoppingTime ℱ (fun ω ↦ (τ ω : WithTop ℝ≥0))) :
    Measurable (fun ω ↦ upperIndex n (τ ω)) :=
  ((measurable_finiteTime hτ).subtype_coe.mul_const _).nat_ceil

/-- A stopped event intersected with a grid-time slice is known at the slice's upper endpoint. -/
theorem measurableSet_upperIndex_slice {τ : Ω → ℝ≥0}
    (hτ : IsStoppingTime ℱ (fun ω ↦ (τ ω : WithTop ℝ≥0)))
    {A : Set Ω} (hA : MeasurableSet[hτ.measurableSpace] A) (n k : ℕ) :
    MeasurableSet[ℱ ((k : ℝ≥0) / (n + 1))] (A ∩ {ω | upperIndex n (τ ω) = k}) := by
  have hle (k : ℕ) : MeasurableSet[ℱ ((k : ℝ≥0) / (n + 1))]
      (A ∩ {ω | upperIndex n (τ ω) ≤ k}) := by
    simpa only [upperIndex_le_iff, WithTop.coe_le_coe] using hA.2 ((k : ℝ≥0) / (n + 1))
  cases k with
  | zero => simpa only [Nat.le_zero] using hle 0
  | succ k =>
    have hprev := ℱ.mono (show (k : ℝ≥0) / (n + 1) ≤ ((k + 1 : ℕ) : ℝ≥0) / (n + 1) by gcongr; omega)
      _ (hle k)
    have he : A ∩ {ω | upperIndex n (τ ω) = k + 1} =
        (A ∩ {ω | upperIndex n (τ ω) ≤ k + 1}) \ (A ∩ {ω | upperIndex n (τ ω) ≤ k}) := by
      ext ω
      by_cases hω : ω ∈ A
      · simp only [hω, true_and, mem_inter_iff, mem_ofPred_eq, Set.mem_sdiff]
        omega
      · simp [hω]
    rw [he]
    exact (hle (k + 1)).diff hprev

/-- The whole source family following the rounded stopping time is measurable. -/
theorem measurable_future_upperTime (hB : BrownianFiltration μ ℱ B) {τ : Ω → ℝ≥0}
    (hτ : IsStoppingTime ℱ (fun ω ↦ (τ ω : WithTop ℝ≥0))) (n : ℕ) :
    Measurable (fun ω ↦ future B (upperTime n (τ ω)) ω) := by
  apply Measurable.of_eval
  intro j
  apply Measurable.of_eval
  intro t
  have hm : Measurable (fun z : ℕ × Ω ↦
      B j ((z.1 : ℝ≥0) / (n + 1) + t) z.2 - B j ((z.1 : ℝ≥0) / (n + 1)) z.2) :=
    measurable_from_prod_countable_right (α := ℕ) (β := Ω) fun k ↦ by
      simpa only [Pi.sub_def, Nat.cast_add, Nat.cast_one] using
        (hB.measurable j ((k : ℝ≥0) / (n + 1) + t)).sub
        (hB.measurable j ((k : ℝ≥0) / (n + 1)))
  simpa only [upperTime, future, Nat.cast_add, Nat.cast_one, Function.comp_def, id_eq] using
    hm.comp ((measurable_upperIndex n hτ).prodMk measurable_id)

/-- At any fixed time, a measurable read of all future sources has the original joint law. -/
theorem integral_future_eq_paths [Finite J] [IsProbabilityMeasure μ]
    (hB : BrownianFiltration μ ℱ B) (s : ℝ≥0) {g : (J → ℝ≥0 → ℝ) → ℝ}
    (hg : Measurable g) :
    (∫ ω, g (future B s ω) ∂μ) = ∫ ω, g (fun j t ↦ B j t ω) ∂μ := by
  let := Fintype.ofFinite J
  rw [← integral_map (hB.measurable_future s).aemeasurable hg.aestronglyMeasurable,
    hB.map_future s, ← hB.map_paths,
    integral_map (Measurable.of_eval fun j ↦
      Measurable.of_eval fun t ↦ hB.measurable j t).aemeasurable
      hg.aestronglyMeasurable]

/-- Conditional integration at a rounded finite stopping time, for a bounded measurable
functional of every future source together. No deterministic bound on the stopping time is used. -/
theorem setIntegral_future_upperTime [Finite J] [IsProbabilityMeasure μ]
    (hB : BrownianFiltration μ ℱ B) {τ : Ω → ℝ≥0}
    (hτ : IsStoppingTime ℱ (fun ω ↦ (τ ω : WithTop ℝ≥0)))
    {A : Set Ω} (hA : MeasurableSet[hτ.measurableSpace] A) (n : ℕ)
    {g : (J → ℝ≥0 → ℝ) → ℝ} (hg : Measurable g) {C : ℝ} (hC : ∀ x, ‖g x‖ ≤ C) :
    (∫ ω in A, g (future B (upperTime n (τ ω)) ω) ∂μ) =
      μ.real A * ∫ ω, g (fun j t ↦ B j t ω) ∂μ := by
  let S := fun k ↦ A ∩ {ω | upperIndex n (τ ω) = k}
  let c := ∫ ω, g (fun j t ↦ B j t ω) ∂μ
  have hm (k) : MeasurableSet (S k) := ℱ.le _ _ (measurableSet_upperIndex_slice hτ hA n k)
  have hdis : Pairwise (Disjoint on S) := by
    intro k l hkl
    exact disjoint_left.mpr fun ω h1 h2 ↦ hkl (h1.2.symm.trans h2.2)
  have hcov : (⋃ k, S k) = A := by ext ω; simp [S]
  have hi : Integrable (fun ω ↦ g (future B (upperTime n (τ ω)) ω)) μ :=
    Integrable.of_bound (hg.comp (hB.measurable_future_upperTime hτ n)).aestronglyMeasurable C
      (Eventually.of_forall fun _ ↦ hC _)
  have hslice (k : ℕ) : (∫ ω in S k, g (future B (upperTime n (τ ω)) ω) ∂μ) = ∫ _ in S k, c ∂μ := by
    calc
      _ = ∫ ω in S k, g (future B ((k : ℝ≥0) / (n + 1)) ω) ∂μ := by
        apply setIntegral_congr_fun (hm k)
        intro ω hω
        have hk : upperIndex n (τ ω) = k := hω.2
        change g (future B ((upperIndex n (τ ω) : ℝ≥0) / (n + 1)) ω) = _
        rw [hk]
      _ = _ := by
        rw [Indep.setIntegral_eq_mul (ℱ.le _) (hB.future_indep _).symm
          (hB.measurable_future _).aemeasurable (measurableSet_upperIndex_slice hτ hA n k)
          hg.aestronglyMeasurable,
          hB.integral_future_eq_paths _ hg, integral_const]
        simp only [Measure.restrict_apply_univ, Measure.real, smul_eq_mul, S, c]
  have hc : (∫ _ in A, c ∂μ) = μ.real A * c := by simp
  change _ = μ.real A * c
  rw [← hc, ← hcov, integral_iUnion hm hdis hi.integrableOn,
    integral_iUnion hm hdis (integrable_const c).integrableOn]
  exact tsum_congr hslice

end
end MindFormal.BrownianFiltration
