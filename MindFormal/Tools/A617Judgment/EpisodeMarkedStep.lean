import MindFormal.Tools.A617Judgment.EpisodeGridSample
import Mathlib.MeasureTheory.Integral.DominatedConvergence
set_option linter.style.header false

/-! Measurable finite-bin marked integrands, their finite-measure integrals
and their uniform bound. -/
namespace MindFormal.A617Judgment.Episodes.Clock
noncomputable section
open MeasureTheory Filter Set Finset
open scoped Topology BigOperators

theorem bin_subset_window {H : ℝ} (hH : 0 < H) {n : ℕ} (hn : 0 < n)
    (i : Fin n) : bin H n i ⊆ Ioc 0 H := by
  have hh : Ioc (Euler.partition H n i.castSucc) (Euler.partition H n i.succ) ⊆ Ioc 0 H :=
    fun t ht ↦ ⟨(Euler.partition_nonneg hH hn i.castSucc).trans_lt ht.1,
      ht.2.trans (Euler.partition_le hH hn i.succ)⟩
  simpa only [bin,Euler.partition,Fin.val_castSucc,Fin.val_succ,Nat.cast_add,Nat.cast_one] using hh

theorem timeStep_eq_zero (f : ℝ → ℝ) {H t : ℝ} (hH : 0 < H)
    {n : ℕ} (hn : 0 < n) (ht : t ∉ Ioc 0 H) : timeStep f H n t = 0 := by
  apply Finset.sum_eq_zero
  intro i _
  apply Set.indicator_of_notMem
  intro hi
  exact ht (bin_subset_window hH hn i hi)

theorem timeStep_bound (f : ℝ → ℝ) {H b : ℝ} (hH : 0 < H)
    {n : ℕ} (hn : 0 < n) (hb : 0 ≤ b) (hf : ∀ t, |f t| ≤ b) (t : ℝ) :
    |timeStep f H n t| ≤ b := by
  by_cases ht : t ∈ Ioc 0 H
  · rw [timeStep_eq_sample f hH hn ht]
    exact hf _
  · rw [timeStep_eq_zero f hH hn ht,abs_zero]
    exact hb

variable {M : Type*} [Fintype M]

def markedStep (ψ : M → ℝ → ℝ) (H : ℝ) (n : ℕ) (z : ℝ × M) : ℝ :=
  ∑ m, ∑ i : Fin n, (bin H n i ×ˢ {m}).indicator
    (fun _ ↦ ψ m (Euler.partition H n i.castSucc)) z

theorem markedStep_eq_timeStep (ψ : M → ℝ → ℝ) (H : ℝ) (n : ℕ) (z : ℝ × M) :
    markedStep ψ H n z = timeStep (ψ z.2) H n z.1 := by
  classical
  rw [markedStep,Finset.sum_eq_single z.2]
  · apply Finset.sum_congr rfl
    intro i _
    by_cases ht : z.1 ∈ bin H n i <;> simp [Set.indicator,ht]
  · intro m _ hm
    apply Finset.sum_eq_zero
    intro i _
    apply Set.indicator_of_notMem
    intro hz
    exact hm (Set.mem_singleton_iff.mp hz.2).symm
  · simp

theorem markedStep_bound (ψ : M → ℝ → ℝ) {H b : ℝ} (hH : 0 < H)
    {n : ℕ} (hn : 0 < n) (hb : 0 ≤ b) (hψ : ∀ m t, |ψ m t| ≤ b) (z : ℝ × M) :
    |markedStep ψ H n z| ≤ b := by
  rw [markedStep_eq_timeStep]
  exact timeStep_bound _ hH hn hb (hψ z.2) z.1

variable [MeasurableSpace M] [MeasurableSingletonClass M]

theorem markedStep_measurable (ψ : M → ℝ → ℝ) (H : ℝ) (n : ℕ) :
    Measurable (markedStep ψ H n) :=
  Finset.measurable_sum _ (fun m _ ↦ Finset.measurable_sum _ (fun _i _ ↦
    measurable_const.indicator (measurableSet_Ioc.prod (measurableSet_singleton m))))

theorem markedStep_integrable (ψ : M → ℝ → ℝ) (H : ℝ) (n : ℕ)
    (μ : Measure (ℝ × M)) [IsFiniteMeasure μ] : Integrable (markedStep ψ H n) μ := by
  apply integrable_finsetSum
  intro m _
  apply integrable_finsetSum
  intro i _
  exact (integrable_const _).indicator (measurableSet_Ioc.prod (measurableSet_singleton m))

theorem integral_markedStep (ψ : M → ℝ → ℝ) (H : ℝ) (n : ℕ)
    (μ : Measure (ℝ × M)) [IsFiniteMeasure μ] :
    ∫ z, markedStep ψ H n z ∂μ = ∑ m, ∑ i : Fin n,
      ψ m (Euler.partition H n i.castSucc)*(μ (bin H n i ×ˢ {m})).toReal := by
  unfold markedStep
  rw [integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro m _
    rw [integral_finsetSum]
    · apply Finset.sum_congr rfl
      intro i _
      rw [integral_indicator_const (μ := μ) (s := bin H n i ×ˢ {m}) _
        (measurableSet_Ioc.prod (measurableSet_singleton m))]
      simp only [Measure.real,smul_eq_mul,mul_comm]
    · intro i _
      exact (integrable_const _).indicator
        (measurableSet_Ioc.prod (measurableSet_singleton m))
  · intro m _
    exact integrable_finsetSum _ (fun i _ ↦ (integrable_const _).indicator
      (measurableSet_Ioc.prod (measurableSet_singleton m)))

end
end MindFormal.A617Judgment.Episodes.Clock
