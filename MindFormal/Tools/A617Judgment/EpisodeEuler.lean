import LevyStochCalc.Poisson.CompensatedDensityBoxIsometry
set_option linter.style.header false

/-! Uniform left-endpoint compensated Poisson sums. The adaptedness and
boundedness requirements are checked on the actual coefficient process. -/
namespace MindFormal.A617Judgment.Episodes
noncomputable section
open MeasureTheory ProbabilityTheory Set Finset
open LevyStochCalc.Poisson LevyStochCalc.Poisson.Compensated
open scoped NNReal ENNReal BigOperators

namespace Euler

def partition (H : ℝ) (n : ℕ) (i : Fin (n + 1)) : ℝ := (i : ℝ)*H/n

theorem partition_zero (H : ℝ) (n : ℕ) : partition H n 0 = 0 := by
  simp [partition]

theorem partition_last (H : ℝ) {n : ℕ} (hn : 0 < n) :
    partition H n (Fin.last n) = H := by
  simp only [partition,Fin.val_last]
  have hh : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  field_simp

theorem partition_strict {H : ℝ} (hH : 0 < H) {n : ℕ} (hn : 0 < n) :
    StrictMono (partition H n) := by
  intro i j hij
  apply div_lt_div_of_pos_right _ (Nat.cast_pos.mpr hn)
  exact mul_lt_mul_of_pos_right (by exact_mod_cast hij) hH

theorem partition_nonneg {H : ℝ} (hH : 0 < H) {n : ℕ} (hn : 0 < n)
    (i : Fin (n + 1)) : 0 ≤ partition H n i := by
  rw [← partition_zero H n]
  exact (partition_strict hH hn).monotone (Fin.zero_le i)

theorem partition_le {H : ℝ} (hH : 0 < H) {n : ℕ} (hn : 0 < n)
    (i : Fin (n + 1)) : partition H n i ≤ H := by
  exact ((partition_strict hH hn).monotone (Fin.le_last i)).trans
    (partition_last H hn).le

variable {Ω M : Type*} [MeasurableSpace Ω] [MeasurableSpace M]
  [Fintype M] [MeasurableSingletonClass M]
  {P : Measure Ω} [IsProbabilityMeasure P]
  {ν : Measure M} [IsFiniteMeasure ν]

/-- The single-mark simple predictable for one finite grid. -/
def piece (ℱ : Filtration ℝ ‹MeasurableSpace Ω›) (ψ : M → Ω → ℝ → ℝ)
    (b : ℝ) (hb : ∀ m ω t, |ψ m ω t| ≤ b)
    (ha : ∀ m t, Measurable[ℱ t] (fun ω ↦ ψ m ω t))
    {H : ℝ} (hH : 0 < H) {n : ℕ} (hn : 0 < n) (m : M) :
    SimplePredictable Ω M ν H where
  N := n
  partition := partition H n
  partition_zero := partition_zero H n
  partition_le_T := (partition_last H hn).le
  partition_strictMono := partition_strict hH hn
  A := fun _ ↦ {m}
  A_measurable := fun _ ↦ measurableSet_singleton m
  A_finite := fun _ ↦ measure_ne_top ν {m}
  ξ := fun i ω ↦ ψ m ω (partition H n i.castSucc)
  ξ_bounded := fun _ ↦ ⟨b,fun ω ↦ hb m ω _⟩
  ξ_measurable := fun _ ↦ (ha m _).mono (ℱ.le _) le_rfl

/-- The actual finite left-grid compensated sum, at every real time. -/
def integral (N : PoissonRandomMeasure P ν)
    (ℱ : Filtration ℝ ‹MeasurableSpace Ω›) (ψ : M → Ω → ℝ → ℝ)
    (b : ℝ) (hb : ∀ m ω t, |ψ m ω t| ≤ b)
    (ha : ∀ m t, Measurable[ℱ t] (fun ω ↦ ψ m ω t))
    {H : ℝ} (hH : 0 < H) {n : ℕ} (hn : 0 < n) (t : ℝ) (ω : Ω) : ℝ :=
  ∑ m, simpleIntegral N (piece ℱ ψ b hb ha hH hn m) t ω

theorem integral_zero (N : PoissonRandomMeasure P ν)
    (ℱ : Filtration ℝ ‹MeasurableSpace Ω›) (ψ : M → Ω → ℝ → ℝ)
    (b : ℝ) (hb : ∀ m ω t, |ψ m ω t| ≤ b)
    (ha : ∀ m t, Measurable[ℱ t] (fun ω ↦ ψ m ω t))
    {H : ℝ} (hH : 0 < H) {n : ℕ} (hn : 0 < n) (ω : Ω) :
    integral N ℱ ψ b hb ha hH hn 0 ω = 0 := by
  simp [integral,simpleIntegral_zero]

theorem integral_martingale (N : PoissonRandomMeasure P ν)
    (ℱ : Filtration ℝ ‹MeasurableSpace Ω›) (hℱ : IsPoissonFiltration N ℱ)
    (ψ : M → Ω → ℝ → ℝ) (b : ℝ) (hb : ∀ m ω t, |ψ m ω t| ≤ b)
    (ha : ∀ m t, Measurable[ℱ t] (fun ω ↦ ψ m ω t))
    {H : ℝ} (hH : 0 < H) {n : ℕ} (hn : 0 < n) :
    Martingale (fun t ↦ integral N ℱ ψ b hb ha hH hn t) ℱ P := by
  classical
  have hm : ∀ s : Finset M, Martingale
      (fun t ω ↦ ∑ m ∈ s, simpleIntegral N (piece ℱ ψ b hb ha hH hn m) t ω) ℱ P := by
    intro s
    induction s using Finset.induction with
    | empty =>
      simp only [Finset.sum_empty]
      exact ⟨fun _ ↦ stronglyMeasurable_const,fun _ _ _ ↦ by simp⟩
    | insert m s hms ih =>
      simp only [Finset.sum_insert hms]
      exact (martingale_simpleIntegral_compensated N ℱ hℱ
        (piece ℱ ψ b hb ha hH hn m) (fun i ↦ (ha m _).stronglyMeasurable)).add ih
  exact hm Finset.univ

theorem integral_memLp (N : PoissonRandomMeasure P ν)
    (ℱ : Filtration ℝ ‹MeasurableSpace Ω›) (hℱ : IsPoissonFiltration N ℱ)
    (ψ : M → Ω → ℝ → ℝ) (b : ℝ) (hb : ∀ m ω t, |ψ m ω t| ≤ b)
    (ha : ∀ m t, Measurable[ℱ t] (fun ω ↦ ψ m ω t))
    {H : ℝ} (hH : 0 < H) {n : ℕ} (hn : 0 < n) :
    MemLp (integral N ℱ ψ b hb ha hH hn H) 2 P := by
  apply memLp_finsetSum
  intro m _
  exact simpleIntegral_memLp_compensated N ℱ hℱ hH
    (piece ℱ ψ b hb ha hH hn m) (fun i ↦ (ha m _).stronglyMeasurable)

theorem integral_full (N : PoissonRandomMeasure P ν)
    (ℱ : Filtration ℝ ‹MeasurableSpace Ω›) (ψ : M → Ω → ℝ → ℝ)
    (b : ℝ) (hb : ∀ m ω t, |ψ m ω t| ≤ b)
    (ha : ∀ m t, Measurable[ℱ t] (fun ω ↦ ψ m ω t))
    {H : ℝ} (hH : 0 < H) {n : ℕ} (hn : 0 < n) (ω : Ω) :
    integral N ℱ ψ b hb ha hH hn H ω = ∑ m, ∑ i : Fin n,
      ψ m ω (partition H n i.castSucc) *
        N.compensated (Ioc (partition H n i.castSucc) (partition H n i.succ) ×ˢ {m}) ω := by
  unfold integral
  apply Finset.sum_congr rfl
  intro m _
  rw [simpleIntegral_eq_sum_fullRect]
  rfl

end Euler
end
end MindFormal.A617Judgment.Episodes
