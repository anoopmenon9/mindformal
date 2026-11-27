import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.MeasureTheory.Measure.Sub
import Mathlib.Analysis.SpecificLimits.Basic
set_option linter.style.header false

/-! The uniform-minorization existence criterion. The common part is
subtracted from the actual kernel and the invariant measure is constructed
as a geometric renewal series, rather than supplied as a hypothesis. -/
namespace MindFormal.MinorizedInvariant
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal

variable {X : Type*} [MeasurableSpace X]
  (κ : Kernel X X) [IsMarkovKernel κ] (ν : Measure X) [IsProbabilityMeasure ν]
  (ε : ℝ≥0∞) (hε : ε ≤ 1) (minor : ∀ x, ε • ν ≤ κ x)

/-- The common refresh part removed from the actual kernel. Minorization
is an explicit criterion on that kernel, not an invariant input. -/
def residual : Kernel X X where
  toFun x := κ x - ε • ν
  measurable' := by
    have : IsFiniteMeasure (ε • ν) :=
      ⟨by simp only [Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
          exact hε.trans_lt ENNReal.one_lt_top⟩
    apply Measure.measurable_of_measurable_coe
    intro s hs
    simp_rw [Measure.sub_apply hs (minor _)]
    exact (κ.measurable_coe hs).sub measurable_const

/-- Every residual row has the same mass 1−ε. -/
theorem residual_mass (x : X) : residual κ ν ε hε minor x univ = 1 - ε := by
  have : IsFiniteMeasure (ε • ν) :=
    ⟨by simp only [Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
        exact hε.trans_lt ENNReal.one_lt_top⟩
  change (κ x - ε • ν) univ = _
  rw [Measure.sub_apply MeasurableSet.univ (minor x)]
  simp

/-- The residual kernel is uniformly finite, bounded by mass one. -/
instance residual_finite : IsFiniteKernel (residual κ ν ε hε minor) :=
  ⟨1, ENNReal.one_lt_top, fun x ↦ by rw [residual_mass]; exact tsub_le_self⟩

omit [IsMarkovKernel κ] in
/-- Adding back the common part reconstructs the original kernel. -/
theorem residual_add : residual κ ν ε hε minor + Kernel.const X (ε • ν) = κ := by
  have : IsFiniteMeasure (ε • ν) :=
    ⟨by simp only [Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
        exact hε.trans_lt ENNReal.one_lt_top⟩
  ext x s hs
  exact congrArg (fun μ : Measure X ↦ μ s) (Measure.sub_add_cancel_of_le (minor x))

/-- Applying the residual kernel multiplies total mass by 1−ε. -/
theorem residual_comp_mass (μ : Measure X) :
    (residual κ ν ε hε minor ∘ₘ μ) univ = (1 - ε) * μ univ := by
  rw [Measure.bind_apply MeasurableSet.univ (Kernel.aemeasurable _)]
  simp_rw [residual_mass]
  simp

/-- The n-fold law action; no probability, invariant or convergence input. -/
def iterate (η : Kernel X X) (μ : Measure X) (n : ℕ) : Measure X :=
  (fun ρ ↦ η ∘ₘ ρ)^[n] μ

/-- Zero steps leave an arbitrary measure unchanged. -/
theorem iterate_zero (η : Kernel X X) (μ : Measure X) : iterate η μ 0 = μ := rfl

/-- One more step applies the same kernel to the preceding law. -/
theorem iterate_succ (η : Kernel X X) (μ : Measure X) (n : ℕ) :
    iterate η μ (n + 1) = η ∘ₘ iterate η μ n := Function.iterate_succ_apply' _ _ _

/-- The surviving mass after n residual transitions is exactly geometric. -/
theorem residual_iterate_mass (μ : Measure X) (n : ℕ) :
    iterate (residual κ ν ε hε minor) μ n univ = (1 - ε) ^ n * μ univ := by
  induction n with
  | zero => simp [iterate_zero]
  | succ n ih => simp only [iterate_succ, residual_comp_mass, ih, pow_succ', mul_assoc]

/-- The constructed renewal series of common refresh mass. -/
def invariant : Measure X :=
  Measure.sum (fun n ↦ iterate (residual κ ν ε hε minor) (ε • ν) n)

/-- Positive minorization makes the constructed series a probability. -/
theorem invariant_probability (hpos : ε ≠ 0) :
    IsProbabilityMeasure (invariant κ ν ε hε minor) := by
  constructor
  rw [invariant, Measure.sum_apply _ MeasurableSet.univ]
  simp_rw [residual_iterate_mass, Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [ENNReal.tsum_mul_right, ENNReal.tsum_geometric, ENNReal.sub_sub_cancel ENNReal.one_ne_top hε]
  exact ENNReal.inv_mul_cancel hpos (ne_top_of_le_ne_top ENNReal.one_ne_top hε)

omit [IsMarkovKernel κ] in
/-- The residual action shifts the renewal series by one term. -/
theorem invariant_renewal :
    residual κ ν ε hε minor ∘ₘ invariant κ ν ε hε minor + ε • ν =
      invariant κ ν ε hε minor := by
  rw [invariant, Measure.bind_sum _ _ (Kernel.aemeasurable _)]
  ext s hs
  simp only [Measure.add_apply, Measure.sum_apply _ hs]
  have ht := tsum_eq_zero_add'
    (f := fun n ↦ iterate (residual κ ν ε hε minor) (ε • ν) n s) ENNReal.summable
  simpa only [iterate_zero, iterate_succ, add_comm] using ht.symm

include ν hε minor in
/-- Uniform minorization constructs an invariant probability of the
actual kernel. No tightness, invariant measure or convergent subsequence
is supplied. The separate convergence estimate is proved below. -/
theorem exists_invariant (hpos : ε ≠ 0) :
    ∃ π : Measure X, IsProbabilityMeasure π ∧ κ ∘ₘ π = π := by
  let π := invariant κ ν ε hε minor
  have : IsProbabilityMeasure π := invariant_probability κ ν ε hε minor hpos
  refine ⟨π, inferInstance, ?_⟩
  rw [← residual_add κ ν ε hε minor, Measure.add_comp]
  have hc : Kernel.const X (ε • ν) ∘ₘ π = ε • ν := by
    ext s hs
    rw [Measure.bind_apply hs (Kernel.aemeasurable _)]
    simp
  rw [hc]
  exact invariant_renewal κ ν ε hε minor

/-- Markov iteration preserves probability at every finite step. -/
instance iterate_probability (μ : Measure X) [IsProbabilityMeasure μ] (n : ℕ) :
    IsProbabilityMeasure (iterate κ μ n) := by
  induction n with
  | zero => exact inferInstanceAs (IsProbabilityMeasure μ)
  | succ n ih => rw [iterate_succ]; infer_instance

/-- The refreshed part after n transitions, independent of the entering law. -/
def refreshed : ℕ → Measure X
  | 0 => 0
  | n + 1 => residual κ ν ε hε minor ∘ₘ refreshed n + ε • ν

/-- Each actual iterate splits into a common refreshed part and a
surviving part of exactly geometric mass. -/
theorem iterate_split (μ : Measure X) [IsProbabilityMeasure μ] (n : ℕ) :
    iterate κ μ n = refreshed κ ν ε hε minor n +
      iterate (residual κ ν ε hε minor) μ n := by
  induction n with
  | zero => simp [iterate_zero, refreshed]
  | succ n ih =>
    have hc : Kernel.const X (ε • ν) ∘ₘ iterate κ μ n = ε • ν := by
      ext s hs
      rw [Measure.bind_apply hs (Kernel.aemeasurable _)]
      simp
    have hcomp := congrArg (fun η : Kernel X X ↦ η ∘ₘ iterate κ μ n)
      (residual_add κ ν ε hε minor)
    rw [Measure.add_comp, hc] at hcomp
    rw [iterate_succ κ, ← hcomp, ih, Measure.comp_add, refreshed, iterate_succ]
    ac_rfl

include ν hε minor in
/-- Every measurable event differs between two n-step laws by at most
the geometric surviving mass, in the order form of the TV estimate. -/
theorem iterate_le (μ ζ : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ζ]
    (n : ℕ) (s : Set X) :
    iterate κ μ n s ≤ iterate κ ζ n s + (1 - ε) ^ n := by
  rw [iterate_split κ ν ε hε minor μ n, iterate_split κ ν ε hε minor ζ n]
  simp only [Measure.add_apply]
  have hm : iterate (residual κ ν ε hε minor) μ n s ≤ (1 - ε) ^ n := by
    have hh : iterate (residual κ ν ε hε minor) μ n s ≤
        iterate (residual κ ν ε hε minor) μ n univ := measure_mono (subset_univ s)
    simpa only [residual_iterate_mass, measure_univ, mul_one] using hh
  calc
    _ ≤ refreshed κ ν ε hε minor n s + (1 - ε) ^ n := add_le_add le_rfl hm
    _ ≤ _ := add_le_add (le_self_add : refreshed κ ν ε hε minor n s ≤
      refreshed κ ν ε hε minor n s + iterate (residual κ ν ε hε minor) ζ n s) le_rfl

include ν hε minor in
/-- Uniform total-variation bound, expressed as the bound on every
measurable event. It includes ε=1 (complete refresh after one step). -/
theorem iterate_tv (μ ζ : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ζ]
    (n : ℕ) (s : Set X) :
    |(iterate κ μ n s).toReal - (iterate κ ζ n s).toReal| ≤ (1 - ε).toReal ^ n := by
  have hq : (1 - ε) ^ n ≠ ⊤ := ENNReal.pow_ne_top
    (ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self)
  have bound (α β : Measure X) [IsProbabilityMeasure α] [IsProbabilityMeasure β]
      (h : α s ≤ β s + (1 - ε) ^ n) :
      (α s).toReal - (β s).toReal ≤ (1 - ε).toReal ^ n := by
    have hr := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top β s, hq⟩) h
    rw [ENNReal.toReal_add (measure_ne_top β s) hq, ENNReal.toReal_pow] at hr
    linarith
  exact abs_sub_le_iff.mpr
    ⟨bound _ _ (iterate_le κ ν ε hε minor μ ζ n s),
      bound _ _ (iterate_le κ ν ε hε minor ζ μ n s)⟩

omit [IsMarkovKernel κ] in
/-- An invariant measure is fixed by every iterate, for any kernel. -/
theorem iterate_invariant (π : Measure X) (hi : κ ∘ₘ π = π) (n : ℕ) :
    iterate κ π n = π := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iterate_succ, ih, hi]

include ν hε minor in
/-- Positive uniform minorization gives uniqueness of invariant probability.
The proof uses the constructed geometric bound, not a uniqueness premise. -/
theorem invariant_unique (hpos : ε ≠ 0) (π ζ : Measure X)
    [IsProbabilityMeasure π] [IsProbabilityMeasure ζ]
    (hπ : κ ∘ₘ π = π) (hζ : κ ∘ₘ ζ = ζ) : π = ζ := by
  have hefin : ε ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hε
  have hlt : (1 - ε).toReal < 1 := by
    rw [ENNReal.toReal_sub_of_le hε ENNReal.one_ne_top, ENNReal.toReal_one]
    linarith [ENNReal.toReal_pos hpos hefin]
  have hlim := tendsto_pow_atTop_nhds_zero_of_lt_one ENNReal.toReal_nonneg hlt
  ext s hs
  have hb (n : ℕ) : |(π s).toReal - (ζ s).toReal| ≤ (1 - ε).toReal ^ n := by
    simpa only [iterate_invariant κ π hπ, iterate_invariant κ ζ hζ] using
      iterate_tv κ ν ε hε minor π ζ n s
  have hz : |(π s).toReal - (ζ s).toReal| ≤ 0 :=
    ge_of_tendsto hlim (Filter.Eventually.of_forall hb)
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top π s) (measure_ne_top ζ s)).mp
    (sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm hz (abs_nonneg _))))

/-- The actual n-step kernel, built by composing the original transition. -/
def power (η : Kernel X X) : ℕ → Kernel X X
  | 0 => Kernel.id
  | n + 1 => η ∘ₖ power η n

/-- Every finite power of a Markov kernel is Markov. -/
instance power_markov (n : ℕ) : IsMarkovKernel (power κ n) := by
  induction n with
  | zero => exact inferInstanceAs (IsMarkovKernel (Kernel.id : Kernel X X))
  | succ n ih => exact inferInstanceAs (IsMarkovKernel (κ ∘ₖ power κ n))

omit [IsMarkovKernel κ] in
/-- Composing a law with the n-step kernel is the iterated law action. -/
theorem power_comp (μ : Measure X) (n : ℕ) : power κ n ∘ₘ μ = iterate κ μ n := by
  induction n with
  | zero => simp [power, iterate_zero]
  | succ n ih => rw [power, ← Measure.comp_assoc, ih, iterate_succ]

omit [IsMarkovKernel κ] in
/-- A block transition commutes with one original transition. -/
theorem power_comm (μ : Measure X) (n : ℕ) :
    power κ n ∘ₘ (κ ∘ₘ μ) = κ ∘ₘ (power κ n ∘ₘ μ) := by
  rw [power_comp, power_comp]
  exact (Function.iterate_succ_apply (fun ρ ↦ κ ∘ₘ ρ) n μ).symm.trans
    (Function.iterate_succ_apply' (fun ρ ↦ κ ∘ₘ ρ) n μ)

omit [IsMarkovKernel κ] in
/-- Iterating actual m-step blocks gives the original m·k-step action. -/
theorem iterate_power (μ : Measure X) (m k : ℕ) :
    iterate (power κ m) μ k = iterate κ μ (m * k) := by
  induction k with
  | zero => simp [iterate_zero]
  | succ k ih =>
    rw [iterate_succ, power_comp, ih, Nat.mul_succ]
    change (fun ρ ↦ κ ∘ₘ ρ)^[m] ((fun ρ ↦ κ ∘ₘ ρ)^[m * k] μ) =
      (fun ρ ↦ κ ∘ₘ ρ)^[m * k + m] μ
    rw [← Function.iterate_add_apply, Nat.add_comm m]

include hε in
/-- OM1's m-step minorization constructs an invariant probability of the
original kernel and proves a uniform TV bound for every original iterate.
The common measure and positive minorization mass are the entry's criterion;
neither invariance nor convergence is assumed. -/
theorem exists_invariant_blocks (m : ℕ) (hpos : ε ≠ 0)
    (block : ∀ x, ε • ν ≤ power κ m x) :
    ∃ π : Measure X, IsProbabilityMeasure π ∧ κ ∘ₘ π = π ∧
      ∀ (μ : Measure X) [IsProbabilityMeasure μ] (k : ℕ) (s : Set X),
        |(iterate κ μ k s).toReal - (π s).toReal| ≤ (1 - ε).toReal ^ (k / m) := by
  obtain ⟨π, hp, hi⟩ := exists_invariant (power κ m) ν ε hε block hpos
  have : IsProbabilityMeasure π := hp
  have hs : power κ m ∘ₘ (κ ∘ₘ π) = κ ∘ₘ π := by rw [power_comm, hi]
  have hπ := invariant_unique (power κ m) ν ε hε block hpos (κ ∘ₘ π) π hs hi
  refine ⟨π, hp, hπ, ?_⟩
  intro μ hμ k s
  have hb := iterate_tv (power κ m) ν ε hε block (iterate κ μ (k % m)) π (k / m) s
  rw [iterate_invariant _ π hi, iterate_power] at hb
  have he : iterate κ (iterate κ μ (k % m)) (m * (k / m)) = iterate κ μ k := by
    change (fun ρ ↦ κ ∘ₘ ρ)^[m * (k / m)] ((fun ρ ↦ κ ∘ₘ ρ)^[k % m] μ) =
      (fun ρ ↦ κ ∘ₘ ρ)^[k] μ
    rw [← Function.iterate_add_apply, Nat.div_add_mod]
  rwa [he] at hb

include hε in
/-- The m-step geometric TV rate tends to zero when the block length is
positive and the minorization mass is positive. -/
theorem rate_tendsto (hpos : ε ≠ 0) {m : ℕ} (hm : 0 < m) :
    Filter.Tendsto (fun k : ℕ ↦ (1 - ε).toReal ^ (k / m)) Filter.atTop (nhds 0) := by
  have hefin : ε ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hε
  have hlt : (1 - ε).toReal < 1 := by
    rw [ENNReal.toReal_sub_of_le hε ENNReal.one_ne_top, ENNReal.toReal_one]
    linarith [ENNReal.toReal_pos hpos hefin]
  exact (tendsto_pow_atTop_nhds_zero_of_lt_one ENNReal.toReal_nonneg hlt).comp
    (Nat.tendsto_div_const_atTop hm.ne')

include hε in
/-- Uniqueness for the original kernel under minorization of an actual
m-step block; invariance of that block is derived by iteration. -/
theorem invariant_unique_blocks (m : ℕ) (hpos : ε ≠ 0)
    (block : ∀ x, ε • ν ≤ power κ m x) (π ζ : Measure X)
    [IsProbabilityMeasure π] [IsProbabilityMeasure ζ]
    (hπ : κ ∘ₘ π = π) (hζ : κ ∘ₘ ζ = ζ) : π = ζ := by
  apply invariant_unique (power κ m) ν ε hε block hpos π ζ
  · rw [power_comp, iterate_invariant κ π hπ]
  · rw [power_comp, iterate_invariant κ ζ hζ]

end
end MindFormal.MinorizedInvariant
