import MindFormal.Tools.CompanionPrivatePrices.Calibration
import MindFormal.Run.CompanionPrivatePrices.FiniteComparison

set_option linter.style.header false

namespace MindFormal.CompanionPrivatePrices
noncomputable section
open MeasureTheory ProbabilityTheory Set GroupsWorld MarketComparisonMath
open scoped BigOperators NNReal

/-- IM4.5's named held affine-calibration comparison. These are reference
quote responses, not prices computed and delivered by a native interface. -/
def pooledBenchmark : Fin 3 → ℝ := ![1, 3, 5]

def affineQuote (contrast : ℝ) (state : Fin 3) : ℝ :=
  1 + contrast * (pooledBenchmark state - 1)

def affinePriceLaw (contrast : ℝ) (state : Fin 3) : Measure ℝ :=
  Measure.dirac (affineQuote contrast state)

def affineGap (contrast rival : ℝ) : ℝ :=
  (∑ state : Fin 3, ((affineQuote contrast state - rival)^2 -
    (affineQuote contrast state - pooledBenchmark state)^2)) / 3

theorem affine_gaps (contrast : ℝ) :
    affineGap contrast 3 = 8 * (2 * contrast - 1) / 3 ∧
      affineGap contrast 1 = 20 * (2 * contrast - 1) / 3 := by
  constructor <;> simp [affineGap, affineQuote, pooledBenchmark, Fin.sum_univ_succ] <;> ring

theorem affine_quotes_injective {contrast : ℝ} (positive : 0 < contrast) :
    Function.Injective (affineQuote contrast) := by
  intro s t equal
  have hb : pooledBenchmark s = pooledBenchmark t := by
    dsimp [affineQuote] at equal
    nlinarith
  fin_cases s <;> fin_cases t <;> simp_all [pooledBenchmark]

theorem affine_laws_injective {contrast : ℝ} (positive : 0 < contrast) :
    Function.Injective (affinePriceLaw contrast) := by
  intro s t equal
  apply affine_quotes_injective positive
  by_contra h
  have eq := congrArg (fun μ : Measure ℝ ↦ μ {affineQuote contrast s}) equal
  simp [affinePriceLaw, Ne.symm h] at eq

theorem affine_equal_channel : ∀ s t, affinePriceLaw 0 s = affinePriceLaw 0 t := by
  intro s t
  simp [affinePriceLaw, affineQuote]

theorem affine_separates_but_loses {contrast : ℝ} (positive : 0 < contrast)
    (attenuated : contrast < 1 / 2) :
    Function.Injective (affinePriceLaw contrast) ∧
      affineGap contrast 3 < 0 ∧ affineGap contrast 1 < 0 := by
  obtain ⟨hp, hm⟩ := affine_gaps contrast
  exact ⟨affine_laws_injective positive, by rw [hp]; linarith, by rw [hm]; linarith⟩

theorem affine_quarter_and_unit :
    (affineQuote (1 / 4) 0 = 1 ∧ affineQuote (1 / 4) 1 = 3 / 2 ∧
      affineQuote (1 / 4) 2 = 2) ∧
    (affineGap (1 / 4) 3 = -4 / 3 ∧ affineGap (1 / 4) 1 = -10 / 3) ∧
    (affineGap 1 3 = 8 / 3 ∧ affineGap 1 1 = 20 / 3) := by
  norm_num [affineQuote, pooledBenchmark, (affine_gaps _).1, (affine_gaps _).2]

/-- Price-law separation with negative fit exists inside the explicitly
held reference. No existence of a successful full native seed is assumed. -/
theorem reference_counterexample : ∃ contrast : ℝ,
    0 < contrast ∧ contrast ≤ 1 ∧ Function.Injective (affinePriceLaw contrast) ∧
      affineGap contrast 3 < 0 ∧ affineGap contrast 1 < 0 :=
  ⟨1 / 4, by norm_num, by norm_num,
    affine_separates_but_loses (by norm_num) (by norm_num)⟩

theorem affine_reference_gaps {K : Type*} [Fintype K]
    (P : Fin 3 → K → ℝ) (price : K → ℝ) (total : ∀ θ, ∑ k, P θ k = 1)
    (contrast : ℝ) (means : ∀ θ, priceMean (P θ) price = affineQuote contrast θ) :
    fitGap (fun _ ↦ 1 / 3) P price pooledBenchmark (fun _ ↦ 3) =
      8 * (2 * contrast - 1) / 3 ∧
    fitGap (fun _ ↦ 1 / 3) P price pooledBenchmark (fun _ ↦ 1) =
      20 * (2 * contrast - 1) / 3 := by
  constructor <;> rw [fitGap_calibration _ _ _ _ _ total]
  all_goals simp_rw [means]
  all_goals norm_num [Fin.sum_univ_succ, affineQuote, pooledBenchmark]
  all_goals ring

variable {Ω J : Type*} [mΩ : MeasurableSpace Ω] [Countable J]
  {N K : ℕ} {M n : Fin N → ℕ} {V Λ : Fin N → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}

omit [Countable J] in
theorem affine_native_allowances
    (D : NativeComparison (Θ := Fin 3) (K := K) (M := M) (n := n)
      (V := V) (Λ := Λ) (hB := hB))
    (range : ∀ k, 1 ≤ D.price k ∧ D.price k ≤ 5)
    (error : ℝ) (bounded : ∀ θ, D.error θ ≤ error) :
    |fitGap (fun _ ↦ 1 / 3) D.channel.law D.price pooledBenchmark (fun _ ↦ 3) -
      fitGap (fun _ ↦ 1 / 3) D.referenceLaw D.price pooledBenchmark (fun _ ↦ 3)| ≤
        32 * error / 3 ∧
    |fitGap (fun _ ↦ 1 / 3) D.channel.law D.price pooledBenchmark (fun _ ↦ 1) -
      fitGap (fun _ ↦ 1 / 3) D.referenceLaw D.price pooledBenchmark (fun _ ↦ 1)| ≤
        16 * error := by
  have prior := D.fit_bound (fun _ ↦ 1 / 3) pooledBenchmark (fun _ ↦ 3)
    (fun _ ↦ by norm_num) D.price 1 5 (by norm_num) range
  have maximin := D.fit_bound (fun _ ↦ 1 / 3) pooledBenchmark (fun _ ↦ 1)
    (fun _ ↦ by norm_num) D.price 1 5 (by norm_num) range
  norm_num [Fin.sum_univ_succ, pooledBenchmark] at prior maximin
  dsimp only [pooledBenchmark]
  constructor
  · nlinarith [bounded 0, bounded 2]
  · nlinarith [bounded 1, bounded 2]

omit [Countable J] in
/-- IM4.5--IM4.6's strict moving-native calibrations. Reference affine
means are the named comparison condition; native means and positive
acceptance are derived from the complete finite certificate. -/
theorem affine_native_transfers
    (D : NativeComparison (Θ := Fin 3) (K := K) (M := M) (n := n)
      (V := V) (Λ := Λ) (hB := hB))
    (range : ∀ k, 1 ≤ D.price k ∧ D.price k ≤ 5)
    (contrast : ℝ) (means : ∀ θ, priceMean (D.referenceLaw θ) D.price = affineQuote contrast θ)
    (error : ℝ) (bounded : ∀ θ, D.error θ ≤ error) :
    (contrast = 1 / 4 → error < 1 / 8 →
      fitGap (fun _ ↦ 1 / 3) D.channel.law D.price pooledBenchmark (fun _ ↦ 3) < 0 ∧
      fitGap (fun _ ↦ 1 / 3) D.channel.law D.price pooledBenchmark (fun _ ↦ 1) < 0) ∧
    (contrast = 1 → error < 1 / 4 →
      0 < fitGap (fun _ ↦ 1 / 3) D.channel.law D.price pooledBenchmark (fun _ ↦ 3) ∧
      0 < fitGap (fun _ ↦ 1 / 3) D.channel.law D.price pooledBenchmark (fun _ ↦ 1)) := by
  obtain ⟨prior, maximin⟩ := affine_native_allowances D range error bounded
  obtain ⟨refPrior, refMaximin⟩ := affine_reference_gaps D.referenceLaw D.price
    (fun θ ↦ (D.reference_probability θ).2) contrast means
  rw [refPrior] at prior
  rw [refMaximin] at maximin
  constructor
  · intro quarter small
    subst contrast
    constructor <;> linarith [(abs_le.mp prior).2, (abs_le.mp maximin).2]
  · intro unit small
    subst contrast
    constructor <;> linarith [(abs_le.mp prior).1, (abs_le.mp maximin).1]

end
end MindFormal.CompanionPrivatePrices
