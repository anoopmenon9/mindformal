import MindFormal.Tools.A617Judgment.EpisodeEventual
import LevyStochCalc.Poisson.Filtered
set_option linter.style.header false

/-! Chronological finite-grid reconstructions use only past clock counts.
Their eventual finite-state value is therefore adapted to the actual
Poisson filtration. Pathwise stabilization is proved separately. -/
namespace MindFormal.A617Judgment.Episodes
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open LevyStochCalc.Poisson
open scoped Topology ENNReal
variable {I Ω : Type*} [Fintype I] [DecidableEq I] [MeasurableSpace I] [MeasurableSingletonClass I]
  [mΩ : MeasurableSpace Ω]

namespace Clock

def bin (T : ℝ) (n k : ℕ) : Set ℝ :=
  Ioc ((k : ℝ)*T/n) (((k : ℝ)+1)*T/n)

theorem bin_subset_past {T : ℝ} (hT : 0 ≤ T) {n k : ℕ} (hk : k < n) :
    bin T n k ⊆ Iic T := by
  intro t ht
  have hn : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hk)
  have hkn : (k : ℝ)+1 ≤ n := by exact_mod_cast hk
  have hb : ((k : ℝ)+1)*T/n ≤ T := (div_le_iff₀ hn).mpr (by nlinarith)
  exact ht.2.trans hb

def sweep (counts : (I → I) → ℕ) (s : I) : I :=
  (Finset.univ.toList : List (I → I)).foldl (fun state mark ↦ (mark^[counts mark]) state) s

def gridFold (counts : ℕ → (I → I) → ℕ) (initial : I) : ℕ → I
  | 0 => initial
  | k+1 => sweep (counts k) (gridFold counts initial k)

theorem measurable_sweep (counts : (I → I) → Ω → ℕ) (hc : ∀ m, Measurable (counts m))
    (s : Ω → I) (hs : Measurable s) :
    Measurable (fun ω ↦ sweep (fun m ↦ counts m ω) (s ω)) := by
  have hp : Measurable (fun ω ↦ ((fun m ↦ counts m ω),s ω)) :=
    (Measurable.of_eval hc).prodMk hs
  exact (measurable_of_countable (fun p : ((I → I) → ℕ) × I ↦ sweep p.1 p.2)).comp hp

theorem measurable_gridFold (counts : ℕ → (I → I) → Ω → ℕ) (initial : I) (n : ℕ)
    (hc : ∀ k < n, ∀ m, Measurable (counts k m)) :
    Measurable (fun ω ↦ gridFold (fun k m ↦ counts k m ω) initial n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    exact measurable_sweep (counts n) (hc n (Nat.lt_succ_self n)) _
      (ih (fun k hk ↦ hc k (Nat.lt_succ_of_lt hk)))

variable {P : Measure Ω} [IsProbabilityMeasure P] {ν : Measure (I → I)} [SigmaFinite ν]

def binCount (N : PoissonRandomMeasure P ν) (T : ℝ) (n k : ℕ) (mark : I → I)
    (ω : Ω) : ℕ := ⌊(N.N ω (bin T n k ×ˢ {mark})).toReal⌋₊

def gridWorld (N : PoissonRandomMeasure P ν) (T : ℝ) (n : ℕ) (initial : I) (ω : Ω) : I :=
  gridFold (fun k m ↦ binCount N T n k m ω) initial n

omit [Fintype I] [DecidableEq I] in
theorem binCount_measurable [Finite I] (N : PoissonRandomMeasure P ν)
    (T : ℝ) (n k : ℕ) (m : I → I) :
    Measurable (binCount N T n k m) :=
  (ENNReal.measurable_toReal.comp (N.measurable_eval
    (measurableSet_Ioc.prod (measurableSet_singleton m)))).nat_floor

omit [Fintype I] [DecidableEq I] in
theorem binCount_past [Finite I] (N : PoissonRandomMeasure P ν)
    {ℱ : Filtration ℝ ‹MeasurableSpace Ω›} (hℱ : IsPoissonFiltration N ℱ)
    {T : ℝ} (hT : 0 ≤ T) {n k : ℕ} (hk : k < n) (m : I → I) :
    Measurable[ℱ T] (binCount N T n k m) := by
  have hc : Measurable[ℱ T] (fun ω ↦ N.N ω (bin T n k ×ˢ {m})) :=
    hℱ.measurable
      (Set.prod_mono (bin_subset_past hT hk) (Set.subset_univ _))
      (measurableSet_Ioc.prod (measurableSet_singleton m))
  exact @Measurable.nat_floor Ω ℝ (ℱ T) _ _ _ _ _ _ _ _ _
    (Measurable.ennreal_toReal (mα := ℱ T) hc)

theorem gridWorld_measurable (N : PoissonRandomMeasure P ν) (T : ℝ) (n : ℕ) (initial : I) :
    Measurable (gridWorld N T n initial) :=
  measurable_gridFold _ initial n (fun _ _ m ↦ binCount_measurable N T n _ m)

theorem gridWorld_past (N : PoissonRandomMeasure P ν)
    {ℱ : Filtration ℝ ‹MeasurableSpace Ω›} (hℱ : IsPoissonFiltration N ℱ)
    {T : ℝ} (hT : 0 ≤ T) (n : ℕ) (initial : I) :
    Measurable[ℱ T] (gridWorld N T n initial) := by
  exact measurable_gridFold (mΩ := ℱ T) _ initial n (fun _ hk m ↦ binCount_past N hℱ hT hk m)

def nativeWorld (N : PoissonRandomMeasure P ν) (initial : I) (t : ℝ) (ω : Ω) : I :=
  if t ≤ 0 then initial else eventualValue initial (fun n ↦ gridWorld N t (n+1) initial ω)

theorem nativeWorld_measurable (N : PoissonRandomMeasure P ν) (initial : I) (t : ℝ) :
    Measurable (nativeWorld N initial t) := by
  unfold nativeWorld
  split_ifs
  · exact measurable_const
  · exact measurable_eventualValue initial _ (fun n ↦ gridWorld_measurable N t (n+1) initial)

theorem nativeWorld_adapted (N : PoissonRandomMeasure P ν)
    {ℱ : Filtration ℝ ‹MeasurableSpace Ω›} (hℱ : IsPoissonFiltration N ℱ) (initial : I) (t : ℝ) :
    Measurable[ℱ t] (nativeWorld N initial t) := by
  unfold nativeWorld
  split_ifs with ht
  · exact measurable_const
  · exact @measurable_eventualValue I Ω (ℱ t) _ _ _ initial _
      (fun n ↦ gridWorld_past N hℱ (not_le.mp ht).le (n+1) initial)

end Clock
end
end MindFormal.A617Judgment.Episodes
