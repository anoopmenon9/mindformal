import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.Constructions.Pi
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A699Shared
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators

/-- The survival set at a candidate's passage time. Strict survival is
required of rivals that win an equality; weak survival retains equality
for rivals that lose the priority tie. -/
def survivalSet (strict : Bool) (t : ℝ≥0∞) : Set ℝ≥0∞ :=
  if strict then Ioi t else Ici t

theorem survivalSet_measurable (strict : Bool) (t : ℝ≥0∞) :
    MeasurableSet (survivalSet strict t) := by
  cases strict <;> simp only [survivalSet, Bool.false_eq_true, ↓reduceIte]
  · exact measurableSet_Ici
  · exact measurableSet_Ioi

/-- Strict and weak survival are respectively one minus the closed CDF
and one minus its left value. In particular the latter retains time-zero
ties rather than discarding the initial atom. -/
theorem survivalSet_mass (ν : Measure ℝ≥0∞) [IsProbabilityMeasure ν]
    (strict : Bool) (t : ℝ≥0∞) :
    ν (survivalSet strict t) = 1 - ν (if strict then Iic t else Iio t) := by
  cases strict
  · simpa only [survivalSet, Bool.false_eq_true, ↓reduceIte, compl_Iio] using
      (prob_compl_eq_one_sub (μ := ν) (s := Iio t) measurableSet_Iio)
  · simpa only [survivalSet, ↓reduceIte, compl_Iic] using
      (prob_compl_eq_one_sub (μ := ν) (s := Iic t) measurableSet_Iic)

/-- The common event syntax for a closed-deadline race with declared
strict or weak survival of each rival. -/
def raceEvent {Ω : Type*} {n : ℕ} (own rival : Fin (n + 1) → Ω → ℝ≥0∞)
    (i : Fin (n + 1)) (H : ℝ≥0∞) (strict : Fin n → Bool) : Set Ω :=
  {ω | own i ω ≤ H ∧ ∀ j, rival (i.succAbove j) ω ∈ survivalSet (strict j) (own i ω)}

theorem raceEvent_measurable {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (own rival : Fin (n + 1) → Ω → ℝ≥0∞)
    (ho : ∀ j, Measurable (own j)) (hr : ∀ j, Measurable (rival j))
    (i : Fin (n + 1)) (H : ℝ≥0∞) (strict : Fin n → Bool) :
    MeasurableSet (raceEvent own rival i H strict) := by
  apply (measurableSet_le (ho i) measurable_const).inter
  change MeasurableSet {ω | ∀ j, rival (i.succAbove j) ω ∈ survivalSet (strict j) (own i ω)}
  have he : {ω | ∀ j, rival (i.succAbove j) ω ∈ survivalSet (strict j) (own i ω)} =
      ⋂ j, {ω | rival (i.succAbove j) ω ∈ survivalSet (strict j) (own i ω)} := by
    ext ω
    simp only [mem_iInter, mem_ofPred_eq]
  rw [he]
  apply MeasurableSet.iInter
  intro j
  cases hs : strict j
  · exact measurableSet_le (ho i) (hr (i.succAbove j))
  · exact measurableSet_lt (ho i) (hr (i.succAbove j))

/-- Takes measurable independent passage times, retaining `infinity` as
no arrival, a designated candidate, a closed deadline, and a strict/weak
survival convention for each rival. Provides the exact Stieltjes survival
product against the candidate's own passage distribution. The integral is
over the closed interval and therefore retains its atom at zero. For the
exclusive priority race set `strict j` when rival `i.succAbove j` precedes
`i`; for a non-exclusive earliest label use weak survival for every rival.
This is a measure-theoretic construction, not an identification of any
native passage distribution; a consumer must construct its scalar times
and prove their law/independence before applying it. -/
theorem independent_race_mass {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {n : ℕ}
    (τ : Fin (n + 1) → Ω → ℝ≥0∞) (hm : ∀ j, Measurable (τ j))
    (hi : iIndepFun τ μ) (i : Fin (n + 1)) (H : ℝ≥0∞) (strict : Fin n → Bool) :
    μ {ω | τ i ω ≤ H ∧ ∀ j, τ (i.succAbove j) ω ∈ survivalSet (strict j) (τ i ω)} =
      ∫⁻ t in Iic H, ∏ j : Fin n,
        (μ.map (τ (i.succAbove j))) (survivalSet (strict j) t) ∂(μ.map (τ i)) := by
  let ν : Fin (n + 1) → Measure ℝ≥0∞ := fun j ↦ μ.map (τ j)
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ≥0∞) i
  let S : Set (ℝ≥0∞ × (Fin n → ℝ≥0∞)) :=
    {p | p.1 ≤ H ∧ ∀ j, p.2 j ∈ survivalSet (strict j) p.1}
  have hS : MeasurableSet S := by
    apply (measurableSet_le measurable_fst measurable_const).inter
    change MeasurableSet {p : ℝ≥0∞ × (Fin n → ℝ≥0∞) |
      ∀ j, p.2 j ∈ survivalSet (strict j) p.1}
    have hr (j : Fin n) : MeasurableSet
        {p : ℝ≥0∞ × (Fin n → ℝ≥0∞) | p.2 j ∈ survivalSet (strict j) p.1} := by
      cases hj : strict j
      · simp only [survivalSet, Bool.false_eq_true, ↓reduceIte, mem_Ici]
        exact measurableSet_le measurable_fst ((measurable_pi_apply j).comp measurable_snd)
      · simp only [survivalSet, ↓reduceIte, mem_Ioi]
        exact measurableSet_lt measurable_fst ((measurable_pi_apply j).comp measurable_snd)
    have heq : {p : ℝ≥0∞ × (Fin n → ℝ≥0∞) |
        ∀ j, p.2 j ∈ survivalSet (strict j) p.1} =
        ⋂ j, {p | p.2 j ∈ survivalSet (strict j) p.1} := by
      ext p
      simp only [mem_iInter, mem_ofPred_eq]
    rw [heq]
    exact MeasurableSet.iInter hr
  have hsection (t : ℝ≥0∞) : Prod.mk t ⁻¹' S =
      if t ≤ H then Set.pi univ (fun j ↦ survivalSet (strict j) t) else ∅ := by
    ext q
    by_cases ht : t ≤ H <;> simp [S, ht]
  let : ∀ j, IsProbabilityMeasure (ν j) := fun j ↦ inferInstance
  calc
    μ {ω | τ i ω ≤ H ∧ ∀ j, τ (i.succAbove j) ω ∈ survivalSet (strict j) (τ i ω)} =
        (μ.map (fun ω j ↦ τ j ω)) (e ⁻¹' S) := by
      rw [Measure.map_apply (Measurable.of_eval hm) (hS.preimage e.measurable)]
      rfl
    _ = (Measure.pi ν) (e ⁻¹' S) := by
      rw [hi.map_fun_eq_pi_map (fun j ↦ (hm j).aemeasurable)]
    _ = ((ν i).prod (Measure.pi fun j ↦ ν (i.succAbove j))) S :=
      (measurePreserving_piFinSuccAbove ν i).measure_preimage hS.nullMeasurableSet
    _ = ∫⁻ t in Iic H, ∏ j : Fin n, ν (i.succAbove j) (survivalSet (strict j) t) ∂ν i := by
      rw [Measure.prod_apply hS, ← lintegral_indicator measurableSet_Iic]
      apply lintegral_congr
      intro t
      rw [hsection]
      by_cases ht : t ≤ H
      · rw [ite_eq_left ht, Set.indicator_of_mem (show t ∈ Iic H from ht), Measure.pi_pi]
      · rw [ite_eq_right ht, measure_empty,
          Set.indicator_of_notMem (show t ∉ Iic H from ht)]

end
end MindFormal.A699Shared
