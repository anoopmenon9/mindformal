/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/
import Mathlib.Probability.Kernel.Composition.Comp
import Mathlib.Probability.Kernel.Composition.MapComap
import Mathlib.Probability.Kernel.MeasurableLIntegral
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.Basic.NNReal.Defs
import Mathlib.Tactic.GCongr

/-! Killed transition weights on complete histories. The safe set tests the
whole history, including both clocks and the stored read. In continuous time
we construct the killed transition from a family of path laws; its total mass
is derived, rather than assumed to be the survival probability. -/

namespace MindFormal.CompanionBounds
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

variable {S : Type*} [MeasurableSpace S]

/-- Storage tests both the entering and the next complete history. -/
def storageStep (P : Kernel S S) (B : Set S) (f : S → ℝ≥0∞) : S → ℝ≥0∞ :=
  B.indicator (fun x ↦ ∫⁻ y, B.indicator f y ∂P x)

/-- The current-state safe operator used for continuous-safe histories. -/
def safeStepCore (P : Kernel S S) (B : Set S) (f : S → ℝ≥0∞) : S → ℝ≥0∞ :=
  B.indicator (fun x ↦ ∫⁻ y, f y ∂P x)

/-- Testing the next state inside Q, or using a safe terminal weight in the
current-state operator, gives the same finite history weight. -/
theorem storage_power_indicator (P : Kernel S S) (B : Set S) (n : ℕ) :
    B.indicator ((storageStep P B)^[n] 1) =
      (safeStepCore P B)^[n] (B.indicator 1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    funext x
    by_cases hx : x ∈ B
    · simp only [storageStep, safeStepCore, indicator_of_mem hx]
      rw [ih]
    · simp [storageStep, safeStepCore, hx]

theorem storageStep_mono (P : Kernel S S) (B : Set S)
    {f g : S → ℝ≥0∞} (h : f ≤ g) : storageStep P B f ≤ storageStep P B g := by
  intro x
  by_cases hx : x ∈ B
  · simp only [storageStep, indicator_of_mem hx]
    apply lintegral_mono
    intro y
    by_cases hy : y ∈ B <;> simp [hy, h y]
  · simp [storageStep, hx]

theorem storageStep_const (P : Kernel S S) {B : Set S} (hB : MeasurableSet B)
    (c : ℝ≥0∞) (x : S) :
    storageStep P B (fun _ ↦ c) x = c * storageStep P B 1 x := by
  by_cases hx : x ∈ B
  · change B.indicator (fun z ↦ ∫⁻ y, B.indicator (fun _ ↦ c) y ∂P z) x =
      c * B.indicator (fun z ↦ ∫⁻ y, B.indicator (fun _ ↦ 1) y ∂P z) x
    simp [hx, lintegral_indicator_const hB]
  · simp [storageStep, hx]

/-- Positivity alone iterates a uniform one-step killing estimate. -/
theorem storage_geometric (P : Kernel S S) {B : Set S} (hB : MeasurableSet B)
    (c : ℝ≥0∞) (hkill : ∀ x, storageStep P B 1 x ≤ c) (n : ℕ) (x : S) :
    (storageStep P B)^[n] 1 x ≤ c ^ n := by
  have hn (n : ℕ) : (storageStep P B)^[n] 1 ≤ fun _ ↦ c ^ n := by
    induction n with
    | zero => intro y; simp
    | succ n ih =>
      intro x
      rw [Function.iterate_succ_apply']
      calc
        storageStep P B ((storageStep P B)^[n] 1) x ≤
            storageStep P B (fun _ ↦ c ^ n) x := storageStep_mono P B ih x
        _ = c ^ n * storageStep P B 1 x := storageStep_const P hB _ x
        _ ≤ c ^ n * c := by gcongr; exact hkill x
        _ = c ^ (n + 1) := (pow_succ c n).symm
  exact hn n x

/-- A stochastic invariant safe subset has unit survival at every finite test
and at their decreasing limit. No deterministic surrogate is substituted. -/
theorem storage_invariant (P : Kernel S S) [IsMarkovKernel P]
    {B A : Set S} (hB : MeasurableSet B) (hA : MeasurableSet A)
    (hAB : A ⊆ B) (hinv : ∀ x ∈ A, P x A = 1) :
    (∀ n x, x ∈ A → (storageStep P B)^[n] 1 x = 1) ∧
      ∀ x ∈ A, (⨅ n, (storageStep P B)^[n] 1 x) = 1 := by
  have hle : ∀ x, storageStep P B 1 x ≤ 1 := by
    intro x
    by_cases hx : x ∈ B
    · simp only [storageStep, indicator_of_mem hx]
      calc
        _ ≤ ∫⁻ _, (1 : ℝ≥0∞) ∂P x := lintegral_mono (by
          intro y; by_cases hy : y ∈ B <;> simp [hy])
        _ = 1 := by simp
    · simp [storageStep, hx]
  have hn (n : ℕ) : ∀ x ∈ A, (storageStep P B)^[n] 1 x = 1 := by
    induction n with
    | zero => simp
    | succ n ih =>
      intro x hx
      apply le_antisymm
      · simpa using storage_geometric P hB 1 hle (n + 1) x
      · rw [Function.iterate_succ_apply']
        change 1 ≤ B.indicator (fun z ↦ ∫⁻ y, B.indicator
          ((storageStep P B)^[n] 1) y ∂P z) x
        rw [indicator_of_mem (hAB hx)]
        calc
          1 = ∫⁻ y, A.indicator (1 : S → ℝ≥0∞) y ∂P x := by
            change 1 = ∫⁻ y, A.indicator (fun _ ↦ (1 : ℝ≥0∞)) y ∂P x
            simp [lintegral_indicator_const hA, hinv x hx]
          _ ≤ _ := by
            apply lintegral_mono
            intro y
            by_cases hy : y ∈ A
            · simp [hy, hAB hy, ih y hy]
            · simp [hy]
  exact ⟨hn, fun x hx ↦ by simp [hn _ x hx]⟩

/-- Continuous safe-path event, with the endpoint included. -/
def safePath (B : Set S) (t : ℝ≥0) : Set (ℝ≥0 → S) :=
  {z | ∀ u ≤ t, z u ∈ B}

/-- The endpoint kernel of the process killed upon leaving its safe history
set. A stopped Markov family uses precisely this restricted path law. -/
def killedTransition (paths : Kernel S (ℝ≥0 → S)) (B : Set S) (t : ℝ≥0)
    (hsafe : MeasurableSet (safePath B t)) : Kernel S S :=
  (paths.restrict hsafe).map (fun z ↦ z t)

/-- Total mass of a defined killed transition is the continuous safe-path
probability. This needs a measurable safe-path event, not a Markov assertion
about the physical state of a general mind. A stopped Markov semigroup is
obtained when these path laws have the corresponding stopped Markov property. -/
theorem killed_survival (paths : Kernel S (ℝ≥0 → S)) (B : Set S) (t : ℝ≥0)
    (hsafe : MeasurableSet (safePath B t)) (x : S) :
    killedTransition paths B t hsafe x univ = paths x (safePath B t) := by
  rw [killedTransition, Kernel.map_apply' _ (measurable_pi_apply t) _ MeasurableSet.univ]
  simp [Kernel.restrict_apply]

/-- A supplied stopped Markov path family on the complete history space.
Its killed endpoint kernels have the semigroup property. This is a separate
Markov comparison, never an assertion that native physical states are Markov. -/
structure StoppedHistorySemigroup (S : Type*) [MeasurableSpace S] (B : Set S) where
  paths : Kernel S (ℝ≥0 → S)
  probability : IsMarkovKernel paths
  safe_measurable : ∀ t, MeasurableSet (safePath B t)
  semigroup : ∀ s t, killedTransition paths B (s + t) (safe_measurable (s + t)) =
    killedTransition paths B t (safe_measurable t) ∘ₖ
      killedTransition paths B s (safe_measurable s)

/-- Survival identification for the defined stopped Markov semigroup. -/
theorem stopped_semigroup_survival {B : Set S} (M : StoppedHistorySemigroup S B)
    (t : ℝ≥0) (x : S) :
    killedTransition M.paths B t (M.safe_measurable t) x univ =
      M.paths x (safePath B t) := killed_survival M.paths B t _ x

end
end MindFormal.CompanionBounds
