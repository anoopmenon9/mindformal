/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/
import MindFormal.Run.CompanionAttention.FirstCapture
import MindFormal.Run.CompanionAttention.Repeated
import MindFormal.Tools.CompanionAttention.FailureTransfer
import Mathlib.MeasureTheory.MeasurableSpace.NCard

/-! Expected counts of literal native attention events, including the worst
possible adverse count on the exceptional paths. -/

namespace MindFormal.CompanionAttention
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld
open scoped NNReal

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)

theorem native_count_cap (a : A) (H : ℝ≥0) (ω : Ω) (i : Fin (N a)) :
    nativeSelectionCount E a H ω i ≤
      1 + ⌊(H : ℝ) / (E.observed.member a).pause true⌋₊ := by
  rw [native_clock_count]
  have hs : {k : ℕ | ∃ t, ((nativeClock E a H ω true).search k).event = some (t, i)} ⊆
      Iio (⌊(H : ℝ) / (E.observed.member a).pause true⌋₊ + 1) := by
    rintro k ⟨t, he⟩
    exact Nat.lt_succ_of_le (native_event_index_cap _ he)
  simpa [Nat.add_comm] using ncard_le_ncard hs (finite_Iio _)

theorem native_count_measurable (a : A) (H : ℝ≥0) (i : Fin (N a)) :
    Measurable (fun ω ↦ nativeSelectionCount E a H ω i) := by
  unfold nativeSelectionCount
  apply measurable_ncard.comp
  apply measurable_pi_iff.mpr
  intro k
  change Measurable (fun ω ↦ ((E.observed.records H ω a true).val.val k).2 = Sum.inl i)
  apply Measurable.eq _ measurable_const
  have hr := (E.observed.measurable_records H).mono (ℱ.le H) le_rfl
  exact ((measurable_pi_apply k).comp (measurable_subtype_coe.comp
    (measurable_subtype_coe.comp ((measurable_pi_apply true).comp
      ((measurable_pi_apply a).comp hr))))).snd

theorem native_count_integrable (a : A) (H : ℝ≥0) (i : Fin (N a)) :
    Integrable (fun ω ↦ (nativeSelectionCount E a H ω i : ℝ)) μ := by
  apply (integrable_const
    ((1 + ⌊(H : ℝ) / (E.observed.member a).pause true⌋₊ : ℕ) : ℝ)).mono'
      ((measurable_of_countable (f := fun k : ℕ ↦ (k : ℝ))).comp
        (native_count_measurable E a H i)).aestronglyMeasurable
  exact .of_forall fun ω ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
    dsimp only [Function.comp_apply]
    exact_mod_cast native_count_cap E a H ω i

def ReleaseBudget (a : A) (H : ℝ≥0) (ω : Ω) (i : Fin (N a)) (t₀ : ℝ) : Prop :=
  ∀ m : ℕ, 0 < m → t₀ + (m : ℝ) * (E.observed.member a).pause true ≤ H →
    (∀ k < m, ((nativeClock E a H ω true).search k).event =
      some (t₀ + (k : ℝ) * (E.observed.member a).pause true, i)) →
    (E.observed.member a).reads.awarenessBar ≤ mindActivity (E.observed.path a
      (t₀ + (m : ℝ) * (E.observed.member a).pause true).toNNReal ω) i ∧
    (E.observed.member a).reads.attentionBar ≤ nativeScore E a ω i
      (t₀ + (m : ℝ) * (E.observed.member a).pause true).toNNReal ∧
    ∀ j, j ≠ i → (E.observed.member a).reads.awarenessBar ≤ mindActivity
      (E.observed.path a (t₀ + (m : ℝ) * (E.observed.member a).pause true).toNNReal ω) j →
      nativeScore E a ω j (t₀ + (m : ℝ) * (E.observed.member a).pause true).toNNReal <
      nativeScore E a ω i (t₀ + (m : ℝ) * (E.observed.member a).pause true).toNNReal

theorem native_count_mean (a : A) (H : ℝ≥0) (i j : Fin (N a))
    (hlo : ∀ l, l = i ∨ l = j → (E.normal.range a).lower (.inr (.inl l)) = some 0)
    (hup : ∀ l, l = i ∨ l = j → (E.normal.range a).upper (.inr (.inl l)) = none)
    (G : Set Ω) (hG : MeasurableSet G) (z : ℝ) (Klo Khi Rlo Rhi : Fin (N a) → ℝ)
    (b d ε : ℝ)
    (hfirst : ∀ ω ∈ G, FirstCaptureBudget E a H ω i j z Klo Khi Rlo Rhi b d)
    (hreturn : ∀ ω ∈ G, ∀ t₀ ∈ Icc (0 : ℝ) d,
      ((nativeClock E a H ω true).search 0).event = some (t₀, i) →
      ReleaseBudget E a H ω i t₀)
    (hprob : 1 - ε ≤ μ.real G)
    (hε : ε <
      (1 + (⌊((H : ℝ) - d) / (E.observed.member a).pause true⌋₊ : ℝ)) /
      ((1 + (⌊((H : ℝ) - d) / (E.observed.member a).pause true⌋₊ : ℝ)) +
        (1 + (⌊(H : ℝ) / (E.observed.member a).pause true⌋₊ : ℝ)))) :
    (1 + (⌊((H : ℝ) - d) / (E.observed.member a).pause true⌋₊ : ℝ)) * (1 - ε) -
        (1 + (⌊(H : ℝ) / (E.observed.member a).pause true⌋₊ : ℝ)) * ε ≤
      ∫ ω, ((nativeSelectionCount E a H ω i : ℝ) - nativeSelectionCount E a H ω j) ∂μ ∧
    0 < ∫ ω, ((nativeSelectionCount E a H ω i : ℝ) - nativeSelectionCount E a H ω j) ∂μ := by
  let nstar : ℝ := 1 + (⌊((H : ℝ) - d) / (E.observed.member a).pause true⌋₊ : ℝ)
  let Nstar : ℝ := 1 + (⌊(H : ℝ) / (E.observed.member a).pause true⌋₊ : ℝ)
  have hn : 0 < nstar := by dsimp [nstar]; positivity
  have hN : 0 < Nstar := by dsimp [Nstar]; positivity
  have hg : ∀ᵐ ω ∂μ, ω ∈ G → nstar ≤
      (nativeSelectionCount E a H ω i : ℝ) - nativeSelectionCount E a H ω j := by
    filter_upwards [native_first_capture E a H i j hlo hup,
      native_repeated_examination E a H i] with ω hf hr hω
    have C := hfirst ω hω
    obtain ⟨t₀, ht, he⟩ := hf z Klo Khi Rlo Rhi b d C
    obtain ⟨_, hc, hj, _⟩ := hr t₀ he (by rw [C.no_old_pulse i]; simpa using ht.1)
      (hreturn ω hω t₀ ht he)
    rw [hc, hj j C.distinct, Nat.cast_zero, sub_zero, Nat.cast_add, Nat.cast_one]
    dsimp only [nstar]
    apply add_le_add_right
    exact_mod_cast Nat.floor_le_floor (div_le_div_of_nonneg_right (by linarith [ht.2])
      (E.observed.pause_positive a true).le)
  have hb : ∀ᵐ ω ∂μ, -Nstar ≤
      (nativeSelectionCount E a H ω i : ℝ) - nativeSelectionCount E a H ω j :=
    .of_forall fun ω ↦ by
      have hc : (nativeSelectionCount E a H ω j : ℝ) ≤ Nstar := by
        dsimp [Nstar]
        exact_mod_cast native_count_cap E a H ω j
      have hi := Nat.cast_nonneg (α := ℝ) (nativeSelectionCount E a H ω i)
      linarith
  have hh := bounded_failure_mean hG
    ((native_count_integrable E a H i).sub (native_count_integrable E a H j))
    (show 0 ≤ nstar + Nstar by positivity) hb hg hprob
  refine ⟨hh, lt_of_lt_of_le ?_ hh⟩
  have he : ε * (nstar + Nstar) < nstar :=
    (lt_div_iff₀ (by positivity : 0 < nstar + Nstar)).mp hε
  nlinarith

end
end MindFormal.CompanionAttention
