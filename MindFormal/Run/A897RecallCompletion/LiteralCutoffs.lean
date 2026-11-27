import MindFormal.Run.A897RecallCompletion.RecordRead

set_option linter.style.header false
set_option linter.style.longLine false
set_option backward.isDefEq.respectTransparency false

/-! The two CDF event implications are consequences of full native
coefficient, original-noise and eligible-output bounds. This interface
does not yet assemble those bounds from the whole acquired preparation. -/
namespace MindFormal.A897RecallCompletion
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld CompanionAttention CompanionBounds A881NativeBudgets
open scoped NNReal

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)

/-- A physical read contract, not a recall event or success propensity.
Starts may depend on the actual history; preparation-stratum durations
and inverse-cutoff parameters are fixed. Suppression concerns all native
eligible slots, including those after a failed or repeated answer. -/
structure ListPhaseBudget (a : A) (i : Fin (N a)) (D : ListPhaseModel)
    (remaining K p s : ℝ) (e : ℝ≥0) (ω : Ω) : Prop where
  rate : D.ν = (E.observed.member a).activity.ν
  bar : D.w = (E.observed.member a).reads.actionBar
  start : 12 ≤ s
  finish : e ≤ 32
  duration : (e : ℝ) - s = D.h
  pause_room : s + (E.observed.member a).pause false < e
  carry : E.observed.release a ω false ≤ s + (E.observed.member a).pause false
  input_positive : 0 < remaining + K * p
  enabled : (E.observed.member a).reads.outputs i = true
  initial : |activityPath E a i ω s - D.x| ≤ D.e₀
  targets : ∀ t ∈ Icc s (phaseStop (nativeClock E a e ω false) s),
    |targetPath E a i ω t - D.target remaining K p| ≤ D.dT
  noise : ∀ t ∈ Icc s (phaseStop (nativeClock E a e ω false) s),
    |innovationPath E a i ω t - innovationPath E a i ω s| ≤ D.bx
  output : ∀ t ∈ Icc s (phaseStop (nativeClock E a e ω false) s),
    nativeOutput E a ω i t.toNNReal = activityPath E a i ω t
  rivals : ∀ t ∈ Icc s (phaseStop (nativeClock E a e ω false) s),
    ∀ j, j ≠ i → nativeActionGuard E a ω j t.toNNReal < 0
  outside : ∀ k t, t ∈ Icc (12 : ℝ) 32 → eligibleSlot E a ω k t →
    t ∉ Icc s (e : ℝ) → nativeActionGuard E a ω i t.toNNReal < 0

/-- No desired recall implication is a premise here. The lower and
upper implications concern the complete literal distinct-word record,
not a hypothetical or reset candidate clock. -/
theorem native_literal_cutoffs (a : A) (word : Fin 12 → Fin (N a)) (j : Fin 12)
    (hlo : (E.normal.range a).lower (.inr (.inl (word j))) = some 0)
    (hup : (E.normal.range a).upper (.inr (.inl (word j))) = none) :
    ∀ᵐ ω ∂μ, ∀ (D : ListPhaseModel) (remaining K p s : ℝ) (e : ℝ≥0),
      ListPhaseBudget E a (word j) D remaining K p s e ω →
      (D.Z remaining ≤ K * p - D.Δ → ω ∈ literalRecall E a word j) ∧
      (ω ∈ literalRecall E a word j → D.Z remaining ≤ K * p + D.Δ) := by
  filter_upwards [native_list_phase E a (word j) hlo hup]
    with ω hω D remaining K p s e C
  have hs : 0 ≤ s := by linarith [C.start]
  have hinitial : D.x + (D.e₀ + D.dT + 4 * D.bx) < (E.observed.member a).reads.actionBar := by
    rw [← C.bar]
    exact D.initial_below
  have hphase := hω e C.finish s hs C.pause_room C.carry D.x (D.target remaining K p)
    D.e₀ D.dT D.bx D.e₀_nonnegative D.dT_nonnegative D.bx_nonnegative
    hinitial C.enabled C.initial C.targets C.noise C.output C.rivals
  have hcut := D.cutoff_implications remaining K p C.input_positive
  constructor
  · intro hz
    have hh := hcut.1 hz
    rw [C.rate, ← C.duration, C.bar] at hh
    obtain ⟨t, ht, hit⟩ := hphase.1 hh
    exact literalRecall_of_phase_event E a word j ω s e C.start C.finish _ t ht hit
  · intro hr
    have hf := literalRecall_first_phase E a word j ω s e C.start C.finish C.outside C.rivals hr
    have hh := hphase.2 hf
    apply hcut.2
    rw [C.rate, ← C.duration, C.bar]
    exact hh

end
end MindFormal.A897RecallCompletion
