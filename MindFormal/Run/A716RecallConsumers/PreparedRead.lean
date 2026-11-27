/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/

import MindFormal.Run.A716RecallConsumers.ProbeChart
import MindFormal.Run.A716RecallConsumers.ProbeEnergy
import MindFormal.Run.A716RecallConsumers.NativeEndpoints
import MindFormal.Tools.A716RecallConsumers.HistoryPassage

/-! The prepared native probability, its two endpoints and protected margins. -/
set_option backward.isDefEq.respectTransparency false
namespace MindFormal.A716RecallConsumers
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld GivenCompleteHistory A699Shared
open scoped NNReal ENNReal BigOperators

def endpointAllowance (H l z εY εtot pref : ℝ) : ℝ :=
  min 1 (εtot + max (reflectedPassage H (max (l - εY) 0) z - pref)
    (pref - reflectedPassage H (l + εY) z))

/-- All comparisons use the very same probability and its computed endpoints. -/
structure ReadBand (p pref H l z εY εtot : ℝ) : Prop where
  lower : max 0 (reflectedPassage H (l + εY) z - εtot) ≤ p
  upper : p ≤ min 1 (reflectedPassage H (max (l - εY) 0) z + εtot)
  error : |p - pref| ≤ endpointAllowance H l z εY εtot pref
  criterion : ∀ θ, θ + endpointAllowance H l z εY εtot pref < pref → θ < p
  failure : ∀ θ, pref + endpointAllowance H l z εY εtot pref < θ → p < θ
  comparison : ∀ p₂ r₂ Δ₂, |p₂ - r₂| ≤ Δ₂ →
    endpointAllowance H l z εY εtot pref + Δ₂ < r₂ - pref → p < p₂

theorem readBand_of_endpoints {p pref H l z εY εtot : ℝ}
    (hp : p ∈ Icc 0 1) (href : pref ∈ Icc 0 1)
    (hlo : max 0 (reflectedPassage H (l + εY) z - εtot) ≤ p)
    (hhi : p ≤ min 1 (reflectedPassage H (max (l - εY) 0) z + εtot)) :
    ReadBand p pref H l z εY εtot := by
  have he := probability_allowance hp href hlo hhi
  exact ⟨hlo, hhi, he, fun θ h ↦ protected_criterion he h,
    fun θ h ↦ protected_failure he h, fun _ _ _ h₂ h ↦ protected_direction he h₂ h⟩

theorem loading_allocation {ν χ α δ H ε : ℝ}
    (hν : 0 < ν) (hα : 0 < α) (hχ : Real.sqrt (2 * ν) * α < χ)
    (hδ : 0 < δ) (hH : 0 < H) (hε : 0 < ε) (hε₁ : ε < 1) :
    let b := calibratedLoadingConstant ν χ α * δ * Real.sqrt (2 * H * Real.log (2 / ε))
    0 < b ∧ calibratedFailureAllowance ν χ α δ H b ≤ ε := by
  have hm : 0 < calibratedMarginRoot ν χ α :=
    Real.sqrt_pos.mpr (calibrated_margin hν.le hα.le hχ).2
  have hΓ : 0 < calibratedLoadingConstant ν χ α := by
    unfold calibratedLoadingConstant
    positivity
  obtain ⟨hb, he⟩ := gaussian_tail_allocation (mul_pos hΓ hδ) hH hε hε₁
  refine ⟨hb, ?_⟩
  simp only [calibratedFailureAllowance, ne_of_gt hδ, ite_false, calibratedLoadingFailure]
  rw [show 2 * ((calibratedLoadingConstant ν χ α * δ) ^ 2 * H) =
    2 * (calibratedLoadingConstant ν χ α * δ) ^ 2 * H by ring, he]
  exact min_le_right _ _

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Finite J] [DecidableEq J]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  {E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB}
  {a : A} {s H : ℝ≥0}

namespace PreparationData
variable (P : PreparationData E a s)
  (C : ProbeControls (elapsedExperiment E s) a H (P.reference s) P.δprep)

theorem read_band (i : Fin (N a)) (j₀ : J) {χ α b : ℝ}
    (hα : 0 < α) (hχ : Real.sqrt (2 * (E.observed.member a).activity.ν) * α < χ)
    (hc : NativeCalibration (elapsedExperiment E s) a i χ α j₀) (hH : 0 < H)
    (hψ : ∀ z, (E.observed.member a).transform.ψ z = max z 0)
    (hb : 0 ≤ b) (hbpos : 0 < (P.probeData C).δT → 0 < b) :
    let D := P.probeData C
    let ν := (E.observed.member a).activity.ν
    let T := D.refTarget i
    let l := calibratedLength ν χ T α
    let z := calibratedTransform ν χ T (min (D.xstar i) α)
    let εY := calibratedDistanceAllowance ν χ α P.δprep D.δT H b
    let εtot := min 1 (D.εenv + calibratedFailureAllowance ν χ α D.δT H b)
    ReadBand (nativeRecall E a s H i α) (historyPassage ν χ α T (D.xstar i) H)
      H l z εY εtot := by
  obtain ⟨hl, hu⟩ := P.prepared_bracket C i j₀ hα hχ hc hH hψ hb hbpos
  have hpref := history_reference_probability (hB.brownian j₀)
    (E.observed.member a).activity.ν_pos hα.le hχ
    ((P.probeData C).refTarget_nonneg i) ((P.probeData C).xstar_nonneg i) H
  apply readBand_of_endpoints ⟨measureReal_nonneg, measureReal_le_one⟩ _ hl hu
  rw [← hpref]
  exact ⟨measureReal_nonneg, measureReal_le_one⟩

variable [Fintype J]

/-- A constructed preparation/probe conclusion. Its inputs contain primitive
faces and loading budgets, never a supplied state or probability enclosure. -/
structure PreparedConclusion : Prop where
  preparation : ∃ good : Set Ω, MeasurableSet good ∧ μ.real goodᶜ ≤ P.εprep ∧
    ∀ ω ∈ good, (s : WithTop ℝ≥0) < P.stop ω ∧
      ∀ t ≤ s, ‖memoryState E a t ω - P.reference t ∘ memoryIndex‖ ≤ P.δprep
  probe : let D := P.probeData C
    ∃ good : Set Ω, MeasurableSet good ∧ μ.real goodᶜ ≤ D.εenv ∧
      (∀ ω ∈ good, ∀ i, |activity (elapsedExperiment E s).observed a 0 ω i - D.xstar i| ≤ D.δ₀) ∧
      ∀ᵐ ω ∂μ, ω ∈ good → ∀ t ≤ H,
        (∀ i j, |mindRelation ((elapsedExperiment E s).observed.path a t ω) i j -
          D.Wstar i j| ≤ D.δW) ∧
        (∀ i, |activity (elapsedExperiment E s).observed a t ω i - D.xstar i| ≤ D.δx i) ∧
        (∀ i l, |mindTrace ((elapsedExperiment E s).observed.path a t ω) i l -
          D.rstar i l| ≤ D.δr l) ∧
        ∀ i, |completeRawInput (elapsedExperiment E s) a t ω i - D.Istar i| ≤ D.δI i
  probe_no_exit : let D := P.probeData C
    ∃ good : Set Ω, MeasurableSet good ∧ 1 - D.εenv ≤ μ.real good ∧
      ∀ ω ∈ good, (H : WithTop ℝ≥0) < D.stop ω ∧
        ∀ t ≤ H, D.InBox ((elapsedExperiment E s).observed.path a t ω)
  target : ∀ i, (P.probeData C).refTarget i =
    normalizedTarget (E.observed.member a).activity.σ (E.observed.member a).activity.g
      (assembledInputs (E.observed.member a).drift C.drive 0 (P.reference s)) i
  positive : ∀ (i : Fin (N a)) (j₀ : J) (χ α b : ℝ),
    0 < α → Real.sqrt (2 * (E.observed.member a).activity.ν) * α < χ →
    NativeCalibration (elapsedExperiment E s) a i χ α j₀ → 0 < H →
    0 ≤ b → (0 < (P.probeData C).δT → 0 < b) →
    let D := P.probeData C
    let ν := (E.observed.member a).activity.ν
    ReadBand (nativeRecall E a s H i α) (historyPassage ν χ α (D.refTarget i) (D.xstar i) H)
      H (calibratedLength ν χ (D.refTarget i) α)
      (calibratedTransform ν χ (D.refTarget i) (min (D.xstar i) α))
      (calibratedDistanceAllowance ν χ α P.δprep D.δT H b)
      (min 1 (D.εenv + calibratedFailureAllowance ν χ α D.δT H b))
  zero_error : ∀ ν χ α b, (P.probeData C).δT = 0 →
    calibratedFailureAllowance ν χ α (P.probeData C).δT H b = 0
  chart : ∀ (i : Fin (N a)) (j₀ : J) (χ α b : ℝ),
    0 < α → Real.sqrt (2 * (E.observed.member a).activity.ν) * α < χ →
    NativeCalibration (elapsedExperiment E s) a i χ α j₀ → 0 < H →
    0 ≤ b → (0 < (P.probeData C).δT → 0 < b) → (P.probeData C).ChartBand i χ α b
  energy : ∀ (i : Fin (N a)) (j₀ : J) (χ α : ℝ),
    0 < α → Real.sqrt (2 * (E.observed.member a).activity.ν) * α < χ →
    NativeCalibration (elapsedExperiment E s) a i χ α j₀ → 0 < H →
      (P.probeData C).EnergyBand i χ α
  allocation : ∀ χ α ε, 0 < α →
    Real.sqrt (2 * (E.observed.member a).activity.ν) * α < χ →
    0 < (P.probeData C).δT → 0 < H → 0 < ε → ε < 1 →
    let ν := (E.observed.member a).activity.ν
    let b := calibratedLoadingConstant ν χ α * (P.probeData C).δT *
      Real.sqrt (2 * H * Real.log (2 / ε))
    0 < b ∧ calibratedFailureAllowance ν χ α (P.probeData C).δT H b ≤ ε
  zero_threshold : ∀ i, nativeRecall E a s H i 0 = 1
  zero_deadline : ∀ i α, nativeRecall E a s 0 i α =
    μ.real {ω | α ≤ activity E.observed a s ω i}
  aware : ∀ i α, (∀ᵐ ω ∂μ, α ≤ activity E.observed a s ω i) → nativeRecall E a s H i α = 1
  direct_zero_preparation : s = 0 → ∀ ω,
    ‖memoryState E a s ω - P.reference s ∘ memoryIndex‖ ≤ P.ε₀

theorem prepared_conclusion (hψ : ∀ z, (E.observed.member a).transform.ψ z = max z 0) :
    P.PreparedConclusion C := by
  refine ⟨P.native_event, (P.probeData C).input_event, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    nativeRecall_zero E a s H, nativeRecall_deadline_zero E a s,
    fun i α h ↦ nativeRecall_aware E a s H i h, ?_⟩
  · obtain ⟨good, hm, _, hmass, hg⟩ := (P.probeData C).native_event
    exact ⟨good, hm, hmass, fun ω hω ↦ ⟨(hg ω hω).2.1,
      fun t ht ↦ ((hg ω hω).2.2 t ht).1⟩⟩
  · intro i
    simpa only [probeData, elapsedExperiment, elapsedObserved_member] using
      C.ofEntry_target P.entryEvent P.entryEvent_measurable P.εprep
        P.entryEvent_mass P.entryEvent_error
        (by simpa only [elapsedExperiment, elapsedObserved_member] using hψ) i
  · intro i j₀ χ α b hα hχ hc hH hb hbp
    exact P.read_band C i j₀ hα hχ hc hH hψ hb hbp
  · intro ν χ α b he
    simp only [he, calibratedFailureAllowance, ite_true]
  · intro i j₀ χ α b hα hχ hc hH hb hbp
    exact (P.probeData C).chart_event i j₀ hα
      (by simpa only [elapsedExperiment, elapsedObserved_member] using hχ) hc hH
      (by simpa only [elapsedExperiment, elapsedObserved_member] using hψ) hb hbp
  · intro i j₀ χ α hα hχ hc hH
    exact (P.probeData C).energy_event i j₀ hα
      (by simpa only [elapsedExperiment, elapsedObserved_member] using hχ) hc hH
      (by simpa only [elapsedExperiment, elapsedObserved_member] using hψ)
  · intro χ α ε hα hχ hδ hH hε hε₁
    exact loading_allocation (E.observed.member a).activity.ν_pos hα hχ hδ hH hε hε₁
  · intro hs ω
    subst s
    exact P.initial ω

end PreparationData
end
end MindFormal.A716RecallConsumers
