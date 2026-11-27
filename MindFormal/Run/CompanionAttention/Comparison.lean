/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/
import MindFormal.Run.CompanionAttention.ActionLatency
import MindFormal.Tools.CompanionAttention.UniformResponse

/-! The paired comparison is read from the second literal native V act.
The preparation act is the printed route premise; the next release and
the winning comparison label are then proved from the native search. -/
set_option backward.isDefEq.respectTransparency false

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

theorem native_action_clock_score (a : A) (H : ℝ≥0) (ω : Ω) (t : ℝ)
    (ht : t ∈ Icc (0 : ℝ) H) (i : Fin (N a)) :
    (E.observed.member a).reads.scores false
        ((retractPath (processPath (E.observed.continuous a) H ω)).IccExtend
          H.coe_nonneg t) i = nativeOutput E a ω i t.toNNReal := by
  rw [ContinuousMap.coe_IccExtend, Set.IccExtend_of_mem H.coe_nonneg _ ht]
  rfl

def heavierResponses (a : A) (H : ℝ≥0) (i : Fin (N a)) : Set Ω :=
  {ω | ((E.observed.records H ω a false).val.val 1).2 = Sum.inl i}

theorem heavier_response_record (a : A) (H : ℝ≥0) (ω : Ω) (i : Fin (N a)) :
    ω ∈ heavierResponses E a H i ↔
      ∃ t, ((nativeClock E a H ω false).search 1).event = some (t, i) := by
  change (((E.observed.records H ω a false).val.val 1).2 = Sum.inl i) ↔ _
  rw [native_clock_record]
  cases he : ((nativeClock E a H ω false).search 1).event with
  | none => simp [emptyActionSlot]
  | some p =>
    rcases p with ⟨t, j⟩
    simp

theorem heavier_responses_measurable (a : A) (H : ℝ≥0) (i : Fin (N a)) :
    MeasurableSet (heavierResponses E a H i) := by
  have hr := (E.observed.measurable_records H).mono (ℱ.le H) le_rfl
  exact (measurableSet_singleton (Sum.inl i)).preimage
    (((measurable_pi_apply 1).comp (measurable_subtype_coe.comp
      (measurable_subtype_coe.comp ((measurable_pi_apply false).comp
        ((measurable_pi_apply a).comp hr))))).snd)

structure ComparisonBudget (a : A) (H : ℝ≥0) (ω : Ω) (i j : Fin (N a))
    (d KH KL zH zL e₀ dT b : ℝ) : Prop where
  distinct : i ≠ j
  free : E.observed.release a ω false = 0
  preparation : ∃ p, ((nativeClock E a H ω false).search 0).event = some (0, p)
  release : d = (E.observed.member a).pause false
  horizon : d ≤ H
  target_high : 0 ≤ KH
  target_low : 0 ≤ KL
  initial_error_nonnegative : 0 ≤ e₀
  target_error_nonnegative : 0 ≤ dT
  noise_nonnegative : 0 ≤ b
  start_high : |mindActivity (E.observed.path a 0 ω) i - zH| ≤ e₀
  start_low : |mindActivity (E.observed.path a 0 ω) j - zL| ≤ e₀
  targets_high : ∀ t ∈ Icc (0 : ℝ) H,
    |GivenCompleteHistory.target E.observed a t.toNNReal ω i - KH| ≤ dT
  targets_low : ∀ t ∈ Icc (0 : ℝ) H,
    |GivenCompleteHistory.target E.observed a t.toNNReal ω j - KL| ≤ dT
  noise_high : ∀ t ∈ Icc (0 : ℝ) H,
    |CountableScopeRepair.CompleteProjection.coordinateInnovation E a
      (.inr (.inl i)) t.toNNReal ω| ≤ b
  noise_low : ∀ t ∈ Icc (0 : ℝ) H,
    |CountableScopeRepair.CompleteProjection.coordinateInnovation E a
      (.inr (.inl j)) t.toNNReal ω| ≤ b
  enabled_high : (E.observed.member a).reads.outputs i = true
  enabled_low : (E.observed.member a).reads.outputs j = true
  output_high : nativeOutput E a ω i d.toNNReal =
    mindActivity (E.observed.path a d.toNNReal ω) i
  output_low : nativeOutput E a ω j d.toNNReal =
    mindActivity (E.observed.path a d.toNNReal ω) j
  qualifies_high : (E.observed.member a).reads.actionBar + (e₀ + 4 * b + dT) ≤
    referenceActivity (E.observed.member a).activity.ν KH zH d
  qualifies_low : (E.observed.member a).reads.actionBar + (e₀ + 4 * b + dT) ≤
    referenceActivity (E.observed.member a).activity.ν KL zL d
  rivals : ∀ l, l ≠ i → l ≠ j →
    nativeOutput E a ω l d.toNNReal <
      min (nativeOutput E a ω i d.toNNReal) (nativeOutput E a ω j d.toNNReal)

theorem native_comparison_sign (a : A) (H : ℝ≥0) (i j : Fin (N a))
    (hlo : ∀ l, l = i ∨ l = j → (E.normal.range a).lower (.inr (.inl l)) = some 0)
    (hup : ∀ l, l = i ∨ l = j → (E.normal.range a).upper (.inr (.inl l)) = none) :
    ∀ᵐ ω ∂μ, ∀ d KH KL zH zL e₀ dT b,
      ComparisonBudget E a H ω i j d KH KL zH zL e₀ dT b →
      let R := Real.exp (-(E.observed.member a).activity.ν * d) * (zH - zL) +
        (1 - Real.exp (-(E.observed.member a).activity.ν * d)) * (KH - KL)
      (2 * (e₀ + 4 * b + dT) < R → ω ∈ heavierResponses E a H i) ∧
      (ω ∈ heavierResponses E a H i → -2 * (e₀ + 4 * b + dT) ≤ R) := by
  filter_upwards [native_reference_error E a i H (hlo i (Or.inl rfl)) (hup i (Or.inl rfl)),
    native_reference_error E a j H (hlo j (Or.inr rfl)) (hup j (Or.inr rfl))]
    with ω hi hj d KH KL zH zL e₀ dT b C
  dsimp only
  have hd : 0 ≤ d := C.release ▸ (E.observed.pause_positive a false).le
  have hdt : d ∈ Icc (0 : ℝ) H := ⟨hd, C.horizon⟩
  have hh := abs_le.mp (hi KH zH e₀ dT b C.target_high C.initial_error_nonnegative
    C.target_error_nonnegative C.noise_nonnegative C.start_high C.targets_high C.noise_high d hdt)
  have hl := abs_le.mp (hj KL zL e₀ dT b C.target_low C.initial_error_nonnegative
    C.target_error_nonnegative C.noise_nonnegative C.start_low C.targets_low C.noise_low d hdt)
  let S := nativeClock E a H ω false
  obtain ⟨p, hp⟩ := C.preparation
  have hrelease : S.release 1 = d := by
    rw [show (1 : ℕ) = 0 + 1 from rfl, S.next_release 0 0 p hp, zero_add, C.release]
  have hguard (l : Fin (N a)) (hen : (E.observed.member a).reads.outputs l = true)
      (hout : nativeOutput E a ω l d.toNNReal = mindActivity (E.observed.path a d.toNNReal ω) l)
      (hqual : (E.observed.member a).reads.actionBar ≤
        mindActivity (E.observed.path a d.toNNReal ω) l) :
      0 ≤ residualGuard (E.observed.release a ω false)
        (fun u ↦ (E.observed.member a).reads.guards false
          ((retractPath (processPath (E.observed.continuous a) H ω)).IccExtend
            H.coe_nonneg u)) d l := by
    rw [native_action_clock_guard E a H ω d hdt, native_action_guard, hen,
      ite_eq_left rfl, hout, C.free]
    exact le_min (sub_nonneg.mpr hqual) (by simpa using hd)
  have hgi := hguard i C.enabled_high C.output_high (by linarith [C.qualifies_high])
  have hgj := hguard j C.enabled_low C.output_low (by linarith [C.qualifies_low])
  have hchoose (l o : Fin (N a)) (_hlo' : l ≠ o)
      (hqual : 0 ≤ residualGuard (E.observed.release a ω false)
        (fun u ↦ (E.observed.member a).reads.guards false
          ((retractPath (processPath (E.observed.continuous a) H ω)).IccExtend H.coe_nonneg u)) d l)
      (hpair : nativeOutput E a ω o d.toNNReal < nativeOutput E a ω l d.toNNReal)
      (hother : ∀ q, q ≠ l → q ≠ o →
        nativeOutput E a ω q d.toNNReal < nativeOutput E a ω l d.toNNReal) :
      (S.search 1).event = some (d, l) := by
    rw [← hrelease]
    apply search_at_release (S.search 1) l
    · simpa only [hrelease] using C.horizon
    · simpa only [hrelease] using hqual
    · intro q hql _
      rw [hrelease, native_action_clock_score E a H ω d hdt,
        native_action_clock_score E a H ω d hdt]
      by_cases hqo : q = o
      · simpa only [hqo] using hpair
      · exact hother q hql hqo
  have hdiff : referenceActivity (E.observed.member a).activity.ν KH zH d -
      referenceActivity (E.observed.member a).activity.ν KL zL d =
      Real.exp (-(E.observed.member a).activity.ν * d) * (zH - zL) +
        (1 - Real.exp (-(E.observed.member a).activity.ν * d)) * (KH - KL) := by
    dsimp [referenceActivity]
    ring
  constructor
  · intro hpos
    have hw : nativeOutput E a ω j d.toNNReal < nativeOutput E a ω i d.toNNReal := by
      rw [C.output_low, C.output_high]
      linarith
    apply (heavier_response_record E a H ω i).mpr
    exact ⟨d, hchoose i j C.distinct hgi hw
      (fun q hqi hqj ↦ (C.rivals q hqi hqj).trans_le (min_le_left _ _))⟩
  · intro hheavy
    by_contra! hneg
    have hw : nativeOutput E a ω i d.toNNReal < nativeOutput E a ω j d.toNNReal := by
      rw [C.output_high, C.output_low]
      linarith
    have he := hchoose j i C.distinct.symm hgj hw
      (fun q hqj hqi ↦ (C.rivals q hqi hqj).trans_le (min_le_right _ _))
    obtain ⟨t, ht⟩ := (heavier_response_record E a H ω i).mp hheavy
    have hij := (Prod.ext_iff.mp (Option.some.inj (ht.symm.trans he))).2
    exact C.distinct hij

end
end MindFormal.CompanionAttention
