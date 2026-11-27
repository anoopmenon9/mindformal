/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/
import MindFormal.Run.A1647OwnNoiseCover.NativeRun
import MindFormal.Run.A771GlobalWellPosed.Push
import MindFormal.Run.GroupsWorld.FiniteAdmission
import MindFormal.Tools.A699Shared.PredictableSections

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A1647OwnNoiseCover.G01

noncomputable section

open Set Filter MeasureTheory ProbabilityTheory GroupsWorld ItoFiltration
  A771GlobalWellPosed StateMindData
open MathFin.ItoIntegralL2 (timeMeasure)
open scoped NNReal ENNReal

variable {Ω J : Type*} [mΩ : MeasurableSpace Ω] [Fintype J]
  {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]
  {G : EquationGround Ω J} {I : EquationInstance N n T Λ J}
  (S : EquationStart G N n T Λ) (A : InstanceAdmission I)
  (hG : CompletedEquationGround G) (U : ConstructedWorld I G)

local instance : IsProbabilityMeasure G.μ := G.probability

abbrev basis (G : EquationGround Ω J) : BrownianFiltration G.μ G.filtration G.brownian :=
  ⟨G.isBrownian, G.adapted, G.joint_independent, G.future_independent⟩

abbrev path := globalRun S A hG U
abbrev continuousPath := globalRun_continuous S A hG U
abbrev adaptedPath := globalRun_adapted S A hG U
abbrev level (k : ℕ) := runLevel S A hG U k k
abbrev exit (k : ℕ) := ownExit (level S A hG U k) (continuousPath S A hG U)
abbrev cutoff (k : ℕ) (ω : Ω) : ℝ≥0 :=
  (min (k : WithTop ℝ≥0) (exit S A hG U k ω)).untopA

theorem coe_cutoff (k : ℕ) (ω : Ω) :
    (cutoff S A hG U k ω : WithTop ℝ≥0) = min (k : WithTop ℝ≥0) (exit S A hG U k ω) := by
  have hn : min (k : WithTop ℝ≥0) (exit S A hG U k ω) ≠ ⊤ :=
    ne_top_of_le_ne_top (by simp) (min_le_left _ _)
  obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.mp hn
  unfold cutoff
  rw [← ht]
  rfl

theorem cutoff_le (k : ℕ) (ω : Ω) : cutoff S A hG U k ω ≤ k :=
  WithTop.coe_le_coe.mp ((coe_cutoff S A hG U k ω).le.trans (min_le_left _ _))

theorem cutoff_exit (k : ℕ) (ω : Ω) :
    (cutoff S A hG U k ω : WithTop ℝ≥0) ≤ exit S A hG U k ω :=
  (coe_cutoff S A hG U k ω).le.trans (min_le_right _ _)

variable [G.filtration.IsRightContinuous]

theorem cutoff_stopping (k : ℕ) :
    IsStoppingTime G.filtration (fun ω ↦ (cutoff S A hG U k ω : WithTop ℝ≥0)) := by
  apply isStoppingTime_of_measurableSet_lt_of_isRightContinuous
  intro t
  have hS : MeasurableSet[G.filtration.predictable]
      (stopSet (fun ω ↦ (cutoff S A hG U k ω : WithTop ℝ≥0))) := by
    have he : stopSet (fun ω ↦ (cutoff S A hG U k ω : WithTop ℝ≥0)) =
        stopSet (fun _ ↦ (k : WithTop ℝ≥0)) ∩ stopSet (exit S A hG U k) := by
      ext z
      change (z.1 : WithTop ℝ≥0) ≤ (cutoff S A hG U k z.2 : WithTop ℝ≥0) ↔ _
      rw [coe_cutoff]
      exact le_min_iff
    rw [he]
    exact (measurableSet_stopSet (isStoppingTime_const G.filtration (k : ℝ≥0))).inter
      (measurableSet_stopSet_ownExit _ (continuousPath S A hG U) (adaptedPath S A hG U))
  have hp : IsStronglyPredictable G.filtration
      (fun t ω ↦ (stopSet (fun ω ↦ (cutoff S A hG U k ω : WithTop ℝ≥0))).indicator
        (fun _ ↦ (1 : ℝ)) (t, ω)) :=
    stronglyMeasurable_const.indicator hS
  have ht : {ω | (cutoff S A hG U k ω : WithTop ℝ≥0) < t} =
      {ω | (stopSet (fun ω ↦ (cutoff S A hG U k ω : WithTop ℝ≥0))).indicator
        (fun _ ↦ (1 : ℝ)) (t, ω) = 0} := by
    ext ω
    simp only [mem_ofPred_eq, Set.indicator, stopSet]
    split_ifs <;> simp_all [not_le, not_lt.mpr]
  rw [ht]
  exact (hp.stronglyAdapted t).measurable (measurableSet_singleton 0)

omit [G.filtration.IsRightContinuous] in
/-- Both G01 clock records use the literal whole path and the native priority. -/
abbrev records (H : ℝ≥0) (ω : Ω) : ClockHistories N :=
  procRecords I.reads I.pause A.pause_positive (continuousPath S A hG U) H ω

omit [G.filtration.IsRightContinuous] in
abbrev input (t : ℝ≥0) (ω : Ω) : Fin N → ℝ :=
  strictPastInput U.world t (records S A hG U ⌈t⌉₊ ω false).val ω

omit [G.filtration.IsRightContinuous] in
abbrev pulse (t : ℝ≥0) (ω : Ω) : Fin N → ℝ :=
  historyPulse (I.pause true) (records S A hG U ⌈t⌉₊ ω true).val t

omit [G.filtration.IsRightContinuous] in
theorem native_prefix {s H : ℝ≥0} (hs : s ≤ H) (ω : Ω) :
    strictPastInput U.world s (records S A hG U H ω false).val ω = input S A hG U s ω ∧
      historyPulse (I.pause true) (records S A hG U H ω true).val s = pulse S A hG U s ω := by
  have hpast (K : ℝ≥0) (hk : s ≤ K) :
      actionPast (s : ℝ) ((records S A hG U K ω false).val) =
        actionPast (s : ℝ) ((records S A hG U s ω false).val) := by
    change actionPast (s : ℝ) (procRecord _ _ _ _ K ω false) =
      actionPast (s : ℝ) (procRecord _ _ _ _ s ω false)
    rw [procRecord_le I.reads I.pause A.pause_positive (continuousPath S A hG U) hk]
    exact (actionPast_censorHistory (pathRecord_chronological _ _ _ _ _ _) le_rfl).symm
  have hpulse (K : ℝ≥0) (hk : s ≤ K) :
      historyPulse (I.pause true) ((records S A hG U K ω true).val) s =
        historyPulse (I.pause true) ((records S A hG U s ω true).val) s := by
    change historyPulse _ (procRecord _ _ _ _ K ω true) s =
      historyPulse _ (procRecord _ _ _ _ s ω true) s
    rw [procRecord_le I.reads I.pause A.pause_positive (continuousPath S A hG U) hk]
    exact (historyPulse_censorHistory _ _ le_rfl (pathRecord_chronological _ _ _ _ _ _)).symm
  exact ⟨strictPastInput_causal _ _ _ _ _ ((hpast H hs).trans
    (hpast _ (Nat.le_ceil s)).symm), (hpulse H hs).trans (hpulse _ (Nat.le_ceil s)).symm⟩

omit [G.filtration.IsRightContinuous] in
theorem input_progressive : Progressive G.filtration (input S A hG U) := by
  intro H
  let k := ⌈H⌉₊
  have he : (fun p : Iic H × Ω ↦ input S A hG U p.1 p.2) =
      fun p ↦ A771GlobalWellPosed.rawInput (level S A hG U k)
        (continuousPath S A hG U) p.1 p.2 := by
    funext p
    exact ((native_prefix S A hG U (p.1.2.trans (Nat.le_ceil H)) p.2).1).symm
  rw [he]
  exact progressive_rawInput _ (continuousPath S A hG U) (adaptedPath S A hG U) H

omit [G.filtration.IsRightContinuous] in
theorem input_locallyBounded : ∀ᵐ ω ∂G.μ, ∀ H : ℝ≥0, ∃ M : ℝ,
    ∀ s ≤ H, ‖input S A hG U s ω‖ ≤ M := by
  filter_upwards [U.causal.common_bound] with ω hb H
  obtain ⟨M, _, hm⟩ := hb (records S A hG U H ω false).val
    (records S A hG U H ω false).property H H.coe_nonneg
  refine ⟨M, fun s hs ↦ ?_⟩
  rw [← (native_prefix S A hG U hs ω).1]
  exact hm s ⟨s.coe_nonneg, hs⟩

omit [G.filtration.IsRightContinuous] in
/-- The diagonal sequence of G01 horizons and radii exhausts every finite time. -/
theorem coverage :
    ∀ᵐ ω ∂G.μ, ∀ H : ℝ≥0, ∃ k : ℕ, H ≤ cutoff S A hG U k ω := by
  filter_upwards [exits_recede S A hG U (continuousPath S A hG U)] with ω he H
  let K := ⌈H⌉₊
  obtain ⟨r, hr⟩ := he K
  let k := max K r
  have hk : (K : ℝ≥0) ≤ (k : ℝ≥0) := by exact_mod_cast le_max_left K r
  have hx := hr k (le_max_right K r)
  refine ⟨k, (Nat.le_ceil H).trans (WithTop.coe_le_coe.mp ?_)⟩
  rw [coe_cutoff]
  refine le_min (WithTop.coe_le_coe.mpr hk) (le_min (hx.trans (min_le_left _ _)) ?_)
  let M := runLevel S A hG U K k
  have hc := (le_clampExit_iff_input M (continuousPath S A hG U)).mp
    (hx.trans (min_le_right _ _))
  apply (le_clampExit_iff_input _ (continuousPath S A hG U)).mpr
  filter_upwards [hc] with s hs hmem
  have h₁ := (native_prefix S A hG U (hmem.2.trans hk) ω).1
  have h₂ := (native_prefix S A hG U hmem.2 ω).1
  change ‖strictPastInput U.world s (records S A hG U k ω false).val ω‖ ≤ (k : ℝ≥0)
  rw [h₁, ← h₂]
  exact hs hmem

end
end MindFormal.A1647OwnNoiseCover.G01
