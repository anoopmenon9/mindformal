import MindFormal.Run.A881RecallReports.Pool
import MindFormal.Run.A881RecallReports.Deadline
import MindFormal.Run.A881RecallReports.FirstDeadline

set_option linter.style.header false
set_option linter.style.longLine false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A881RecallReports
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld CompanionAttention CompanionBounds
open scoped NNReal

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)

def lowerShare (a : A) (Jlo Splus : ℝ) : ℝ :=
  max (Jlo / (Jlo + Splus) - (E.observed.member a).activity.g) 0

def upperShare (a : A) (Jhi Sminus : ℝ) : ℝ :=
  max (Jhi / (Jhi + Sminus) - (E.observed.member a).activity.g) 0

def latestRecall (a : A) (z Jlo Splus b : ℝ) : ℝ :=
  referenceLatency (E.observed.member a).activity.ν (lowerShare E a Jlo Splus) z
    ((E.observed.member a).reads.actionBar + 4 * b)

def earliestRecall (a : A) (z Jhi Sminus b D : ℝ) : ℝ :=
  if upperShare E a Jhi Sminus ≤ (E.observed.member a).reads.actionBar - 4 * b then D
  else min (referenceLatency (E.observed.member a).activity.ν
    (upperShare E a Jhi Sminus) z ((E.observed.member a).reads.actionBar - 4 * b)) D

/-- Printed sufficient input/pool and clock conditions, not a supplied
winner or a symmetric target tube. The useful retained setting links enter
the complete numerator bounds. -/
structure HighRecallGeometry (a : A) (i : Fin (N a)) (H : ℝ≥0) (k : ℕ)
    (s z Jlo Splus b : ℝ) (ω : Ω) : Prop where
  start : z ≤ activityPath E a i ω s
  prior : ∀ j < k, ∀ t q, ((nativeClock E a H ω false).search j).event = some (t, q) → t < s
  numerator_positive : 0 < Jlo
  numerator : ∀ t ∈ Icc s H, Jlo ≤ nativeNumerator E a ω t i
  other_pool : ∀ t ∈ Icc s H, nativeOtherPool E a i ω t ≤ Splus
  release_after : s ≤ (nativeClock E a H ω false).release k
  release_before : (nativeClock E a H ω false).release k ≤ s + latestRecall E a z Jlo Splus b
  carried_release : E.observed.release a ω false ≤ s + latestRecall E a z Jlo Splus b
  enabled : (E.observed.member a).reads.outputs i = true
  score : ∀ t ∈ Icc s H, nativeOutput E a ω i t.toNNReal = activityPath E a i ω t
  rivals : ∀ t ∈ Icc s H, ∀ j, j ≠ i → nativeActionGuard E a ω j t.toNNReal < 0

structure HighRecallPremises (a : A) (i : Fin (N a)) (H : ℝ≥0) (k : ℕ)
    (s z Jlo Splus b : ℝ) (ω : Ω) : Prop
    extends HighRecallGeometry E a i H k s z Jlo Splus b ω where
  noise : ∀ t ∈ Icc s H, |innovationPath E a i ω t - innovationPath E a i ω s| ≤ b

structure LowRecallGeometry (a : A) (i : Fin (N a)) (H : ℝ≥0) (k : ℕ)
    (s z Jhi Sminus b : ℝ) (ω : Ω) : Prop where
  start : activityPath E a i ω s ≤ z
  prior : ∀ j < k, ∀ t q, ((nativeClock E a H ω false).search j).event = some (t, q) → t < s
  pool_positive : 0 < Sminus
  numerator : ∀ t ∈ Icc s H, nativeNumerator E a ω t i ≤ Jhi
  other_pool : ∀ t ∈ Icc s H, Sminus ≤ nativeOtherPool E a i ω t
  release_after : s ≤ (nativeClock E a H ω false).release k
  enabled : (E.observed.member a).reads.outputs i = true
  score : ∀ t ∈ Icc s H, nativeOutput E a ω i t.toNNReal = activityPath E a i ω t
  rivals : ∀ t ∈ Icc s H, ∀ j, j ≠ i → nativeActionGuard E a ω j t.toNNReal < 0

structure LowRecallPremises (a : A) (i : Fin (N a)) (H : ℝ≥0) (k : ℕ)
    (s z Jhi Sminus b : ℝ) (ω : Ω) : Prop
    extends LowRecallGeometry E a i H k s z Jhi Sminus b ω where
  noise : ∀ t ∈ Icc s H, |innovationPath E a i ω t - innovationPath E a i ω s| ≤ b

/-- First native consumer of the independent full-pool envelopes. It
derives the actual high answer and the low deadline statistic, including
the no-response branch, before taking a bounded expectation. -/
theorem native_recall_comparison
    (aH aL : A) (iH : Fin (N aH)) (iL : Fin (N aL)) (H : ℝ≥0) (kH kL : ℕ)
    (s zH zL Jlo Splus Jhi Sminus bH bL ε : ℝ)
    (hHlo : (E.normal.range aH).lower (.inr (.inl iH)) = some 0)
    (hHup : (E.normal.range aH).upper (.inr (.inl iH)) = none)
    (hLlo : (E.normal.range aL).lower (.inr (.inl iL)) = some 0)
    (hLup : (E.normal.range aL).upper (.inr (.inl iL)) = none)
    (hs : 0 ≤ s) (hsH : s ≤ H) (hbH : 0 ≤ bH) (hbL : 0 ≤ bL)
    (hHbelow : zH < (E.observed.member aH).reads.actionBar + 4 * bH)
    (hHabove : (E.observed.member aH).reads.actionBar + 4 * bH < lowerShare E aH Jlo Splus)
    (hLbelow : zL < (E.observed.member aL).reads.actionBar - 4 * bL)
    (hhorizon : s + latestRecall E aH zH Jlo Splus bH ≤ H)
    (hgap : 0 < earliestRecall E aL zL Jhi Sminus bL ((H : ℝ) - s) -
      latestRecall E aH zH Jlo Splus bH)
    (G : Set Ω) (hG : MeasurableSet G) (hprob : 1 - ε ≤ μ.real G)
    (hgood : ∀ ω ∈ G,
      HighRecallPremises E aH iH H kH s zH Jlo Splus bH ω ∧
      LowRecallPremises E aL iL H kL s zL Jhi Sminus bL ω) :
    (∀ᵐ ω ∂μ, ω ∈ G →
      (∃ t ∈ Icc s (s + latestRecall E aH zH Jlo Splus bH),
        ((nativeClock E aH H ω false).search kH).event = some (t, iH)) ∧
      earliestRecall E aL zL Jhi Sminus bL ((H : ℝ) - s) ≤
        nativeDeadline E aL H kL s ω ∧
      (upperShare E aL Jhi Sminus ≤ (E.observed.member aL).reads.actionBar - 4 * bL →
        ((nativeClock E aL H ω false).search kL).event = none)) ∧
    (earliestRecall E aL zL Jhi Sminus bL ((H : ℝ) - s) -
      latestRecall E aH zH Jlo Splus bH) * (1 - ε) - ((H : ℝ) - s) * ε ≤
      ∫ ω, nativeFirstDeadline E aL iL H s ω - nativeFirstDeadline E aH iH H s ω ∂μ := by
  have hpath : ∀ᵐ ω ∂μ, ω ∈ G →
      (∃ t ∈ Icc s (s + latestRecall E aH zH Jlo Splus bH),
        ((nativeClock E aH H ω false).search kH).event = some (t, iH)) ∧
      earliestRecall E aL zL Jhi Sminus bL ((H : ℝ) - s) ≤ nativeDeadline E aL H kL s ω ∧
      (upperShare E aL Jhi Sminus ≤ (E.observed.member aL).reads.actionBar - 4 * bL →
        ((nativeClock E aL H ω false).search kL).event = none) := by
    filter_upwards [native_recall_latest E aH iH H hHlo hHup,
      native_recall_earliest E aL iL H hLlo hLup] with ω hH hL hω
    obtain ⟨pH, pL⟩ := hgood ω hω
    have high := hH s zH (lowerShare E aH Jlo Splus) bH kH hs hbH pH.start
      hHbelow hHabove hhorizon pH.release_after pH.release_before pH.carried_release
      pH.enabled pH.score
      (fun t ht ↦ native_pool_lower E aH iH ω t Jlo Splus pH.numerator_positive
        (pH.numerator t ht) (pH.other_pool t ht)) pH.noise pH.rivals
    have low := hL s zL (upperShare E aL Jhi Sminus) bL kL hs hbL pL.start hLbelow
      pL.release_after pL.enabled pL.score
      (fun t ht ↦ native_pool_upper E aL iL ω t Jhi Sminus pL.pool_positive
        (pL.numerator t ht) (pL.other_pool t ht)) pL.noise pL.rivals
    refine ⟨high, ?_, low.2⟩
    by_cases hlim : upperShare E aL Jhi Sminus ≤ (E.observed.member aL).reads.actionBar - 4 * bL
    · rw [earliestRecall, ite_eq_left hlim, nativeDeadline_none E aL H kL s ω (low.2 hlim)]
    · rw [earliestRecall, ite_eq_right hlim]
      cases he : ((nativeClock E aL H ω false).search kL).event with
      | none =>
        rw [nativeDeadline_none E aL H kL s ω he]
        exact min_le_right _ _
      | some p =>
        have ha := ((nativeClock E aL H ω false).search kL).attained p.1 p.2 he
        rw [nativeDeadline_event E aL H kL s p.1 ω p.2
          (pL.release_after.trans ha.1) ha.2.1 he]
        exact (min_le_left _ _).trans (by linarith [(low.1 p.1 p.2 he).2])
  refine ⟨hpath, native_first_deadline_mean E aH aL iH iL H s _ ε hsH hgap.le G hG hprob ?_⟩
  filter_upwards [hpath] with ω hw hω
  obtain ⟨high, low, _⟩ := hw hω
  obtain ⟨pH, pL⟩ := hgood ω hω
  obtain ⟨t, ht, he⟩ := high
  rw [nativeFirstDeadline_event E aH iH H kH s t ω ht.1 (ht.2.trans hhorizon) pH.prior he,
    nativeFirstDeadline_slot E aL iL H kL s ω pL.prior pL.release_after
      (native_action_event_label E aL iL H kL s ω hs pL.release_after pL.rivals)]
  linarith [ht.2]

end
end MindFormal.A881RecallReports
