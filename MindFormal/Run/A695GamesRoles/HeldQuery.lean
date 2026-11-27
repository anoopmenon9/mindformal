import MindFormal.Tools.A695GamesRoles.HeldPolicy
import MindFormal.Run.A630EncounterLaws.EqualOffers

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A695GamesRoles
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld
open scoped NNReal

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
  (r : ObservedContinuation μ ℱ A N n V Λ J)

/-- The named held-query calibration supplies the two actual I-filter
reads, common release, eligibility and earlier exclusion. The favored
label is derived from target inequalities, including the complete pool.
No selected act, successful event, optimizer or learned winner is data. -/
theorem held_query_native_mark (H : ℝ≥0) (ω : Ω) (a : A) (k : ℕ)
    (favored rival : Fin (N a))
    (ν δ x L U : ℝ) (f g : ℝ → ℝ)
    (hν : 0 < ν) (hδ : 0 < δ) (hL : 0 < L) (hLU : L ≤ U)
    (released : r.nativeRelease H ω a false k ≤ U) (deadline : U ≤ H)
    (outputs : (r.member a).reads.outputs favored = true ∧
      (r.member a).reads.outputs rival = true)
    (calibration : ∀ t ∈ Icc L U,
      r.nativeScore H ω a false t favored = expConv ν x f t ∧
      r.nativeScore H ω a false t rival = expConv ν x g t)
    (integrable : ∀ t ∈ Icc L U,
      IntervalIntegrable f volume 0 t ∧ IntervalIntegrable g volume 0 t)
    (gap : ∀ s ∈ Icc 0 U, g s+δ ≤ f s)
    (before : ∀ t, r.nativeRelease H ω a false k ≤ t → t < L →
      ∀ i, r.nativeGuard H ω a false t i < 0)
    (other : ∀ t ∈ Icc L U, ∀ i, i ≠ favored → i ≠ rival →
      r.nativeGuard H ω a false t i < 0)
    (above : (r.member a).reads.actionBar ≤ expConv ν x f U) :
    ∃ t ∈ Icc L U, (r.records H ω a false).val.val k = (t,Sum.inl favored) := by
  have guard (t : ℝ) (i : Fin (N a)) (hi : (r.member a).reads.outputs i = true) :
      r.nativeGuard H ω a false t i = r.nativeScore H ω a false t i-
        (r.member a).reads.actionBar := by
    simp [ObservedContinuation.nativeGuard,ObservedContinuation.nativeScore,
      PhysicalNativeReads.guards,PhysicalNativeReads.scores,hi]
  apply ObservedContinuation.RaceMargin.native_mark
  refine ⟨released,deadline,before,?_,?_⟩
  · rw [guard _ _ outputs.1,(calibration U ⟨hLU,le_rfl⟩).1]
    linarith
  · intro t ht i hif hi
    have hir : i=rival := by
      by_contra hir
      exact (not_lt_of_ge hi) (other t ht i hif hir)
    subst i
    have hs := held_activity_strict (x := x) hν hδ (hL.trans_le ht.1)
      (integrable t ht).1 (integrable t ht).2
      (fun s hs ↦ gap s ⟨hs.1,hs.2.trans ht.2⟩)
    have hscore : r.nativeScore H ω a false t rival < r.nativeScore H ω a false t favored := by
      rw [(calibration t ht).1,(calibration t ht).2]
      exact hs
    refine ⟨?_,hscore⟩
    rw [guard _ _ outputs.2] at hi
    rw [guard _ _ outputs.1]
    linarith

/-- The held-query implication at every supplied calibration and timing
certificate, without a newly supplied native winner. -/
def HeldQueryLaw : Prop :=
  ∀ (H : ℝ≥0) (ω : Ω) (a : A) (k : ℕ)
    (favored rival : Fin (N a))
    (ν δ x L U : ℝ) (f g : ℝ → ℝ)
    (_hν : 0 < ν) (_hδ : 0 < δ) (_hL : 0 < L) (_hLU : L ≤ U)
    (_released : r.nativeRelease H ω a false k ≤ U) (_deadline : U ≤ H)
    (_outputs : (r.member a).reads.outputs favored = true ∧
      (r.member a).reads.outputs rival = true)
    (_calibration : ∀ t ∈ Icc L U,
      r.nativeScore H ω a false t favored = expConv ν x f t ∧
      r.nativeScore H ω a false t rival = expConv ν x g t)
    (_integrable : ∀ t ∈ Icc L U,
      IntervalIntegrable f volume 0 t ∧ IntervalIntegrable g volume 0 t)
    (_gap : ∀ s ∈ Icc 0 U, g s+δ ≤ f s)
    (_before : ∀ t, r.nativeRelease H ω a false k ≤ t → t < L →
      ∀ i, r.nativeGuard H ω a false t i < 0)
    (_other : ∀ t ∈ Icc L U, ∀ i, i ≠ favored → i ≠ rival →
      r.nativeGuard H ω a false t i < 0)
    (_above : (r.member a).reads.actionBar ≤ expConv ν x f U),
    ∃ t ∈ Icc L U, (r.records H ω a false).val.val k = (t,Sum.inl favored)

theorem held_query_law : HeldQueryLaw r :=
  fun H ω a k favored rival ν δ x L U f g hν hδ hL hLU released deadline
    outputs calibration integrable gap before other above ↦
      held_query_native_mark r H ω a k favored rival ν δ x L U f g hν hδ hL hLU
        released deadline outputs calibration integrable gap before other above

end
end MindFormal.A695GamesRoles
