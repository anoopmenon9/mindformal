import MindFormal.Run.A595Finite.Read
import MindFormal.Run.GroupsWorld.NativeMargins
set_option linter.style.header false

namespace MindFormal.A595Finite
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld ItoFiltration
open scoped NNReal
attribute [local instance] Classical.decEq Classical.propDecidable

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  {E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB}
  {a : A} {H : ℝ≥0} {P : Parameters E a H} {C : Read P}

/-- Independently evaluated native guard and score bounds on the whole
coefficient box, refined by J13's activity intervals. Both IV and V use
their installed reads. No actual guard, winner, or record is a premise. -/
structure RaceBounds (C : Read P) (clock : Bool) where
  (guard score guardError scoreError : ℝ → Fin (N a) → ℝ)
  guards : ∀ t ∈ Icc 0 (H : ℝ), ∀ s : MindState (Fin (N a)) (n a) (V a) (Λ a),
    InCorridorBox 0 P.X P.Xr P.W P.v s →
    (∀ i, |mindActivity s i - C.reference i t| ≤ C.errorBound i t) → ∀ i,
    |(E.observed.member a).reads.guards clock (physicalRetract s) i - guard t i| ≤
      guardError t i
  scores : ∀ t ∈ Icc 0 (H : ℝ), ∀ s : MindState (Fin (N a)) (n a) (V a) (Λ a),
    InCorridorBox 0 P.X P.Xr P.W P.v s →
    (∀ i, |mindActivity s i - C.reference i t| ≤ C.errorBound i t) → ∀ i,
    |(E.observed.member a).reads.scores clock (physicalRetract s) i - score t i| ≤
      scoreError t i

namespace Read.Certified
variable {ω : Ω} (h : C.Certified ω) {clock : Bool} (R : RaceBounds C clock)
include h

theorem guard {t : ℝ} (ht : t ∈ Icc 0 (H : ℝ)) (i : Fin (N a)) :
    |E.observed.nativeGuard H ω a clock t i - R.guard t i| ≤ R.guardError t i := by
  unfold ObservedContinuation.nativeGuard
  rw [ContinuousMap.coe_IccExtend, Set.IccExtend_of_mem _ _ ht]
  exact R.guards t ht _ (h.box _ (Real.toNNReal_le_iff_le_coe.mpr ht.2))
    (h.activity t ht) i

theorem score {t : ℝ} (ht : t ∈ Icc 0 (H : ℝ)) (i : Fin (N a)) :
    |E.observed.nativeScore H ω a clock t i - R.score t i| ≤ R.scoreError t i := by
  unfold ObservedContinuation.nativeScore
  rw [ContinuousMap.coe_IccExtend, Set.IccExtend_of_mem _ _ ht]
  exact R.scores t ht _ (h.box _ (Real.toNNReal_le_iff_le_coe.mpr ht.2))
    (h.activity t ht) i

/-- Reference margins produce the first qualifying native mark after the
literal carried release. All rivals are tested; the slot is arbitrary. -/
theorem native_mark (k : ℕ) (w : Fin (N a)) {l u : ℝ}
    (hl : 0 ≤ l) (hlu : l ≤ u) (hu : u ≤ H)
    (release : E.observed.nativeRelease H ω a clock k ≤ u)
    (before : ∀ t, E.observed.nativeRelease H ω a clock k ≤ t → t < l → ∀ i,
      R.guard t i < -R.guardError t i)
    (atEnd : R.guardError u w ≤ R.guard u w)
    (rivals : ∀ t ∈ Icc l u, ∀ j, j ≠ w → -R.guardError t j ≤ R.guard t j →
      R.guardError t w ≤ R.guard t w ∧
        R.scoreError t j + R.scoreError t w < R.score t w - R.score t j) :
    ∃ t ∈ Icc l u, (E.observed.records H ω a clock).val.val k = (t, Sum.inl w) := by
  apply ObservedContinuation.RaceMargin.native_mark
  refine ⟨release, hu, ?_, ?_, ?_⟩
  · intro t ht htl i
    have ht0 : 0 ≤ t := (E.observed.release a ω clock).coe_nonneg.trans
      ((le_max_right _ _).trans ht)
    have hb := (abs_le.mp (h.guard R ⟨ht0, htl.le.trans (hlu.trans hu)⟩ i)).2
    linarith [before t ht htl i]
  · have hb := (abs_le.mp (h.guard R ⟨hl.trans hlu, hu⟩ w)).1
    linarith
  · intro t ht j hj hjg
    have htH : t ∈ Icc 0 (H : ℝ) := ⟨hl.trans ht.1, ht.2.trans hu⟩
    have hgj := abs_le.mp (h.guard R htH j)
    have hr := rivals t ht j hj (by linarith [hgj.2])
    have hgw := abs_le.mp (h.guard R htH w)
    have hsj := abs_le.mp (h.score R htH j)
    have hsw := abs_le.mp (h.score R htH w)
    constructor
    · linarith [hr.1, hgw.1]
    · linarith [hr.2, hsj.2, hsw.1]

theorem native_defers (k : ℕ)
    (quiet : ∀ t ∈ Icc (E.observed.nativeRelease H ω a clock k) (H : ℝ), ∀ i,
      R.guard t i < -R.guardError t i) :
    (E.observed.records H ω a clock).val.val k = emptyActionSlot (Fin (N a)) := by
  apply E.observed.native_defers
  intro t ht i
  have ht0 := (E.observed.release a ω clock).coe_nonneg.trans ((le_max_right _ _).trans ht.1)
  have hb := (abs_le.mp (h.guard R ⟨ht0, ht.2⟩ i)).2
  linarith [quiet t ht i]

theorem native_absent (w : Fin (N a))
    (quiet : ∀ t ∈ Icc 0 (H : ℝ), R.guard t w < -R.guardError t w) :
    ∀ k, ((E.observed.records H ω a clock).val.val k).2 ≠ Sum.inl w := by
  apply E.observed.native_label_absent
  intro t ht
  have hb := (abs_le.mp (h.guard R ht w)).2
  linarith [quiet t ht]

/-- Active release-clock races, including zero bars and tied scores, need
no artificial strict-rival margin when the consumer only asks for a mark.
The returned label is the actual native maximum with its installed tie rule. -/
theorem native_at_release (k : ℕ)
    (deadline : E.observed.nativeRelease H ω a clock k ≤ H)
    (qualifies : ∃ w, R.guardError (E.observed.nativeRelease H ω a clock k) w ≤
      R.guard (E.observed.nativeRelease H ω a clock k) w) :
    ∃ w, (E.observed.records H ω a clock).val.val k =
      (E.observed.nativeRelease H ω a clock k, Sum.inl w) := by
  obtain ⟨w, hw⟩ := qualifies
  have hr0 : 0 ≤ E.observed.nativeRelease H ω a clock k :=
    (E.observed.release a ω clock).coe_nonneg.trans (le_max_right _ _)
  have hq : 0 ≤ E.observed.nativeGuard H ω a clock
      (E.observed.nativeRelease H ω a clock k) w := by
    have hb := (abs_le.mp (h.guard R ⟨hr0, deadline⟩ w)).1
    linarith
  cases he : (E.observed.nativeSearch H ω a clock k).event with
  | none =>
    exact False.elim ((not_lt_of_ge hq)
      ((E.observed.nativeSearch H ω a clock k).deferred he _ ⟨le_rfl, deadline⟩ w))
  | some p =>
    have hp := (E.observed.nativeSearch H ω a clock k).attained p.1 p.2 he
    have ht : p.1 = E.observed.nativeRelease H ω a clock k := by
      apply le_antisymm _ hp.1
      by_contra hn
      exact (not_lt_of_ge hq) ((E.observed.nativeSearch H ω a clock k).earliest
        p.1 p.2 he _ le_rfl (lt_of_not_ge hn) w)
    refine ⟨p.2, ?_⟩
    simp only [E.observed.native_record_slot, he, ht]

end Read.Certified

/-- A finite menu's requested native mark, described by primitive reference
margins. The release inequality must include the entering remainder and all
previous marks; callers cannot reset it at a new cue. -/
structure Answer (C : Read P) where
  clock : Bool
  bounds : RaceBounds C clock
  slot : ℕ
  winner : Fin (N a)
  (lower upper : ℝ)
  lower_nonneg : 0 ≤ lower
  ordered : lower ≤ upper
  deadline : upper ≤ H
  released : ∀ ω ∈ P.stream, E.observed.nativeRelease H ω a clock slot ≤ upper
  before : ∀ ω ∈ P.stream, ∀ t,
    E.observed.nativeRelease H ω a clock slot ≤ t → t < lower → ∀ i,
      bounds.guard t i < -bounds.guardError t i
  atEnd : bounds.guardError upper winner ≤ bounds.guard upper winner
  rivals : ∀ t ∈ Icc lower upper, ∀ j, j ≠ winner →
    -bounds.guardError t j ≤ bounds.guard t j →
      bounds.guardError t winner ≤ bounds.guard t winner ∧
        bounds.scoreError t j + bounds.scoreError t winner <
          bounds.score t winner - bounds.score t j

theorem Answer.native {ω : Ω} (M : Answer C) (h : C.Certified ω) :
    ∃ t ∈ Icc M.lower M.upper,
      (E.observed.records H ω a M.clock).val.val M.slot = (t, Sum.inl M.winner) :=
  h.native_mark M.bounds M.slot M.winner M.lower_nonneg M.ordered M.deadline
    (M.released ω h.stream) (M.before ω h.stream) M.atEnd M.rivals

end
end MindFormal.A595Finite
