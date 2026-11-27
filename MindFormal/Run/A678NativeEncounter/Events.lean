import MindFormal.Run.A678NativeEncounter.Certificate
import MindFormal.Run.GroupsWorld.NativeMargins

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A678NativeEncounter
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld A674GeneralNoise
open scoped NNReal

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)
  {H : ℝ≥0} (F : CheckedReference (N := N) (n := n) (V := V) (Λ := Λ) hB H)

def referenceMember (ω : Ω) (a : A) (t : ℝ) :=
  fun i ↦ (F.path ω).IccExtend H.coe_nonneg t ⟨a, i⟩

def referenceGuard (ω : Ω) (a : A) (c : Bool) (t : ℝ) :=
  (E.observed.member a).reads.guards c (physicalRetract (referenceMember F ω a t))
def referenceScore (ω : Ω) (a : A) (c : Bool) (t : ℝ) :=
  (E.observed.member a).reads.scores c (physicalRetract (referenceMember F ω a t))

theorem guard_at (H : ℝ≥0) (ω : Ω) (a : A) (c : Bool)
    {t : ℝ} (ht : t ∈ Icc 0 (H : ℝ)) :
    E.observed.nativeGuard H ω a c t = (E.observed.member a).reads.guards c
      (physicalRetract (E.observed.path a t.toNNReal ω)) := by
  unfold ObservedContinuation.nativeGuard
  rw [ContinuousMap.coe_IccExtend, Set.IccExtend_of_mem _ _ ht]
  rfl

theorem score_at (H : ℝ≥0) (ω : Ω) (a : A) (c : Bool)
    {t : ℝ} (ht : t ∈ Icc 0 (H : ℝ)) :
    E.observed.nativeScore H ω a c t = (E.observed.member a).reads.scores c
      (physicalRetract (E.observed.path a t.toNNReal ω)) := by
  unfold ObservedContinuation.nativeScore
  rw [ContinuousMap.coe_IccExtend, Set.IccExtend_of_mem _ _ ht]
  rfl

theorem release_zero (H : ℝ≥0) (ω : Ω) (a : A) (c : Bool) :
    E.observed.nativeRelease H ω a c 0 = E.observed.release a ω c := by
  unfold ObservedContinuation.nativeRelease
  rw [(E.observed.nativeSchedule H ω a c).initial_release,
    max_eq_right (E.observed.release a ω c).coe_nonneg]

theorem release_next (H : ℝ≥0) (ω : Ω) (a : A) (c : Bool) (k : ℕ)
    (t : ℝ) (w : Fin (N a))
    (hk : (E.observed.records H ω a c).val.val k = (t, Sum.inl w)) :
    E.observed.nativeRelease H ω a c (k + 1) = t + (E.observed.member a).pause c := by
  have hs : (E.observed.nativeSearch H ω a c k).event = some (t, w) := by
    rw [E.observed.native_record_slot] at hk
    cases he : (E.observed.nativeSearch H ω a c k).event with
    | none => simp [he, emptyActionSlot] at hk
    | some p =>
      rw [he] at hk
      change (p.1, Sum.inl p.2) = (t, Sum.inl w) at hk
      have hp : p = (t, w) := by
        apply Prod.ext
        · exact (Prod.mk.inj hk).1
        · exact Sum.inl.inj (Prod.mk.inj hk).2
      rw [hp]
  have ht := (E.observed.nativeSearch H ω a c k).attained t w hs
  unfold ObservedContinuation.nativeRelease
  rw [(E.observed.nativeSchedule H ω a c).next_release k t w hs]
  have hi := (le_max_right _ _).trans ht.1
  exact max_eq_left (by linarith [(E.observed.pause_positive a c)])

/-- Quantitative margins on the entire reference path. For the focus
clock the guard contains its awareness test, not only the winning score. -/
structure EventMargins (ω : Ω) (a : A) (c : Bool)
    (count : ℕ) (error : ℝ) where
  L : ℕ → ℝ
  U : ℕ → ℝ
  label : ℕ → Fin (N a)
  guardError : Fin (N a) → ℝ
  scoreError : Fin (N a) → ℝ
  first : (E.observed.release a ω c : ℝ) ≤ U 0
  reserve : ∀ k, k + 1 < count → U k + (E.observed.member a).pause c ≤ U (k + 1)
  nonnegative : ∀ k, k < count → 0 ≤ L k
  ordered : ∀ k, k < count → L k ≤ U k
  deadline : ∀ k, k < count → U k ≤ H
  guardBound : ∀ t ∈ Icc 0 (H : ℝ), ∀ s,
    ‖s - referenceMember F ω a t‖ ≤ error → ∀ i,
      |(E.observed.member a).reads.guards c (physicalRetract s) i -
        referenceGuard E F ω a c t i| ≤ guardError i
  scoreBound : ∀ t ∈ Icc 0 (H : ℝ), ∀ s,
    ‖s - referenceMember F ω a t‖ ≤ error → ∀ i,
      |(E.observed.member a).reads.scores c (physicalRetract s) i -
        referenceScore E F ω a c t i| ≤ scoreError i
  before : ∀ k, k < count → ∀ t,
    (if k = 0 then (E.observed.release a ω c : ℝ)
      else L (k - 1) + (E.observed.member a).pause c) ≤ t → t < L k → ∀ i,
      referenceGuard E F ω a c t i < -guardError i
  atEnd : ∀ k, k < count → guardError (label k) ≤ referenceGuard E F ω a c (U k) (label k)
  rivals : ∀ k, k < count → ∀ t ∈ Icc (L k) (U k), ∀ j, j ≠ label k →
    -guardError j ≤ referenceGuard E F ω a c t j →
      guardError (label k) ≤ referenceGuard E F ω a c t (label k) ∧
      scoreError j + scoreError (label k) <
        referenceScore E F ω a c t (label k) - referenceScore E F ω a c t j

theorem EventMargins.native_labels {ω : Ω} {a : A} {c : Bool}
    {count : ℕ} {error : ℝ} (M : EventMargins E F ω a c count error)
    (tube : ∀ t : HorizonTime H,
      ‖groupPath E H ω t - F.path ω t‖ ≤ error) :
    ∀ k, k < count → ∃ t ∈ Icc (M.L k) (M.U k),
      (E.observed.records H ω a c).val.val k = (t, Sum.inl (M.label k)) ∧
      E.observed.nativeRelease H ω a c (k + 1) = t + (E.observed.member a).pause c := by
  have hmember {t : ℝ} (ht : t ∈ Icc 0 (H : ℝ)) :
      ‖E.observed.path a t.toNNReal ω - referenceMember F ω a t‖ ≤ error := by
    have ht0 : t.toNNReal = (⟨t, ht.1⟩ : ℝ≥0) := by ext; exact Real.coe_toNNReal t ht.1
    have hre : referenceMember F ω a t = fun i ↦ F.path ω ⟨t, ht⟩ ⟨a, i⟩ := by
      unfold referenceMember
      rw [ContinuousMap.coe_IccExtend, Set.IccExtend_of_mem _ _ ht]
    rw [ht0, hre]
    apply (pi_norm_le_iff_of_nonneg
      ((norm_nonneg _).trans (tube ⟨0, le_rfl, H.coe_nonneg⟩))).mpr
    intro i
    exact (norm_le_pi_norm (groupPath E H ω ⟨t, ht⟩-F.path ω ⟨t, ht⟩)
      ⟨a, i⟩).trans (tube ⟨t, ht⟩)
  have hg {t : ℝ} (ht : t ∈ Icc 0 (H : ℝ)) (i : Fin (N a)) :
      |E.observed.nativeGuard H ω a c t i - referenceGuard E F ω a c t i| ≤ M.guardError i := by
    rw [guard_at E H ω a c ht]
    exact M.guardBound t ht _ (hmember ht) i
  have hs {t : ℝ} (ht : t ∈ Icc 0 (H : ℝ)) (i : Fin (N a)) :
      |E.observed.nativeScore H ω a c t i - referenceScore E F ω a c t i| ≤ M.scoreError i := by
    rw [score_at E H ω a c ht]
    exact M.scoreBound t ht _ (hmember ht) i
  intro k
  induction k with
  | zero =>
    intro hk
    have hr : E.observed.nativeRelease H ω a c 0 ≤ M.U 0 := by
      rw [release_zero]; exact M.first
    have hlo : (E.observed.release a ω c : ℝ) ≤ E.observed.nativeRelease H ω a c 0 := by
      rw [release_zero]
    have hn : E.observed.RaceMargin H ω a c 0 (M.label 0) (M.L 0) (M.U 0) := by
      refine ⟨hr, M.deadline 0 hk, ?_, ?_, ?_⟩
      · intro t ht htl i
        have htH : t ∈ Icc 0 (H : ℝ) :=
          ⟨(E.observed.release a ω c).coe_nonneg.trans (hlo.trans ht),
            htl.le.trans ((M.ordered 0 hk).trans (M.deadline 0 hk))⟩
        have hh := abs_le.mp (hg htH i)
        have hb := M.before 0 hk t (by simpa using hlo.trans ht) htl i
        linarith
      · have hh := abs_le.mp (hg ⟨(M.nonnegative 0 hk).trans (M.ordered 0 hk),
          M.deadline 0 hk⟩ (M.label 0))
        linarith [M.atEnd 0 hk]
      · intro t ht j hj hjg
        have htH : t ∈ Icc 0 (H : ℝ) :=
          ⟨(M.nonnegative 0 hk).trans ht.1, ht.2.trans (M.deadline 0 hk)⟩
        have hjb := abs_le.mp (hg htH j)
        have hw := abs_le.mp (hg htH (M.label 0))
        have hsj := abs_le.mp (hs htH j)
        have hsw := abs_le.mp (hs htH (M.label 0))
        have hm := M.rivals 0 hk t ht j hj (by linarith)
        exact ⟨by linarith [hm.1], by linarith [hm.2]⟩
    obtain ⟨t, ht, hm⟩ := hn.native_mark
    exact ⟨t, ht, hm, release_next E H ω a c 0 t _ hm⟩
  | succ k ih =>
    intro hk
    obtain ⟨prev, hprev, hm, hrprev⟩ := ih (Nat.lt_of_succ_lt hk)
    have hr : E.observed.nativeRelease H ω a c (k + 1) ≤ M.U (k + 1) := by
      rw [hrprev]
      linarith [hprev.2, M.reserve k hk]
    have hlo : M.L k + (E.observed.member a).pause c ≤
        E.observed.nativeRelease H ω a c (k + 1) := by rw [hrprev]; linarith [hprev.1]
    have hn : E.observed.RaceMargin H ω a c (k + 1) (M.label (k + 1))
        (M.L (k + 1)) (M.U (k + 1)) := by
      refine ⟨hr, M.deadline (k + 1) hk, ?_, ?_, ?_⟩
      · intro t ht htl i
        have ht0 : 0 ≤ t := (E.observed.release a ω c).coe_nonneg.trans
          ((le_max_right _ _).trans ht)
        have hh := abs_le.mp (hg ⟨ht0,
          htl.le.trans ((M.ordered (k + 1) hk).trans (M.deadline (k + 1) hk))⟩ i)
        have hb := M.before (k + 1) hk t (by simpa using hlo.trans ht) htl i
        linarith
      · have hh := abs_le.mp (hg ⟨(M.nonnegative (k + 1) hk).trans (M.ordered (k + 1) hk),
          M.deadline (k + 1) hk⟩ (M.label (k + 1)))
        linarith [M.atEnd (k + 1) hk]
      · intro t ht j hj hjg
        have htH : t ∈ Icc 0 (H : ℝ) :=
          ⟨(M.nonnegative (k + 1) hk).trans ht.1, ht.2.trans (M.deadline (k + 1) hk)⟩
        have hjb := abs_le.mp (hg htH j)
        have hw := abs_le.mp (hg htH (M.label (k + 1)))
        have hsj := abs_le.mp (hs htH j)
        have hsw := abs_le.mp (hs htH (M.label (k + 1)))
        have hm := M.rivals (k + 1) hk t ht j hj (by linarith)
        exact ⟨by linarith [hm.1], by linarith [hm.2]⟩
    obtain ⟨t, ht, hm⟩ := hn.native_mark
    exact ⟨t, ht, hm, release_next E H ω a c (k + 1) t _ hm⟩

/-- Both ends of a pulse, and each scheduled return boundary at a fixed
delay, inherit the event-window timing error. Every such boundary must be
charged in the complete writer discrepancy of the transfer budget. -/
theorem boundary_error {L U t s delay : ℝ} (ht : t ∈ Icc L U) (hs : s ∈ Icc L U) :
    |(t + delay) - (s + delay)| ≤ U - L := by
  rw [abs_le]
  constructor <;> linarith [ht.1, ht.2, hs.1, hs.2]

variable [Finite J]

/-- Finite native race transfer on the same complete original continuation.
The tube is derived here. Full focus guards contain awareness; release
eligibility is proved inductively, and pulses use the actual inherited
remainders and native record. All pulse/return boundary costs and any
uncontrolled world amplification belong to the checked full writer bill. -/
theorem complete_native_labels (floor : A674GeneralNoise.FloorOnly E)
    (τ : Ω → WithTop ℝ≥0) (hτ : IsStoppingTime ℱ τ)
    {d0 b L Δ radius ε : ℝ} (hd0 : 0 ≤ d0) (hb : 0 < b) (hL : 0 ≤ L) (hΔ : 0 ≤ Δ)
    (cap : GroupCoordinate (N := N) (n := n) (V := V) (Λ := Λ) → ℝ)
    (hc : ∀ c, 0 ≤ cap c) (enclosure : Set Ω) (hm : MeasurableSet enclosure)
    (he : 1 - ε ≤ μ.real enclosure)
    (budget : ∀ ω ∈ enclosure, TransferBudget E F τ ω d0 b L Δ radius cap)
    (close : 2 * (d0 + b + Δ) * Real.exp (2 * L * H) < radius)
    (count : A → Bool → ℕ)
    (margins : ∀ ω ∈ enclosure, ∀ a c,
      EventMargins E F ω a c (count a c) (2 * (d0 + b + Δ) * Real.exp (2 * L * H))) :
    ∃ good : Set Ω, MeasurableSet good ∧ good ⊆ enclosure ∧
      1 - min 1 (ε + ∑ c, CountableScopeRepair.rowPrice b (cap c)) ≤ μ.real good ∧
      ∀ ω ∈ good, ∃ henc : ω ∈ enclosure,
        (∀ a c k, k < count a c → ∃ t ∈ Icc ((margins ω henc a c).L k)
          ((margins ω henc a c).U k),
          (E.observed.records H ω a c).val.val k =
            (t, Sum.inl ((margins ω henc a c).label k)) ∧
          E.observed.nativeRelease H ω a c (k + 1) = t + (E.observed.member a).pause c) ∧
        (∀ t : ℝ≥0, t ≤ H → E.observed.rawMode t ω = fun a ↦
          residualPulse (E.observed.pulseRemaining a ω) ((E.observed.member a).pause true)
            (E.observed.records H ω a true).val t) := by
  obtain ⟨good, hgm, hge, hprob, htube⟩ := complete_transfer E F floor τ hτ hd0 hb hL hΔ
    cap hc enclosure hm he budget close
  refine ⟨good, hgm, hge, hprob, ?_⟩
  intro ω hω
  exact ⟨hge hω, fun a c ↦ (margins ω (hge hω) a c).native_labels E F
    (fun t ↦ (htube ω hω t).1), fun _ ht ↦ E.observed.rawMode_horizon ht ω⟩

end
end MindFormal.A678NativeEncounter
