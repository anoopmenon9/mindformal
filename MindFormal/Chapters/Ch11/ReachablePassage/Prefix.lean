import MindFormal.Chapters.Ch11.ReachablePassage.Reads
import MindFormal.Chapters.Ch15.NativeWindows
set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false

namespace MindFormal.Page
noncomputable section
open Set MeasureTheory
open scoped NNReal
variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]

/-- Shared native-clock induction. The window step is proved below from
reference margins; the release bracket is derived, never supplied by a caller
of the complete certificate. This is a lemma over the existing NativeSchedule. -/
theorem native_prefix_from_windows {guard score : ℝ → Fin N → ℝ} {H pause : ℝ}
    (S : NativeSchedule guard score H pause) (K : ℕ) (lo hi : ℕ → ℝ)
    (winner : ℕ → Fin N)
    (step : ∀ k ≤ K, S.release k ∈ Icc (Transactions.windowRelease lo pause k)
      (Transactions.windowRelease hi pause k) →
      ∃ t ∈ Icc (lo k) (hi k), (S.search k).event = some (t,winner k)) :
    ∀ k ≤ K, ∃ t ∈ Icc (lo k) (hi k), (S.search k).event = some (t,winner k) := by
  intro k
  induction k with
  | zero =>
    intro hk
    exact step 0 hk (by simp [S.initial_release,Transactions.windowRelease])
  | succ k ih =>
    intro hk
    obtain ⟨t,ht,he⟩ := ih (by omega)
    apply step (k+1) hk
    rw [S.next_release k t (winner k) he]
    exact ⟨add_le_add ht.1 le_rfl,add_le_add ht.2 le_rfl⟩

/-- Entire finite sequence on the same full-score event. Only upper-qualifying
rivals need dominance, so the PG1.20 wrong-score-exclusion case is included.
The actual release is proved recursively, with each original native pause. -/
theorem reachable_native_prefix (E : StateExperiment Ω N n T Λ J)
    (H : ℝ≥0) (ω : Ω) (y : ℝ → PhysicalState N n T Λ) (c : Bool)
    (guardError scoreError : Fin N → ℝ)
    (guards : ∀ t ∈ Icc (0 : ℝ) H, ∀ j,
      |E.mind.reads.guards c ((E.supportHistory ω).realPath t) j-
        E.mind.reads.guards c (y t) j| ≤ guardError j)
    (scores : ∀ t ∈ Icc (0 : ℝ) H, ∀ j,
      |E.mind.reads.scores c ((E.supportHistory ω).realPath t) j-
        E.mind.reads.scores c (y t) j| ≤ scoreError j)
    (K : ℕ) (lo hi : ℕ → ℝ) (winner : ℕ → Fin N)
    (htimes : ∀ k ≤ K, 0 ≤ lo k ∧ lo k ≤ hi k ∧ hi k ≤ H)
    (hreleases : ∀ k ≤ K, Transactions.windowRelease hi (E.mind.pause c) k ≤ hi k)
    (before : ∀ k ≤ K, ∀ t ∈ Ico (Transactions.windowRelease lo (E.mind.pause c) k) (lo k),
      ∀ j, E.mind.reads.guards c (y t) j+guardError j < 0)
    (qualifies : ∀ k ≤ K, guardError (winner k) ≤ E.mind.reads.guards c (y (hi k)) (winner k))
    (dominates : ∀ k ≤ K, ∀ t ∈ Icc (lo k) (hi k), ∀ j, j ≠ winner k →
      0 ≤ E.mind.reads.guards c (y t) j+guardError j →
      guardError (winner k) ≤ E.mind.reads.guards c (y t) (winner k) ∧
      E.mind.reads.scores c (y t) j+scoreError j <
        E.mind.reads.scores c (y t) (winner k)-scoreError (winner k)) :
    ∀ k ≤ K, ∃ t ∈ Icc (lo k) (hi k), E.supportRecord H c k ω = (t,Sum.inl (winner k)) := by
  let G := E.supportHistory ω
  let S := G.native H c
  have hstep (k : ℕ) (hk : k ≤ K)
      (hr : S.release k ∈ Icc (Transactions.windowRelease lo (E.mind.pause c) k)
        (Transactions.windowRelease hi (E.mind.pause c) k)) :
      ∃ t ∈ Icc (lo k) (hi k), (S.search k).event = some (t,winner k) := by
    have hd : 0 ≤ Transactions.windowRelease lo (E.mind.pause c) k := by
      cases k with
      | zero => exact le_rfl
      | succ k => exact add_nonneg (htimes k (by omega)).1 (E.admission.pause_positive c).le
    apply native_window_from_reference (S.search k)
      (fun t ↦ E.mind.reads.guards c (y t)) (fun t ↦ E.mind.reads.scores c (y t))
      guardError scoreError (winner k) hr.1 (htimes k hk).2.1
      (hr.2.trans (hreleases k hk)) (htimes k hk).2.2
    · intro t ht j
      exact guards t ⟨(le_min hd (htimes k hk).1).trans ht.1,
        ht.2.trans (htimes k hk).2.2⟩ j
    · intro t ht j
      exact scores t ⟨(htimes k hk).1.trans ht.1,ht.2.trans (htimes k hk).2.2⟩ j
    · exact before k hk
    · exact qualifies k hk
    · exact dominates k hk
  have hall := native_prefix_from_windows S K lo hi winner hstep
  intro k hk
  obtain ⟨t,ht,he⟩ := hall k hk
  exact ⟨t,ht,(E.support_record_event_iff H c k ω t (winner k)).mpr he⟩

/-- PG1.20's sequence case with every wrong eligible guard excluded. It needs
no ranking modulus and does not require the correct act to qualify throughout
its window, only by the guaranteed-ready time. -/
theorem reachable_exclusion_prefix (E : StateExperiment Ω N n T Λ J)
    (H : ℝ≥0) (ω : Ω) (y : ℝ → PhysicalState N n T Λ) (c : Bool)
    (guardError : Fin N → ℝ)
    (guards : ∀ t ∈ Icc (0 : ℝ) H, ∀ j,
      |E.mind.reads.guards c ((E.supportHistory ω).realPath t) j-
        E.mind.reads.guards c (y t) j| ≤ guardError j)
    (K : ℕ) (lo hi : ℕ → ℝ) (winner : ℕ → Fin N)
    (htimes : ∀ k ≤ K, 0 ≤ lo k ∧ lo k ≤ hi k ∧ hi k ≤ H)
    (hreleases : ∀ k ≤ K, Transactions.windowRelease hi (E.mind.pause c) k ≤ hi k)
    (before : ∀ k ≤ K, ∀ t ∈ Ico (Transactions.windowRelease lo (E.mind.pause c) k) (lo k),
      ∀ j, E.mind.reads.guards c (y t) j+guardError j < 0)
    (qualifies : ∀ k ≤ K, guardError (winner k) ≤ E.mind.reads.guards c (y (hi k)) (winner k))
    (wrong : ∀ k ≤ K, ∀ t ∈ Icc (lo k) (hi k), ∀ j, j ≠ winner k →
      E.mind.reads.guards c (y t) j+guardError j < 0) :
    ∀ k ≤ K, ∃ t ∈ Icc (lo k) (hi k), E.supportRecord H c k ω = (t,Sum.inl (winner k)) := by
  let S := (E.supportHistory ω).native H c
  have hstep (k : ℕ) (hk : k ≤ K)
      (hr : S.release k ∈ Icc (Transactions.windowRelease lo (E.mind.pause c) k)
        (Transactions.windowRelease hi (E.mind.pause c) k)) :
      ∃ t ∈ Icc (lo k) (hi k), (S.search k).event = some (t,winner k) := by
    have hd : 0 ≤ Transactions.windowRelease lo (E.mind.pause c) k := by
      cases k with
      | zero => exact le_rfl
      | succ k => exact add_nonneg (htimes k (by omega)).1 (E.admission.pause_positive c).le
    have hru : S.release k ≤ hi k := hr.2.trans (hreleases k hk)
    apply native_first_certificate (S.search k) (winner k) hru (htimes k hk).2.2
    · intro t hrt ht j
      change E.mind.reads.guards c ((E.supportHistory ω).realPath t) j < 0
      have ht' : t ∈ Icc (0 : ℝ) H :=
        ⟨hd.trans (hr.1.trans hrt),ht.le.trans ((htimes k hk).2.1.trans (htimes k hk).2.2)⟩
      linarith [(abs_le.mp (guards t ht' j)).2,before k hk t ⟨hr.1.trans hrt,ht⟩ j]
    · have hu : hi k ∈ Icc (0 : ℝ) H :=
        ⟨(htimes k hk).1.trans (htimes k hk).2.1,(htimes k hk).2.2⟩
      change 0 ≤ E.mind.reads.guards c ((E.supportHistory ω).realPath (hi k)) (winner k)
      linarith [(abs_le.mp (guards (hi k) hu (winner k))).1,qualifies k hk]
    · intro t ht j hj hq
      change 0 ≤ E.mind.reads.guards c ((E.supportHistory ω).realPath t) j at hq
      have ht' : t ∈ Icc (0 : ℝ) H :=
        ⟨(htimes k hk).1.trans ht.1,ht.2.trans (htimes k hk).2.2⟩
      have he := (abs_le.mp (guards t ht' j)).2
      have hw := wrong k hk t ht j hj
      exact False.elim (by linarith)
  intro k hk
  obtain ⟨t,ht,he⟩ := native_prefix_from_windows S K lo hi winner hstep k hk
  exact ⟨t,ht,(E.support_record_event_iff H c k ω t (winner k)).mpr he⟩

/-- A common event for the complete prefix transfers to every containing bin
jointly, without a union penalty per operation. Works for either native clock. -/
theorem reachable_bins_probability (E : StateExperiment Ω N n T Λ J)
    (H : ℝ≥0) (c : Bool) (K : ℕ) (lo hi : ℕ → ℝ) (winner : ℕ → Fin N)
    (bin : ℕ → Set ℝ) (hb : ∀ k ≤ K, MeasurableSet (bin k))
    (contains : ∀ k ≤ K, Icc (lo k) (hi k) ⊆ bin k)
    (good : Set Ω) {p : ℝ} (hmass : p ≤ E.ground.μ.real good)
    (hpref : ∀ ω ∈ good, ∀ k ≤ K,
      ∃ t ∈ Icc (lo k) (hi k), E.supportRecord H c k ω = (t,Sum.inl (winner k))) :
    MeasurableSet {ω | ∀ k ≤ K, ∃ t ∈ bin k, E.supportRecord H c k ω = (t,Sum.inl (winner k))} ∧
      p ≤ E.ground.μ.real {ω | ∀ k ≤ K, ∃ t ∈ bin k,
        E.supportRecord H c k ω = (t,Sum.inl (winner k))} := by
  have := E.ground.probability
  have hm (k : ℕ) (hk : k ≤ K) :
      MeasurableSet {ω | ∃ t ∈ bin k, E.supportRecord H c k ω = (t,Sum.inl (winner k))} := by
    have hp := ((hb k hk).prod (measurableSet_singleton (Sum.inl (winner k)))).preimage
      (E.support_record_measurable H c k)
    convert hp using 1
    ext ω
    constructor
    · rintro ⟨t,ht,he⟩
      change E.supportRecord H c k ω ∈ bin k ×ˢ {Sum.inl (winner k)}
      rw [he]
      exact ⟨ht,rfl⟩
    · rintro ⟨ht,hw⟩
      exact ⟨(E.supportRecord H c k ω).1,ht,Prod.ext rfl hw⟩
  refine ⟨?_,?_⟩
  · simpa only [ofPred_forall] using
      MeasurableSet.iInter (fun k ↦ MeasurableSet.iInter (fun hk : k ≤ K ↦ hm k hk))
  apply hmass.trans (measureReal_mono ?_)
  intro ω hω k hk
  obtain ⟨t,ht,he⟩ := hpref ω hω k hk
  exact ⟨t,contains k hk ht,he⟩

end
end MindFormal.Page
