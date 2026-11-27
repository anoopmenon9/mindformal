import MindFormal.Run.A630MenuSearch.NativeMargin
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A630MenuSearch.LocalReference
noncomputable section
open Set MeasureTheory
open scoped NNReal
variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]
  {E : StateExperiment Ω N n T Λ J} {H : ℝ≥0} (R : LocalReference E H)

/-- Every candidate hit, including empty/late windows, and every separated
winner share the event derived from the local complete-writing tests. -/
theorem margin_event (rlo rhi : ℝ) (k : ℕ) (hr0 : 0 ≤ rlo)
    (release : ∀ ω ∈ R.stream,
      ((E.supportHistory ω).native H false).release k ∈ Icc rlo rhi) :
    ∃ good : Set Ω, MeasurableSet good ∧ good ⊆ R.stream ∧
      1 - R.bill ≤ E.ground.μ.real good ∧ ∀ ω ∈ good,
      (∀ i,
        hitTime (fun t ↦ R.score ω t i) (E.mind.reads.actionBar - R.scoreError) rlo H ≤
          hitTime (fun t ↦ (E.supportHistory ω).reads.scores false
            ((E.supportHistory ω).realPath t) i) E.mind.reads.actionBar
            (((E.supportHistory ω).native H false).release k) H ∧
        hitTime (fun t ↦ (E.supportHistory ω).reads.scores false
            ((E.supportHistory ω).realPath t) i) E.mind.reads.actionBar
            (((E.supportHistory ω).native H false).release k) H ≤
          hitTime (fun t ↦ R.score ω t i) (E.mind.reads.actionBar + R.scoreError) rhi H) ∧
      (∀ w, E.mind.reads.outputs w = true →
        hitTime (fun t ↦ R.score ω t w) (E.mind.reads.actionBar + R.scoreError) rhi H ≤
          ↑(H : ℝ) →
        (∀ j, j ≠ w → E.mind.reads.outputs j = true →
          hitTime (fun t ↦ R.score ω t w) (E.mind.reads.actionBar + R.scoreError) rhi H <
            hitTime (fun t ↦ R.score ω t j) (E.mind.reads.actionBar - R.scoreError) rlo H) →
        ∃ t ∈ Icc (0 : ℝ) H, E.supportRecord H false k ω = (t, Sum.inl w) ∧
          hitTime (fun t ↦ R.score ω t w) (E.mind.reads.actionBar - R.scoreError) rlo H ≤
            (t : WithTop ℝ) ∧ (t : WithTop ℝ) ≤
          hitTime (fun t ↦ R.score ω t w) (E.mind.reads.actionBar + R.scoreError) rhi H) := by
  obtain ⟨good, hm, hs, hp, hg⟩ := R.event
  refine ⟨good, hm, hs, hp, fun ω hω ↦ ?_⟩
  have enc := (hg ω hω).2
  have hr := release ω (hs hω)
  exact ⟨fun i ↦ hitTime_sandwich hr (fun t ht ↦ enc t ⟨hr0.trans ht.1, ht.2⟩ i),
    fun w hw hd hp ↦ race_of_error (R.score ω) (R.score_continuous ω) hr0 hr enc w hw hd hp⟩

theorem race_bin_probability (rlo rhi : ℝ) (k : ℕ) (hr0 : 0 ≤ rlo)
    (release : ∀ ω ∈ R.stream,
      ((E.supportHistory ω).native H false).release k ∈ Icc rlo rhi)
    (w : Fin N) (hw : E.mind.reads.outputs w = true)
    (deadline : ∀ ω ∈ R.stream,
      hitTime (fun t ↦ R.score ω t w) (E.mind.reads.actionBar + R.scoreError) rhi H ≤ ↑(H : ℝ))
    (separation : ∀ ω ∈ R.stream, ∀ j, j ≠ w → E.mind.reads.outputs j = true →
      hitTime (fun t ↦ R.score ω t w) (E.mind.reads.actionBar + R.scoreError) rhi H <
        hitTime (fun t ↦ R.score ω t j) (E.mind.reads.actionBar - R.scoreError) rlo H)
    (bin : Set ℝ) (hbin : MeasurableSet bin)
    (contains : ∀ ω ∈ R.stream, ∀ t ∈ Icc (0 : ℝ) H,
      hitTime (fun t ↦ R.score ω t w) (E.mind.reads.actionBar - R.scoreError) rlo H ≤
        (t : WithTop ℝ) → (t : WithTop ℝ) ≤
      hitTime (fun t ↦ R.score ω t w) (E.mind.reads.actionBar + R.scoreError) rhi H → t ∈ bin) :
    MeasurableSet {ω | ∃ t ∈ Icc (0 : ℝ) H,
      t ∈ bin ∧ E.supportRecord H false k ω = (t, Sum.inl w)} ∧
    1 - R.bill ≤ E.ground.μ.real {ω | ∃ t ∈ Icc (0 : ℝ) H,
      t ∈ bin ∧ E.supportRecord H false k ω = (t, Sum.inl w)} := by
  let : IsProbabilityMeasure E.ground.μ := E.ground.probability
  constructor
  · convert OutputComparison.bin_measurable (E := E) (H := H) k w
      (Icc (0 : ℝ) H ∩ bin) (measurableSet_Icc.inter hbin) using 1
    simp only [mem_inter_iff, and_assoc]
  · obtain ⟨good, _, hs, hp, hg⟩ := R.margin_event rlo rhi k hr0 release
    apply hp.trans (measureReal_mono fun ω hω ↦ ?_)
    obtain ⟨t, ht, hit, lo, hi⟩ := (hg ω hω).2 w hw
      (deadline ω (hs hω)) (separation ω (hs hω))
    exact ⟨t, ht, contains ω (hs hω) t ht lo hi, hit⟩

theorem qualified_release_event (rlo rhi : ℝ) (k : ℕ)
    (hr0 : 0 ≤ rlo) (hrH : rhi ≤ H)
    (release : ∀ ω ∈ R.stream,
      ((E.supportHistory ω).native H false).release k ∈ Icc rlo rhi)
    (w : Fin N) (hw : E.mind.reads.outputs w = true)
    (qual : ∀ ω ∈ R.stream, ∀ t ∈ Icc rlo rhi,
      E.mind.reads.actionBar + R.scoreError ≤ R.score ω t w)
    (gap : ∀ ω ∈ R.stream, ∀ t ∈ Icc rlo rhi,
      ∀ j, j ≠ w → E.mind.reads.outputs j = true →
      2 * R.scoreError < R.score ω t w - R.score ω t j) :
    ∃ good : Set Ω, MeasurableSet good ∧ good ⊆ R.stream ∧
      1 - R.bill ≤ E.ground.μ.real good ∧ ∀ ω ∈ good,
      let r := ((E.supportHistory ω).native H false).release k
      r ∈ Icc rlo rhi ∧ E.supportRecord H false k ω = (r, Sum.inl w) := by
  obtain ⟨good, hm, hs, hp, hg⟩ := R.event
  refine ⟨good, hm, hs, hp, fun ω hω ↦ ?_⟩
  let G := E.supportHistory ω
  let r := (G.native H false).release k
  have hr := release ω (hs hω)
  have ht : r ∈ Icc (0 : ℝ) H := ⟨hr0.trans hr.1, hr.2.trans hrH⟩
  have enc := (hg ω hω).2 r ht
  have guard (i) : G.reads.guards false (G.realPath r) i =
      if E.mind.reads.outputs i then G.reads.scores false (G.realPath r) i -
        E.mind.reads.actionBar else -1 := rfl
  have hq : 0 ≤ G.reads.guards false (G.realPath r) w := by
    rw [guard, ite_eq_left hw]
    linarith [(abs_le.mp (enc w)).1, qual ω (hs hω) r hr]
  have ahead (j) (hj : j ≠ w) (hout : E.mind.reads.outputs j = true) :
      G.reads.scores false (G.realPath r) j < G.reads.scores false (G.realPath r) w := by
    linarith [(abs_le.mp (enc j)).2, (abs_le.mp (enc w)).1, gap ω (hs hω) r hr j hj hout]
  have hit : ((G.native H false).search k).event = some (r, w) := by
    apply (native_event_iff _ w).mpr
    refine ⟨le_rfl, ht.2, hq, fun s hs hsr _ ↦ (hsr.not_ge hs).elim, ?_, ?_⟩
    · intro j hj
      by_cases he : j = w
      · subst j; rfl
      · have hout : E.mind.reads.outputs j = true := by
          rw [guard] at hj
          split_ifs at hj with hjout
          · exact hjout
          · norm_num at hj
        exact (ahead j he hout).le
    · intro j hj heq
      by_cases he : j = w
      · simp [he]
      · have hout : E.mind.reads.outputs j = true := by
          rw [guard] at hj
          split_ifs at hj with hjout
          · exact hjout
          · norm_num at hj
        exact False.elim ((ahead j he hout).ne heq)
  exact ⟨hr, by rw [E.support_record_eq H false k ω, hit]; rfl⟩

theorem qualified_release_probability (rlo rhi : ℝ) (k : ℕ)
    (hr0 : 0 ≤ rlo) (hrH : rhi ≤ H)
    (release : ∀ ω ∈ R.stream,
      ((E.supportHistory ω).native H false).release k ∈ Icc rlo rhi)
    (w : Fin N) (hw : E.mind.reads.outputs w = true)
    (qual : ∀ ω ∈ R.stream, ∀ t ∈ Icc rlo rhi,
      E.mind.reads.actionBar + R.scoreError ≤ R.score ω t w)
    (gap : ∀ ω ∈ R.stream, ∀ t ∈ Icc rlo rhi,
      ∀ j, j ≠ w → E.mind.reads.outputs j = true →
      2 * R.scoreError < R.score ω t w - R.score ω t j)
    (bin : Set ℝ) (contains : Icc rlo rhi ⊆ bin) :
    1 - R.bill ≤ E.ground.μ.real
      {ω | ∃ t ∈ bin, E.supportRecord H false k ω = (t, Sum.inl w)} := by
  let : IsProbabilityMeasure E.ground.μ := E.ground.probability
  obtain ⟨good, _, _, hp, hg⟩ := R.qualified_release_event rlo rhi k hr0 hrH release w hw qual gap
  exact hp.trans (measureReal_mono fun ω hω ↦ ⟨_, contains (hg ω hω).1, (hg ω hω).2⟩)

/-- A positive affine utility calibration still owes a native race window:
all earlier outputs, terminal qualification, and the full two-error gap.
The expectation is independently specified from common state weights. -/
theorem expected_utility_probability {S : Type*} [Fintype S]
    (probability : S → ℝ) (utility : Fin N → S → ℝ)
    (common : Ω → ℝ → ℝ) {scale L U : ℝ} (hscale : 0 < scale)
    (calibration : ∀ ω ∈ R.stream, ∀ t ∈ Icc L U, ∀ i,
      R.score ω t i = common ω t + scale * ∑ s, probability s * utility i s)
    (k : ℕ) (w : Fin N) (hw : E.mind.reads.outputs w = true)
    (hL : 0 ≤ L) (hLU : L ≤ U) (hU : U ≤ H)
    (release : ∀ ω ∈ R.stream,
      ((E.supportHistory ω).native H false).release k ∈ Icc 0 U)
    (before : ∀ ω ∈ R.stream, ∀ t ∈ Icc (0 : ℝ) H,
      ((E.supportHistory ω).native H false).release k ≤ t → t < L →
      ∀ i, E.mind.reads.outputs i = true →
        R.score ω t i + R.scoreError < E.mind.reads.actionBar)
    (qual : ∀ ω ∈ R.stream, E.mind.reads.actionBar + R.scoreError ≤ R.score ω U w)
    (gap : ∀ j, j ≠ w → E.mind.reads.outputs j = true →
      2 * R.scoreError / scale <
        (∑ s, probability s * utility w s) - ∑ s, probability s * utility j s) :
    1 - R.bill ≤ E.ground.μ.real
      {ω | ∃ t ∈ Icc L U, E.supportRecord H false k ω = (t, Sum.inl w)} := by
  let : IsProbabilityMeasure E.ground.μ := E.ground.probability
  obtain ⟨good, _, hs, hp, hg⟩ := R.event
  apply hp.trans (measureReal_mono fun ω hω ↦ ?_)
  apply window_of_error (R.score ω) (fun _ _ ↦ R.scoreError) w ((hg ω hω).2) hL hLU
    (release ω (hs hω)).1 (release ω (hs hω)).2 hU hw (before ω (hs hω))
    (by linarith [qual ω (hs hω)])
  intro t ht _ j hj hout
  rw [calibration ω (hs hω) t ht j, calibration ω (hs hω) t ht w]
  have hd := (div_lt_iff₀ hscale).mp (gap j hj hout)
  nlinarith

theorem deferral_probability (rlo : ℝ) (k : ℕ) (hr0 : 0 ≤ rlo)
    (release : ∀ ω ∈ R.stream, rlo ≤ ((E.supportHistory ω).native H false).release k)
    (quiet : ∀ ω ∈ R.stream, ∀ t ∈ Icc rlo H,
      ∀ j, E.mind.reads.outputs j = true →
        R.score ω t j < E.mind.reads.actionBar - R.scoreError) :
    1 - R.bill ≤ E.ground.μ.real
      {ω | E.supportRecord H false k ω = emptyActionSlot (Fin N)} := by
  let : IsProbabilityMeasure E.ground.μ := E.ground.probability
  obtain ⟨good, _, hs, hp, hg⟩ := R.event
  apply hp.trans (measureReal_mono fun ω hω ↦ ?_)
  have hr := release ω (hs hω)
  apply deferral_of_error (R.score ω) (fun _ _ ↦ R.scoreError) ((hg ω hω).2) (hr0.trans hr)
  intro t ht j hj
  linarith [quiet ω (hs hω) t ⟨hr.trans ht.1, ht.2⟩ j hj]

end
end MindFormal.A630MenuSearch.LocalReference
