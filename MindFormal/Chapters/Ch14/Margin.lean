import MindFormal.Tools.HitBounds
import MindFormal.Chapters.Ch13.Transfer
set_option linter.style.header false

namespace MindFormal.RevealedChoice
noncomputable section
open Set MeasureTheory
open scoped NNReal
variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]
variable {E : StateExperiment Ω N n T Λ J} {H : ℝ≥0}
  {B : OwnBox E H} {C : LoadComparison B} (R : OutputComparison C)

/-- RP1.13's computed reference scores are continuous, including the cell
boundaries. This follows from the finite convolution formula and admitted read. -/
theorem comparison_score_continuous (i : Fin N) : Continuous (fun t ↦ R.score t i) := by
  unfold OutputComparison.score physicalReadReal LoadComparison.reference
    piecewiseComparison comparisonWeight
  fun_prop

/-- The strict separation of the raised winner's infimum from every lowered
rival's infimum selects that output in the actual native search. The score
enclosure is a deterministic helper; `margin_event` supplies it on own noise. -/
theorem race_of_error {ω : Ω} {k : ℕ} {e rlo rhi : ℝ}
    (hr0 : 0 ≤ rlo)
    (hr : ((E.supportHistory ω).native H false).release k ∈ Icc rlo rhi)
    (enc : ∀ t ∈ Icc (0 : ℝ) H, ∀ i,
      |(E.supportHistory ω).reads.scores false ((E.supportHistory ω).realPath t) i -
        R.score t i| ≤ e)
    (w : Fin N) (hw : E.mind.reads.outputs w = true)
    (deadline : hitTime (fun t ↦ R.score t w) (E.mind.reads.actionBar + e) rhi H ≤ ↑(H : ℝ))
    (separation : ∀ j, j ≠ w → E.mind.reads.outputs j = true →
      hitTime (fun t ↦ R.score t w) (E.mind.reads.actionBar + e) rhi H <
        hitTime (fun t ↦ R.score t j) (E.mind.reads.actionBar - e) rlo H) :
    ∃ t ∈ Icc (0 : ℝ) H, E.supportRecord H false k ω = (t, Sum.inl w) ∧
      hitTime (fun t ↦ R.score t w) (E.mind.reads.actionBar - e) rlo H ≤ (t : WithTop ℝ) ∧
      (t : WithTop ℝ) ≤ hitTime (fun t ↦ R.score t w) (E.mind.reads.actionBar + e) rhi H := by
  let G := E.supportHistory ω
  let S := (G.native H false).search k
  obtain ⟨U,hU,htU,hqU,-⟩ := hitTime_attained (comparison_score_continuous R w) deadline
  have hU0 : 0 ≤ U := hr0.trans (hr.1.trans (hr.2.trans htU.1))
  have qual : 0 ≤ G.reads.guards false (G.realPath U) w := by
    change 0 ≤ if E.mind.reads.outputs w then _ - E.mind.reads.actionBar else -1
    rw [ite_eq_left hw]
    change 0 ≤ (E.supportHistory ω).reads.scores false
      ((E.supportHistory ω).realPath U) w - E.mind.reads.actionBar
    have hh := (abs_le.mp (enc U ⟨hU0,htU.2⟩ w)).1
    linarith
  obtain ⟨t,j,hit,ht⟩ := native_qualified_by S ⟨hr.2.trans htU.1,htU.2⟩ w qual
  obtain ⟨hrt,htH,hq⟩ := S.attained t j hit
  have ht0 : 0 ≤ t := hr0.trans (hr.1.trans hrt)
  have hj : E.mind.reads.outputs j = true := by
    change 0 ≤ if E.mind.reads.outputs j then _ - E.mind.reads.actionBar else -1 at hq
    split_ifs at hq with h
    · exact h
    · norm_num at hq
  have low : hitTime (fun t ↦ R.score t j) (E.mind.reads.actionBar - e) rlo H ≤
      (t : WithTop ℝ) := by
    apply hitTime_le ⟨hr.1.trans hrt,htH⟩
    change 0 ≤ if E.mind.reads.outputs j then _ - E.mind.reads.actionBar else -1 at hq
    rw [ite_eq_left hj] at hq
    change 0 ≤ (E.supportHistory ω).reads.scores false
      ((E.supportHistory ω).realPath t) j - E.mind.reads.actionBar at hq
    have hh := (abs_le.mp (enc t ⟨ht0,htH⟩ j)).2
    linarith
  have high : (t : WithTop ℝ) ≤
      hitTime (fun t ↦ R.score t w) (E.mind.reads.actionBar + e) rhi H := by
    rw [hU]
    exact WithTop.coe_le_coe.mpr ht
  have hjw : j = w := by
    by_contra hn
    exact (separation j hn hj).not_ge (low.trans high)
  subst j
  exact ⟨t,⟨ht0,htH⟩,by rw [E.support_record_eq H false k ω,hit]; rfl,low,high⟩

/-- RP1.13 on one common measurable event from the existing computed
certificate. The release bracket is the entry's clock-control hold on its
stream event; every writer, focus mode and sensed return is in the box bill.
Each output gets both hit bounds, even when either eligible interval is empty. -/
theorem margin_event (hH : H ≤ E.horizon) (e rlo rhi : ℝ) (k : ℕ)
    (hr0 : 0 ≤ rlo)
    (release : ∀ ω ∈ B.stream,
      ((E.supportHistory ω).native H false).release k ∈ Icc rlo rhi)
    (error : ∀ t ∈ Icc (0 : ℝ) H, ∀ i, R.error t i ≤ e) :
    ∃ good : Set Ω, MeasurableSet good ∧ good ⊆ B.stream ∧
      1 - B.errorProbability ≤ E.ground.μ.real good ∧
      ∀ ω ∈ good,
        (∀ i,
          hitTime (fun t ↦ R.score t i) (E.mind.reads.actionBar - e) rlo H ≤
            hitTime (fun t ↦ (E.supportHistory ω).reads.scores false
              ((E.supportHistory ω).realPath t) i) E.mind.reads.actionBar
              (((E.supportHistory ω).native H false).release k) H ∧
          hitTime (fun t ↦ (E.supportHistory ω).reads.scores false
              ((E.supportHistory ω).realPath t) i) E.mind.reads.actionBar
              (((E.supportHistory ω).native H false).release k) H ≤
            hitTime (fun t ↦ R.score t i) (E.mind.reads.actionBar + e) rhi H) ∧
        (∀ w, E.mind.reads.outputs w = true →
          hitTime (fun t ↦ R.score t w) (E.mind.reads.actionBar + e) rhi H ≤ ↑(H : ℝ) →
          (∀ j, j ≠ w → E.mind.reads.outputs j = true →
            hitTime (fun t ↦ R.score t w) (E.mind.reads.actionBar + e) rhi H <
              hitTime (fun t ↦ R.score t j) (E.mind.reads.actionBar - e) rlo H) →
          ∃ t ∈ Icc (0 : ℝ) H, E.supportRecord H false k ω = (t, Sum.inl w) ∧
            hitTime (fun t ↦ R.score t w) (E.mind.reads.actionBar - e) rlo H ≤ (t : WithTop ℝ) ∧
            (t : WithTop ℝ) ≤
              hitTime (fun t ↦ R.score t w) (E.mind.reads.actionBar + e) rhi H) ∧
        (∀ t w, (((E.supportHistory ω).native H false).search k).event = some (t,w) →
          t ∈ Icc (((E.supportHistory ω).native H false).release k) H ∧
          E.mind.reads.outputs w = true ∧ E.mind.reads.actionBar ≤ R.score t w + e ∧
          ∀ s, ((E.supportHistory ω).native H false).release k ≤ s → s < t →
            ∀ j, E.mind.reads.outputs j = true → R.score s j - e < E.mind.reads.actionBar) := by
  obtain ⟨good,hm,hs,hp,he⟩ := R.event hH
  refine ⟨good,hm,hs,hp,fun ω hω ↦ ?_⟩
  have enc := fun t ht i ↦ (he ω hω t ht i).trans (error t ht i)
  have hr := release ω (hs hω)
  exact ⟨fun i ↦ hitTime_sandwich hr
    (fun t ht ↦ enc t ⟨hr0.trans ht.1,ht.2⟩ i),
    (fun w hw hd hp ↦ race_of_error R hr0 hr enc w hw hd hp),
    fun _ _ hit ↦ R.outer_of_error (fun _ _ ↦ e) enc (hr0.trans hr.1) hit⟩

/-- The separated winner, and any time bin containing its whole enlarged
interval, have the original computed probability bound. The bin may be
half-open; containment, not equality to a reference timestamp, is required. -/
theorem race_bin_probability (hH : H ≤ E.horizon) (e rlo rhi : ℝ) (k : ℕ)
    (hr0 : 0 ≤ rlo)
    (release : ∀ ω ∈ B.stream,
      ((E.supportHistory ω).native H false).release k ∈ Icc rlo rhi)
    (error : ∀ t ∈ Icc (0 : ℝ) H, ∀ i, R.error t i ≤ e)
    (w : Fin N) (hw : E.mind.reads.outputs w = true)
    (deadline : hitTime (fun t ↦ R.score t w) (E.mind.reads.actionBar + e) rhi H ≤ ↑(H : ℝ))
    (separation : ∀ j, j ≠ w → E.mind.reads.outputs j = true →
      hitTime (fun t ↦ R.score t w) (E.mind.reads.actionBar + e) rhi H <
        hitTime (fun t ↦ R.score t j) (E.mind.reads.actionBar - e) rlo H)
    (bin : Set ℝ) (hbin : MeasurableSet bin)
    (contains : ∀ t ∈ Icc (0 : ℝ) H,
      hitTime (fun t ↦ R.score t w) (E.mind.reads.actionBar - e) rlo H ≤ (t : WithTop ℝ) →
      (t : WithTop ℝ) ≤ hitTime (fun t ↦ R.score t w) (E.mind.reads.actionBar + e) rhi H →
      t ∈ bin) :
    MeasurableSet {ω | ∃ t ∈ Icc (0 : ℝ) H,
      t ∈ bin ∧ E.supportRecord H false k ω = (t, Sum.inl w)} ∧
    1 - B.errorProbability ≤ E.ground.μ.real
      {ω | ∃ t ∈ Icc (0 : ℝ) H, t ∈ bin ∧ E.supportRecord H false k ω = (t, Sum.inl w)} := by
  let : IsProbabilityMeasure E.ground.μ := E.ground.probability
  constructor
  · convert OutputComparison.bin_measurable (E := E) (H := H) k w
      (Icc (0 : ℝ) H ∩ bin) (measurableSet_Icc.inter hbin) using 1
    ext ω
    simp only [mem_ofPred_eq,mem_inter_iff]
    constructor
    · rintro ⟨t,ht,hb,he⟩
      exact ⟨t,⟨ht,hb⟩,he⟩
    · rintro ⟨t,⟨ht,hb⟩,he⟩
      exact ⟨t,ht,hb,he⟩
  obtain ⟨good,-,-,hp,hg⟩ := margin_event R hH e rlo rhi k hr0 release error
  apply hp.trans (measureReal_mono (fun ω hω ↦ ?_))
  obtain ⟨t,ht,hit,lo,hi⟩ := (hg ω hω).2.1 w hw deadline separation
  exact ⟨t,ht,contains t ht lo hi,hit⟩

/-- The already-qualified release alternative applies `release_probability`
to the existing certificate. Every native output, including an unoffered
one, is covered by the strict two-error score gap. -/
theorem qualified_release_probability (hH : H ≤ E.horizon) (e rlo rhi : ℝ) (k : ℕ)
    (hr0 : 0 ≤ rlo) (hrr : rlo ≤ rhi) (hrH : rhi ≤ H)
    (release : ∀ ω ∈ B.stream,
      ((E.supportHistory ω).native H false).release k ∈ Icc rlo rhi)
    (error : ∀ t ∈ Icc (0 : ℝ) H, ∀ i, R.error t i ≤ e)
    (w : Fin N) (hw : E.mind.reads.outputs w = true)
    (qual : ∀ t ∈ Icc rlo rhi, E.mind.reads.actionBar + e ≤ R.score t w)
    (gap : ∀ t ∈ Icc rlo rhi, ∀ j, j ≠ w → E.mind.reads.outputs j = true →
      2 * e < R.score t w - R.score t j) :
    1 - B.errorProbability ≤ E.ground.μ.real
      {ω | ∃ t ∈ Icc rlo rhi, E.supportRecord H false k ω = (t, Sum.inl w)} := by
  apply R.release_probability hH k w hr0 hr0 hrr le_rfl hrH release hw
  · intro t ht
    exact (not_lt_of_ge ht.1 ht.2).elim
  · have he := error rhi ⟨hr0.trans hrr,hrH⟩ w
    have hq := qual rhi ⟨hrr,le_rfl⟩
    linarith
  · intro t ht j hj hout
    have htH : t ∈ Icc (0 : ℝ) H := ⟨hr0.trans ht.1,ht.2.trans hrH⟩
    linarith [gap t ht j hj hout,error t htH j,error t htH w]

/-- Under the qualified-release alternative, the two reference hit bounds
are precisely the two eligibility endpoints, rather than a nominal timestamp. -/
theorem qualified_release_bounds (e rlo rhi : ℝ) (hrr : rlo ≤ rhi) (hrH : rhi ≤ H)
    (he : 0 ≤ e) (w : Fin N)
    (qual : ∀ t ∈ Icc rlo rhi, E.mind.reads.actionBar + e ≤ R.score t w) :
    hitTime (fun t ↦ R.score t w) (E.mind.reads.actionBar - e) rlo H = (rlo : WithTop ℝ) ∧
    hitTime (fun t ↦ R.score t w) (E.mind.reads.actionBar + e) rhi H = (rhi : WithTop ℝ) := by
  exact ⟨hitTime_at_release (hrr.trans hrH) (by linarith [qual rlo ⟨le_rfl,hrr⟩]),
    hitTime_at_release hrH (qual rhi ⟨hrr,le_rfl⟩)⟩

omit R in
/-- Any actual timed window, including the qualified-release window, can
be reported in a containing bin without spending more failure probability.
This is monotonicity of the already measurable native record law. -/
theorem window_bin_mono (k : ℕ) (w : Fin N) (L U : ℝ) (bin : Set ℝ)
    (contains : Icc L U ⊆ bin) :
    E.ground.μ.real {ω | ∃ t ∈ Icc L U, E.supportRecord H false k ω = (t, Sum.inl w)} ≤
      E.ground.μ.real {ω | ∃ t ∈ bin, E.supportRecord H false k ω = (t, Sum.inl w)} := by
  let : IsProbabilityMeasure E.ground.μ := E.ground.probability
  exact measureReal_mono (fun _ ⟨t,ht,he⟩ ↦ ⟨t,contains ht,he⟩)

/-- Upper comparison scores strictly below the bar certify the actual
deferral record with the same bill. Late eligibility is included automatically. -/
theorem deferral_probability (hH : H ≤ E.horizon) (e rlo : ℝ) (k : ℕ)
    (hr0 : 0 ≤ rlo)
    (release : ∀ ω ∈ B.stream, rlo ≤ ((E.supportHistory ω).native H false).release k)
    (error : ∀ t ∈ Icc (0 : ℝ) H, ∀ i, R.error t i ≤ e)
    (quiet : ∀ t ∈ Icc rlo H, ∀ j, E.mind.reads.outputs j = true →
      R.score t j < E.mind.reads.actionBar - e) :
    1 - B.errorProbability ≤ E.ground.μ.real
      {ω | E.supportRecord H false k ω = emptyActionSlot (Fin N)} := by
  let : IsProbabilityMeasure E.ground.μ := E.ground.probability
  obtain ⟨good,-,hs,hp,he⟩ := R.event hH
  apply hp.trans (measureReal_mono (fun ω hω ↦ ?_))
  have hr := release ω (hs hω)
  apply R.deferral_of_error (fun _ _ ↦ e)
    (fun t ht i ↦ (he ω hω t ht i).trans (error t ht i)) (hr0.trans hr)
  intro t ht j hj
  linarith [quiet t ⟨hr.trans ht.1,ht.2⟩ j hj]

end
end MindFormal.RevealedChoice
