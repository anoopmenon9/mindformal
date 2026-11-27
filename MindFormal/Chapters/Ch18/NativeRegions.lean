import MindFormal.Chapters.Ch18.MarkError
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.FourReads
noncomputable section
open Set MeasureTheory
open scoped NNReal

variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]
variable {E : StateExperiment Ω N n T Λ J} {H : ℝ≥0} {B : OwnBox E H}

/-- RM1.12's inner region with the winner's raised requirement and
each rival's lowered requirement, on the actual first native search. The
held formula and error ceiling are tests of the computed coefficients.
Every output is retained, and the event pays the original own-noise bill. -/
theorem native_inner_region (C : LoadComparison B) (R : OutputComparison C)
    (hH : H ≤ E.horizon) (e target need : Fin N → ℝ)
    (he : ∀ i, 0 ≤ e i) (hn : ∀ i, e i < need i)
    (held : ∀ t ∈ Icc (0 : ℝ) H, ∀ i,
      R.score t i = referenceActivity E.mind.activity.ν (target i) 0 t +
        E.mind.reads.actionBar - need i)
    (error : ∀ t ∈ Icc (0 : ℝ) H, ∀ i, R.error t i ≤ e i)
    (w : Fin N) (hw : E.mind.reads.outputs w = true)
    (deadline : need w + e w ≤ referenceActivity E.mind.activity.ν (target w) 0 H)
    (pairs : ∀ j, j ≠ w → E.mind.reads.outputs j = true → 0 < target j →
      (need w + e w) * target j < (need j - e j) * target w) :
    1 - B.errorProbability ≤ E.ground.μ.real
      {ω | firstMark (fun k ↦ E.supportRecord H false k ω) = some w} := by
  have : IsProbabilityMeasure E.ground.μ := E.ground.probability
  obtain ⟨good,_,_,hp,hg⟩ := R.event hH
  apply hp.trans (measureReal_mono (fun ω hω ↦ ?_))
  let G := E.supportHistory ω
  let S := (G.native H false).search 0
  obtain ⟨t,_,hit⟩ := native_finite_inner_coordinates E.mind.reads.outputs
    E.mind.reads.actionBar E.mind.activity.ν H e target need _ S
    (G.native H false).initial_release
    E.mind.activity.ν_pos H.coe_nonneg he hn (fun t ht i ↦ by
      rw [← held t ht i]
      exact (hg ω hω t ht i).trans (error t ht i)) w hw deadline pairs
  change firstMark (fun k ↦ E.supportRecord H false k ω) = some w
  rw [firstMark_own]
  change S.event.map Prod.snd = some w
  rw [hit]
  rfl

/-- RM1.12's necessary outer region on one common event: every native
first winner passes its lowered deadline and all lowered-versus-raised
cross-products. The score error is computed separately for each port. -/
theorem native_outer_region (C : LoadComparison B) (R : OutputComparison C)
    (hH : H ≤ E.horizon) (e target need : Fin N → ℝ)
    (hn : ∀ i, e i < need i)
    (held : ∀ t ∈ Icc (0 : ℝ) H, ∀ i,
      R.score t i = referenceActivity E.mind.activity.ν (target i) 0 t +
        E.mind.reads.actionBar - need i)
    (error : ∀ t ∈ Icc (0 : ℝ) H, ∀ i, R.error t i ≤ e i) :
    ∃ good : Set Ω, MeasurableSet good ∧ 1 - B.errorProbability ≤ E.ground.μ.real good ∧
      ∀ ω ∈ good, ∀ t w,
        (((E.supportHistory ω).native H false).search 0).event = some (t,w) →
        need w - e w ≤ referenceActivity E.mind.activity.ν (target w) 0 H ∧
          ∀ j, E.mind.reads.outputs j = true → 0 < target j →
            (need w - e w) * target j ≤ (need j + e j) * target w := by
  obtain ⟨good,hm,_,hp,hg⟩ := R.event hH
  refine ⟨good,hm,hp,fun ω hω t w hit ↦ ?_⟩
  let G := E.supportHistory ω
  let S := (G.native H false).search 0
  exact native_finite_outer_coordinates E.mind.reads.outputs
    E.mind.reads.actionBar E.mind.activity.ν H e target need _ S
    (G.native H false).initial_release
    E.mind.activity.ν_pos hn
    (fun t ht i ↦ by rw [← held t ht i]; exact (hg ω hω t ht i).trans (error t ht i)) hit

end
end MindFormal.FourReads
