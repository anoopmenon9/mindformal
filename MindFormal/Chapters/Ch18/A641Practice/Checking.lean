import MindFormal.Run.A641Practice.NativeEnvelopes
import MindFormal.Run.SupportRecords
import MindFormal.Run.NativeRecordSpace
import MindFormal.Chapters.Ch18.NoiseBudget
import MindTag

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A641Practice
noncomputable section
open Set
open scoped NNReal BigOperators
variable {Ω J T Λ : Type*} [MeasurableSpace Ω] [Fintype J] [Fintype T] [Fintype Λ]
  {N n : ℕ}

/-- A checking route below its complete finite upper envelope has not
completed when the actual V race commits. Qualification and every output
rival are checked against the native score. Independently, the full-pool
activity budget, including discounted entering mass and each reflected
innovation allowance, bounds simultaneous factor capacity. Neither clock
patience nor an unobserved factor adds another normalization pool. -/
@[clause "23.9" 22]
theorem result_23_9_22_L646 (E : StateExperiment Ω N n T Λ J) (ω : Ω) (H : ℝ≥0)
    (i w : Fin N) (lo hi noise : ℝ)
    (Q : ActivityWindow (E.supportHistory ω) i 0 H lo hi noise)
    (hstart : (E.supportHistory ω).x 0 i+2*noise<E.mind.reads.awarenessBar)
    (hend : referenceActivity E.mind.activity.ν hi ((E.supportHistory ω).x 0 i) H+
      2*noise<E.mind.reads.awarenessBar)
    (hw : E.mind.reads.outputs w=true)
    (hqual : E.mind.reads.actionBar≤
      (E.supportHistory ω).reads.scores false ((E.supportHistory ω).realPath H) w)
    (hrivals : ∀ t∈Icc (0:ℝ) H,∀ j,j≠w → E.mind.reads.outputs j=true →
      (E.supportHistory ω).reads.scores false ((E.supportHistory ω).realPath t) j<
        E.mind.reads.actionBar)
    (b : Fin N → ℝ)
    (hnoise : ∀ j s,s∈Icc (0:ℝ) H →
      |(E.supportHistory ω).driver s.toNNReal (.inr (.inl j))|≤b j) :
    (∃ t∈Icc (0:ℝ) H,E.supportRecord H false 0 ω=(t,Sum.inl w) ∧
      ∀ s∈Icc 0 t,(E.supportHistory ω).x s i<E.mind.reads.awarenessBar) ∧
    ∀ t∈Icc (0:ℝ) H,∀ α,
      ((Finset.univ.filter (fun j ↦ α≤(E.supportHistory ω).x t j)).card:ℝ)*α≤
        Real.exp (-E.mind.activity.ν*t)*(∑ j,(E.supportHistory ω).x 0 j)+
        LoadRegions.rise E.mind.activity.ν t*(1-E.mind.activity.g)+2*∑ j,b j := by
  classical
  let G := E.supportHistory ω
  have hmiss := Q.no_hit hstart (by
    change referenceActivity E.mind.activity.ν hi ((E.supportHistory ω).x 0 i) (H-0)+
      2*noise<E.mind.reads.awarenessBar
    simpa only [sub_zero] using hend)
  have guard (t : ℝ) (j : Fin N) : G.reads.guards false (G.realPath t) j=
      if E.mind.reads.outputs j then G.reads.scores false (G.realPath t) j-E.mind.reads.actionBar
        else -1 := rfl
  obtain ⟨t,ht,he⟩ := native_first_certificate ((G.native H false).search 0) w
    (L:=0) (U:=H) (by rw [(G.native H false).initial_release];exact H.coe_nonneg)
    le_rfl (fun s hs hlt _ ↦ by rw [(G.native H false).initial_release] at hs;linarith)
    (by rw [guard,ite_eq_left hw];exact sub_nonneg.mpr hqual)
    (by
      intro s hs j hj hq
      rw [guard] at hq
      split_ifs at hq with ho
      · exact False.elim ((not_le_of_gt (hrivals s hs j hj ho)) (sub_nonneg.mp hq))
      · norm_num at hq)
  refine ⟨⟨t,ht,?_,fun s hs ↦ hmiss s ⟨hs.1,hs.2.trans ht.2⟩⟩,?_⟩
  · rw [E.support_record_eq,he]
    rfl
  · intro s hs α
    exact (FourReads.aware_count_own G s α).trans (FourReads.activity_sum_own G hs b hnoise)

end
end MindFormal.A641Practice
