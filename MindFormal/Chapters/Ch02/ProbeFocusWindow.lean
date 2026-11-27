import MindFormal.Chapters.Ch02.ProbePauseExclusion
set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false

namespace MindFormal
noncomputable section
open Set MeasureTheory Filter Topology

variable {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]

/-- The actual reflected activity is above any complete-target lower
envelope, up to its target and own innovation errors. -/
theorem probe_activity_lower (G : PhysicalGlobalData N n T Λ) (probe : Fin N)
    {H t dT bx : ℝ} (ref : ℝ → ℝ) (ht : 0 ≤ t) (htH : t ≤ H) (hdT : 0 ≤ dT)
    (href : IntervalIntegrable ref volume 0 t)
    (hnoise : ∀ s ∈ Icc 0 H, |G.driver s.toNNReal (.inr (.inl probe))| ≤ bx)
    (htarget : ∀ᵐ s : ℝ, s ∈ Ioc 0 t → ref s-G.target probe s ≤ dT) :
    expConv G.data.activity.ν 0 ref t-dT-2*bx ≤ mindActivity (G.state t) probe := by
  have hξ := G.activity_near_targetConv probe hnoise t ⟨ht,htH⟩
  have hfilter := expConv_upper_error_ae (x := 0) (y := mindActivity (G.state 0) probe)
    G.data.activity.ν_pos ht (le_refl (0 : ℝ)) hdT href (G.target_integrable probe ht)
    (by have h0 := (G.realPath 0).property.1 probe; change 0 ≤ mindActivity (G.state 0) probe at h0
        linarith) htarget
  change |mindActivity (G.state t) probe-expConv G.data.activity.ν
    (mindActivity (G.state 0) probe) (G.target probe) t| ≤ _ at hξ
  linarith [(abs_le.mp hξ).1]

/-- The next native focus is the later probe in the computed first-hit
window. Its remaining release comes from the white target's actual focus;
qualification, rivals and earliest time are derived from the envelopes. -/
theorem probe_later_native_focus (G : PhysicalGlobalData N n T Λ)
    (white probe : Fin N) (hne : white ≠ probe)
    {H fw A lag d e0 dT bx L U : ℝ}
    (hwhite : ((G.native H true).search 0).event=some (fw,white))
    (hL : fw+G.pause true ≤ L) (hLU : L ≤ U) (hUH : U ≤ H)
    (he0 : 0 ≤ e0) (hdT : 0 ≤ dT)
    (hread : ∀ t ∈ Icc 0 H, G.reads.attention (physicalReadState probe (G.realPath t))=
      mindActivity (G.state t) probe)
    (hstart : mindActivity (G.state 0) probe ≤ e0)
    (hnoise : ∀ s ∈ Icc 0 H, |G.driver s.toNNReal (.inr (.inl probe))| ≤ bx)
    (htargetU : ∀ s ∈ Icc 0 H, G.pulse s probe=0 →
      G.target probe s-studyPulse A lag d s ≤ dT)
    (htargetL : ∀ s ∈ Icc 0 H, studyPulse A lag d s-G.target probe s ≤ dT)
    (hbefore : ∀ t ∈ Ico (fw+G.pause true) L,
      expConv G.data.activity.ν 0 (studyPulse A lag d) t+e0+dT+2*bx <
        max G.reads.awarenessBar G.reads.attentionBar)
    (hqual : max G.reads.awarenessBar G.reads.attentionBar ≤
      expConv G.data.activity.ν 0 (studyPulse A lag d) U-e0-dT-2*bx)
    (hrivals : ∀ t ∈ Icc (fw+G.pause true) U, ∀ i, i ≠ probe →
      G.reads.guards true (G.realPath t) i < 0) :
    ∃ f ∈ Icc L U, ((G.native H true).search 1).event=some (f,probe) := by
  have hfw0 := native_event_time_lower (G.native H true) 0 fw white hwhite
  simp only [Nat.cast_zero,zero_mul] at hfw0
  have hrel : (G.native H true).release 1=fw+G.pause true :=
    (G.native H true).next_release 0 fw white hwhite
  have hU0 : 0 ≤ U := by linarith [G.pause_pos true]
  have hxU := probe_activity_lower G probe (studyPulse A lag d) hU0 hUH hdT
    (studyPulse_integrable A lag d 0 U) hnoise (by
      filter_upwards [] with s hs
      exact htargetL s ⟨hs.1.le,hs.2.trans hUH⟩)
  have hqU : 0 ≤ G.reads.guards true (G.realPath U) probe := by
    rw [activity_guard_eq G probe U (hread U ⟨hU0,hUH⟩)]
    linarith
  obtain ⟨f,hf,he⟩ := native_first_certificate ((G.native H true).search 1) probe
    (by rw [hrel]; exact hL.trans hLU) hUH
    (L := fw+G.pause true) (by intro t hrt ht; rw [hrel] at hrt; linarith) hqU (by
      intro t ht i hi hqi
      exact False.elim ((not_lt_of_ge hqi) (hrivals t ht i hi)))
  have hf0 : 0 ≤ f := by linarith [G.pause_pos true,hf.1]
  have hfirst : ∀ j < 1, ∀ u, ((G.native H true).search j).event ≠ some (u,probe) := by
    intro j hj u hu
    have hj0 : j=0 := by omega
    rw [hj0,hwhite] at hu
    exact hne (congrArg Prod.snd (Option.some.inj hu))
  have hLf : L ≤ f := by
    by_contra hn
    have hup := probe_activity_at_first_focus G probe hf0 (hf.2.trans hUH) he0 hdT
      hstart hnoise htargetU he hfirst
    have hbef := hbefore f ⟨hf.1,not_le.mp hn⟩
    have hguard := ((G.native H true).search 1).attained f probe he |>.2.2
    rw [activity_guard_eq G probe f (hread f ⟨hf0,hf.2.trans hUH⟩)] at hguard
    linarith
  exact ⟨f,⟨hLf,hf.2⟩,he⟩

end
end MindFormal
