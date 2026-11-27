import MindFormal.Chapters.Ch02.ProbeActivityBounds
set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false

namespace MindFormal
noncomputable section
open Set MeasureTheory Filter Topology

variable {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]

theorem activity_guard_eq (G : PhysicalGlobalData N n T Λ) (i : Fin N)
    (t : ℝ) (hread : G.reads.attention (physicalReadState i (G.realPath t))=
      mindActivity (G.state t) i) :
    G.reads.guards true (G.realPath t) i=
      mindActivity (G.state t) i-max G.reads.awarenessBar G.reads.attentionBar := by
  change min (_-G.reads.awarenessBar)
    (G.reads.attention (physicalReadState i (G.realPath t))-G.reads.attentionBar)=_
  rw [hread]
  change min (mindActivity (G.state t) i-G.reads.awarenessBar)
    (mindActivity (G.state t) i-G.reads.attentionBar)=_
  rcases le_total G.reads.awarenessBar G.reads.attentionBar with h | h
  · rw [max_eq_right h,min_eq_right (by linarith)]
  · rw [max_eq_left h,min_eq_left (by linarith)]

theorem probe_rectangle_activity_tail {ν A lag d t : ℝ} (hν : 0 < ν)
    (hlag : 0 ≤ lag) (hd : 0 < d) (ht : lag+d ≤ t) :
    expConv ν 0 (studyPulse A lag d) t=
      A*(1-Real.exp (-ν*d))*Real.exp (-ν*(t-lag-d)) := by
  have he : expConv ν 0 (studyPulse A lag d) t=pulseTrace ν (studyPulse A lag d) t := by
    rw [expConv_eq]; simp [pulseTrace]
  rw [he,studyPulse_trace hν hlag hd.le (by linarith)]
  have hlt : lag < t := by linarith
  rw [ite_eq_left hlt]
  have hsecond : (if lag+d<t then A*(1-Real.exp (-ν*(t-lag-d))) else 0)=
      A*(1-Real.exp (-ν*(t-lag-d))) := by
    by_cases hs : lag+d<t
    · rw [ite_eq_left hs]
    · have hz : t-lag-d=0 := by linarith
      simp [hs,hz]
  rw [hsecond]
  have hexp : Real.exp (-ν*(t-lag))=Real.exp (-ν*(t-lag-d))*Real.exp (-ν*d) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [hexp]
  ring

/-- At its first possible native selection the probe has received no
earlier attention boost. Its activity is bounded by the unboosted
rectangle, with start, complete-target error and reflection/innovation
all charged. -/
theorem probe_activity_at_first_focus (G : PhysicalGlobalData N n T Λ) (probe : Fin N)
    {H t A lag d e0 dT bx : ℝ} {k : ℕ}
    (ht : 0 ≤ t) (htH : t ≤ H) (he0 : 0 ≤ e0) (hdT : 0 ≤ dT)
    (hstart : mindActivity (G.state 0) probe ≤ e0)
    (hnoise : ∀ s ∈ Icc 0 H, |G.driver s.toNNReal (.inr (.inl probe))| ≤ bx)
    (htarget : ∀ s ∈ Icc 0 H, G.pulse s probe=0 →
      G.target probe s-studyPulse A lag d s ≤ dT)
    (he : ((G.native H true).search k).event=some (t,probe))
    (hfirst : ∀ j < k, ∀ u, ((G.native H true).search j).event ≠ some (u,probe)) :
    mindActivity (G.state t) probe ≤
      expConv G.data.activity.ν 0 (studyPulse A lag d) t+e0+dT+2*bx := by
  apply physical_activity_upper G probe (studyPulse A lag d) ht htH he0 hdT hstart hnoise
    (studyPulse_integrable A lag d 0 t)
  filter_upwards [volume.ae_ne t] with s hst hs
  apply htarget s ⟨hs.1.le,hs.2.trans htH⟩
  rw [physicalGlobal_native_focus_field G H s ⟨hs.1.le,hs.2.trans htH⟩ probe]
  exact native_pulse_before_first (G.native H true) he hfirst (lt_of_le_of_ne hs.2 hst)

/-- (17.2): the first target's native absolute pause excludes every
middle-lag probe focus. Any alleged first probe focus would occur after
the earliest release, where its unboosted decaying activity is already
strictly below the actual IV guard. Other focus events are allowed. -/
theorem probe_excluded_by_absolute_pause (G : PhysicalGlobalData N n T Λ)
    (white probe : Fin N) (hne : white ≠ probe)
    {H fw fminus fplus lag d A e0 dT bx : ℝ}
    (hwhite : ((G.native H true).search 0).event=some (fw,white))
    (hfw : fw ∈ Icc fminus fplus) (hlag : 0 ≤ lag) (hd : 0 < d)
    (hA : 0 ≤ A) (he0 : 0 ≤ e0) (hdT : 0 ≤ dT)
    (hread : ∀ t ∈ Icc 0 H, G.reads.attention (physicalReadState probe (G.realPath t))=
      mindActivity (G.state t) probe)
    (hstart : mindActivity (G.state 0) probe ≤ e0)
    (hnoise : ∀ s ∈ Icc 0 H, |G.driver s.toNNReal (.inr (.inl probe))| ≤ bx)
    (htarget : ∀ s ∈ Icc 0 H, G.pulse s probe=0 →
      G.target probe s-studyPulse A lag d s ≤ dT)
    (hinside : lag+d < fminus+G.pause true)
    (hdecay : A*(1-Real.exp (-G.data.activity.ν*d))*
      Real.exp (-G.data.activity.ν*(fminus+G.pause true-lag-d))+e0+dT+2*bx <
        max G.reads.awarenessBar G.reads.attentionBar) :
    ∀ k t, ((G.native H true).search k).event ≠ some (t,probe) := by
  classical
  by_contra hn
  push Not at hn
  have hex : ∃ k, ∃ t, ((G.native H true).search k).event=some (t,probe) := hn
  let k := Nat.find hex
  obtain ⟨t,he⟩ := Nat.find_spec hex
  change ((G.native H true).search k).event=some (t,probe) at he
  have hfirst : ∀ j < k, ∀ u, ((G.native H true).search j).event ≠ some (u,probe) := by
    intro j hj u hu
    exact Nat.find_min hex hj ⟨u,hu⟩
  have hk : 0 < k := by
    by_contra h
    have hk0 : k=0 := by omega
    rw [hk0,hwhite] at he
    have hp := congrArg Prod.snd (Option.some.inj he)
    exact hne hp
  have hsep := native_event_separated (G.native H true) hk hwhite he
  have htH := ((G.native H true).search k).attained t probe he
  have ht0 : 0 ≤ t := (native_event_time_lower (G.native H true) k t probe he) |>.trans'
    (mul_nonneg (Nat.cast_nonneg _) (G.pause_pos true).le)
  have hx := probe_activity_at_first_focus G probe ht0 htH.2.1 he0 hdT hstart hnoise htarget he hfirst
  rw [probe_rectangle_activity_tail G.data.activity.ν_pos hlag hd (by linarith [hfw.1])] at hx
  have htail : Real.exp (-G.data.activity.ν*(t-lag-d)) ≤
      Real.exp (-G.data.activity.ν*(fminus+G.pause true-lag-d)) :=
    Real.exp_le_exp.mpr (by nlinarith [G.data.activity.ν_pos,hfw.1])
  have hfactor : 0 ≤ A*(1-Real.exp (-G.data.activity.ν*d)) := by
    apply mul_nonneg hA
    exact sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith [G.data.activity.ν_pos]))
  have hguard := htH.2.2
  rw [activity_guard_eq G probe t (hread t ⟨ht0,htH.2.1⟩)] at hguard
  have hm := mul_le_mul_of_nonneg_left htail hfactor
  linarith

end
end MindFormal
