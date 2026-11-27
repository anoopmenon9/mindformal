import MindFormal.Equations.NativeComparison
import MindFormal.Equations.NativeRaceCertificate
import MindFormal.Tools.HitBounds
set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false

namespace MindFormal
noncomputable section
open Set

/-- RP1.12's strict separation of the raised winner hit from every lowered
rival hit certifies the FIRST native winner, for any actual release in its
bracket. The raised hit must be finite. No derivative of an event time, actual
winner, actual timing bound, or terminal-only dominance is assumed. -/
theorem native_first_between_hits {N : ℕ} {guard score : ℝ → Fin N → ℝ}
    {release H rlo rhi U : ℝ} (S : NativeSearch guard score release H)
    (refGuard : ℝ → Fin N → ℝ) (error : Fin N → ℝ) (w : Fin N)
    (hr : release ∈ Icc rlo rhi)
    (enc : ∀ t ∈ Icc rlo H, ∀ j, |guard t j-refGuard t j| ≤ error j)
    (continuous_w : Continuous (fun t ↦ refGuard t w))
    (finite_w : hitTime (fun t ↦ refGuard t w) (error w) rhi H ≤ (U : WithTop ℝ))
    (separated : ∀ j, j ≠ w →
      hitTime (fun t ↦ refGuard t w) (error w) rhi H <
        hitTime (fun t ↦ refGuard t j) (-error j) rlo H) :
    ∃ t, S.event = some (t,w) ∧ t ∈ Icc rlo H ∧
      hitTime (fun s ↦ refGuard s w) (-error w) rlo H ≤ (t : WithTop ℝ) ∧
      (t : WithTop ℝ) ≤ hitTime (fun s ↦ refGuard s w) (error w) rhi H ∧ t ≤ U := by
  obtain ⟨u,hu,hut,huq,huU⟩ := hitTime_attained continuous_w finite_w
  have hu' : u ∈ Icc rlo H := ⟨hr.1.trans (hr.2.trans hut.1),hut.2⟩
  have hqual : 0 ≤ guard u w := by linarith [(abs_le.mp (enc u hu' w)).1]
  obtain ⟨t,j,he,htu⟩ := native_qualified_by S ⟨hr.2.trans hut.1,hut.2⟩ w hqual
  obtain ⟨hrt,htH,htq⟩ := S.attained t j he
  have htt : t ∈ Icc rlo H := ⟨hr.1.trans hrt,htH⟩
  have hjhit : hitTime (fun s ↦ refGuard s j) (-error j) rlo H ≤ (t : WithTop ℝ) :=
    hitTime_le htt (by linarith [(abs_le.mp (enc t htt j)).2])
  have hj : j = w := by
    by_contra hn
    have hs := separated j hn
    rw [hu] at hs
    exact (not_lt_of_ge ((WithTop.coe_le_coe.mpr htu).trans' hjhit)) hs
  subst j
  exact ⟨t,he,htt,hjhit,hu.symm ▸ WithTop.coe_le_coe.mpr htu,htu.trans huU⟩

/-- Reference nonqualification on the entire earliest eligible window
certifies native deferral, including a release after H. -/
theorem native_deferral_from_reference {N : ℕ} {guard score : ℝ → Fin N → ℝ}
    {release H rlo : ℝ} (S : NativeSearch guard score release H)
    (refGuard error : ℝ → Fin N → ℝ) (hr : rlo ≤ release)
    (enc : ∀ t ∈ Icc rlo H, ∀ j, |guard t j-refGuard t j| ≤ error t j)
    (quiet : ∀ t ∈ Icc rlo H, ∀ j, refGuard t j+error t j < 0) :
    S.event = none := by
  apply native_deferral_certificate S
  intro t ht j
  have ht' : t ∈ Icc rlo H := ⟨hr.trans ht.1,ht.2⟩
  linarith [(abs_le.mp (enc t ht' j)).2,quiet t ht' j]

/-- The reference need dominate only rivals whose upper guard can qualify.
This is the PG1.20 first-choice condition: a wrong score certified below its
bar imposes no requirement that the right score already qualify. It also
covers qualified releases and simultaneous candidates with a strict score gap. -/
theorem native_window_from_reference {N : ℕ} {guard score : ℝ → Fin N → ℝ}
    {release H d L U : ℝ} (S : NativeSearch guard score release H)
    (refGuard refScore : ℝ → Fin N → ℝ) (guardError scoreError : Fin N → ℝ)
    (w : Fin N) (hd : d ≤ release) (hLU : L ≤ U)
    (hr : release ≤ U) (hU : U ≤ H)
    (hg : ∀ t ∈ Icc (min d L) U, ∀ j, |guard t j-refGuard t j| ≤ guardError j)
    (hs : ∀ t ∈ Icc L U, ∀ j, |score t j-refScore t j| ≤ scoreError j)
    (before : ∀ t ∈ Ico d L, ∀ j, refGuard t j+guardError j < 0)
    (qualifies : guardError w ≤ refGuard U w)
    (dominates : ∀ t ∈ Icc L U, ∀ j, j ≠ w → 0 ≤ refGuard t j+guardError j →
      guardError w ≤ refGuard t w ∧
      refScore t j+scoreError j < refScore t w-scoreError w) :
    ∃ t ∈ Icc L U, S.event = some (t,w) := by
  apply native_first_certificate S w hr hU
  · intro t hrt ht j
    have he := (abs_le.mp (hg t
      ⟨(min_le_left d L).trans (hd.trans hrt),ht.le.trans hLU⟩ j)).2
    linarith [before t ⟨hd.trans hrt,ht⟩ j]
  · have he := (abs_le.mp (hg U
      ⟨(min_le_left d L).trans (hd.trans hr),le_rfl⟩ w)).1
    linarith
  · intro t ht j hj hq
    have htt : t ∈ Icc (min d L) U := ⟨(min_le_right d L).trans ht.1,ht.2⟩
    have hdw := dominates t ht j hj (by linarith [(abs_le.mp (hg t htt j)).2])
    have hgw := (abs_le.mp (hg t htt w)).1
    have hsj := (abs_le.mp (hs t ht j)).2
    have hsw := (abs_le.mp (hs t ht w)).1
    exact ⟨by linarith [hdw.1],by linarith [hdw.2]⟩

end
end MindFormal
