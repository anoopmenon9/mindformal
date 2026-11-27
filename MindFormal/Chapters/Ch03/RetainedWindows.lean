import MindFormal.Chapters.Ch03.InitialRatingRun
set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false

namespace MindFormal
noncomputable section
open Set

/-- FR9--FR10 for the native search after the actual prompt and the
actual remaining release. Unreachable rivals retain their infinite clocks.
Qualification persists after crossing, so a late release is included. -/
theorem retained_own_native_window {N : ℕ} {guard score : ℝ → Fin N → ℝ}
    {release H ν p h e rminus rplus : ℝ}
    (S : NativeSearch guard score release H) (x : ℝ → Fin N → ℝ)
    (outputs : Fin N → Bool) (winner : Fin N)
    (aMinus aPlus zMinus zPlus : Fin N → ℝ)
    (hν : 0 < ν) (he : 0 < e) (hr0 : 0 ≤ rminus)
    (hrange : p+rminus ≤ release ∧ release ≤ p+rplus)
    (hout : outputs winner=true)
    (hstart : ∀ i, zPlus i < h-e)
    (hstartOrder : ∀ i, zMinus i ≤ zPlus i)
    (htargetOrder : ∀ i, aMinus i ≤ aPlus i)
    (hreach : h+e < aMinus winner)
    (hH : p+max rplus (passageTime ν (aMinus winner) (zMinus winner) (h+e)) ≤ H)
    (hread : ∀ t ∈ Icc p
        (p+max rplus (passageTime ν (aMinus winner) (zMinus winner) (h+e))), ∀ i,
      0 ≤ guard t i ↔ outputs i=true ∧ h ≤ x t i)
    (henclosure : ∀ t ∈ Icc p
        (p+max rplus (passageTime ν (aMinus winner) (zMinus winner) (h+e))), ∀ i,
      referenceActivity ν (aMinus i) (zMinus i) (t-p)-e ≤ x t i ∧
        x t i ≤ referenceActivity ν (aPlus i) (zPlus i) (t-p)+e)
    (hrivals : ∀ j, j ≠ winner → outputs j=true →
      (max rplus (passageTime ν (aMinus winner) (zMinus winner) (h+e)) : WithTop ℝ) <
        extendedPassageTime ν (aPlus j) (zPlus j) (h-e)) :
    ∃ t ∈ Icc
      (p+max rminus (passageTime ν (aPlus winner) (zPlus winner) (h-e)))
      (p+max rplus (passageTime ν (aMinus winner) (zMinus winner) (h+e))),
      S.event=some (t,winner) := by
  let U := max rplus (passageTime ν (aMinus winner) (zMinus winner) (h+e))
  let L := max rminus (passageTime ν (aPlus winner) (zPlus winner) (h-e))
  have hsM : zMinus winner < h+e := by linarith [hstart winner,hstartOrder winner]
  have hrU : release ≤ p+U := by dsimp [U]; linarith [hrange.2,le_max_left rplus (passageTime ν (aMinus winner) (zMinus winner) (h+e))]
  have hU0 : 0 ≤ U := (passageTime_pos hν hsM hreach).le.trans (le_max_right _ _)
  have hreachPlus : h-e < aPlus winner := by linarith [htargetOrder winner]
  have hLU : L ≤ U := by
    have hqual : h+e ≤ referenceActivity ν (aMinus winner) (zMinus winner) U :=
      (qualification_iff hν hsM hreach).mpr (le_max_right _ _)
    have hm := referenceActivity_mono_parameters hν.le hU0
      (htargetOrder winner) (hstartOrder winner)
    have hlow : h-e ≤ referenceActivity ν (aPlus winner) (zPlus winner) U := by linarith
    have htime := (qualification_iff hν (hstart winner) hreachPlus).mp hlow
    exact max_le (le_trans (by linarith [hrange.1,hrange.2] : rminus ≤ rplus)
      (le_max_left _ _)) htime
  have hL0 : 0 ≤ L := hr0.trans (le_max_left _ _)
  have rival_quiet (t : ℝ) (ht : t ∈ Icc p (p+U))
      (j : Fin N) (hj : j ≠ winner) (ho : outputs j=true) : x t j < h := by
    have ht0 : 0 ≤ t-p := by linarith [ht.1]
    have htu : t-p ≤ U := by linarith [ht.2]
    have hbelow : referenceActivity ν (aPlus j) (zPlus j) (t-p) < h-e := by
      apply lt_of_not_ge
      intro hqual
      have hhit := (extendedPassageTime_iff hν ht0).mpr ⟨t-p,ht0,le_rfl,hqual⟩
      exact (not_le_of_gt (hrivals j hj ho))
        (hhit.trans (WithTop.coe_le_coe.mpr htu))
    linarith [(henclosure t ht j).2]
  apply native_first_certificate S winner hrU hH
  · intro t hrt ht i
    have ht0 : 0 ≤ t-p := by linarith [hrange.1]
    have hupper : t ≤ p+U := by linarith
    have htp : p ≤ t := by linarith [hrange.1]
    apply lt_of_not_ge
    intro hq
    have hi := (hread t ⟨htp,hupper⟩ i).mp hq
    by_cases hw : i=winner
    · subst i
      have hnotrel : ¬ t-p < rminus := by linarith [hrange.1]
      have htminus : t-p < passageTime ν (aPlus winner) (zPlus winner) (h-e) := by
        have htL : t-p < L := by linarith
        exact (lt_max_iff.mp htL).resolve_left hnotrel
      have hbelow := Logic.arrival_before hν (hstart winner)
        (show h-e < aPlus winner by linarith [htargetOrder winner]) htminus
      linarith [(henclosure t ⟨htp,hupper⟩ winner).2,hi.2]
    · exact (not_lt_of_ge hi.2) (rival_quiet t ⟨htp,hupper⟩ i hw hi.1)
  · apply (hread (p+U) ⟨by linarith,le_rfl⟩ winner).mpr
    refine ⟨hout,?_⟩
    have hq := (qualification_iff hν hsM hreach).mpr (le_max_right rplus
      (passageTime ν (aMinus winner) (zMinus winner) (h+e)))
    have hh := (henclosure (p+U) ⟨by linarith,le_rfl⟩ winner).1
    simp only [add_sub_cancel_left] at hh
    linarith
  · intro t ht j hj hq
    have htp : p ≤ t := by linarith [ht.1]
    have hi := (hread t ⟨htp,ht.2⟩ j).mp hq
    exact False.elim ((not_lt_of_ge hi.2) (rival_quiet t ⟨htp,ht.2⟩ j hj hi.1))

end
end MindFormal
