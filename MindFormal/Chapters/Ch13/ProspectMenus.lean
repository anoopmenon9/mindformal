import MindFormal.Equations.FiniteRaceTransfer
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.Prospect
noncomputable section
open Set

/-- Reuse the existing native comparison on a tested menu. Other outputs
are excluded by their actual below-bar bound; nonoutputs need no calibration.
Changing scores of permanently unqualified candidates leaves the original
event exactly unchanged, as verified from the original search's fields. -/
theorem finite_inner_on_menu {N : ℕ} (mask keep : Fin N → Bool)
    (bar ν H e : ℝ) (target need : Fin N → ℝ) (score : ℝ → Fin N → ℝ)
    (S : NativeSearch (fun t i ↦ if mask i then score t i-bar else -1) score 0 H)
    (hν : 0 < ν) (hH : 0 ≤ H) (he : 0 ≤ e)
    (hn : ∀ j, keep j=true → e < need j)
    (enclosure : ∀ t ∈ Icc (0 : ℝ) H, ∀ j, keep j=true →
      |score t j-(referenceActivity ν (target j) 0 t+bar-need j)| ≤ e)
    (outside : ∀ t ∈ Icc (0 : ℝ) H, ∀ j, mask j=true → keep j=false → score t j<bar)
    (w : Fin N) (hw : mask w=true) (hkw : keep w=true)
    (deadline : need w+e ≤ referenceActivity ν (target w) 0 H)
    (pairs : ∀ j, j ≠ w → mask j=true → keep j=true → 0 < target j →
      (need w+e)*target j<(need j-e)*target w) :
    ∃ t ∈ Icc (0 : ℝ) H, S.event=some (t,w) := by
  let f := fun t j ↦ if keep j then score t j else bar-(e+1)
  let g := fun t j ↦ if mask j then f t j-bar else -1
  have hqual (t : ℝ) (ht : t ∈ Icc (0 : ℝ) H) (j : Fin N) :
      0 ≤ (if mask j then score t j-bar else -1) ↔ 0 ≤ g t j := by
    by_cases hk : keep j=true
    · simp [g,f,hk]
    · have hk' : keep j=false := Bool.eq_false_iff.mpr hk
      by_cases hm : mask j=true
      · have ho := outside t ht j hm hk'
        simp only [g,f,hm,hk',Bool.false_eq_true,ite_true,ite_false]
        constructor <;> intro hh <;> linarith
      · simp [g,hm]
  have hkeep (t : ℝ) (ht : t ∈ Icc (0 : ℝ) H) (j : Fin N)
      (hq : 0 ≤ (if mask j then score t j-bar else -1)) : keep j=true := by
    by_contra hk
    have hk' : keep j=false := Bool.eq_false_iff.mpr hk
    by_cases hm : mask j=true
    · have ho := outside t ht j hm hk'
      simp only [hm,ite_true] at hq
      linarith
    · norm_num [hm] at hq
  let S' : NativeSearch g f 0 H := {
    continuous_guard := by
      intro j
      by_cases hk : keep j=true
      · simpa [g,f,hk] using S.continuous_guard j
      · have hk' : keep j=false := Bool.eq_false_iff.mpr hk
        simpa [g,f,hk'] using
          (continuousOn_const : ContinuousOn (fun _ : ℝ ↦
            if mask j then bar-(e+1)-bar else -1) (Icc 0 H))
    event := S.event
    attained := by
      intro t j hit
      have h := S.attained t j hit
      exact ⟨h.1,h.2.1,(hqual t ⟨h.1,h.2.1⟩ j).mp h.2.2⟩
    earliest := by
      intro t j hit s hs hst k
      have hh := S.attained t j hit
      exact lt_of_not_ge (fun hq ↦ (not_lt_of_ge
        ((hqual s ⟨hs,hst.le.trans hh.2.1⟩ k).mpr hq)) (S.earliest t j hit s hs hst k))
    maximal := by
      intro t j hit k hk
      have hh := S.attained t j hit
      have ht : t ∈ Icc (0 : ℝ) H := ⟨hh.1,hh.2.1⟩
      have hk' := (hqual t ht k).mpr hk
      simpa only [f,hkeep t ht j hh.2.2,hkeep t ht k hk',ite_true] using
        S.maximal t j hit k hk'
    priority := by
      intro t j hit k hk heq
      have hh := S.attained t j hit
      have ht : t ∈ Icc (0 : ℝ) H := ⟨hh.1,hh.2.1⟩
      have hk' := (hqual t ht k).mpr hk
      apply S.priority t j hit k hk'
      simpa only [f,hkeep t ht j hh.2.2,hkeep t ht k hk',ite_true] using heq
    deferred := by
      intro hh t ht j
      exact lt_of_not_ge (fun hq ↦ (not_lt_of_ge ((hqual t ht j).mpr hq))
        (S.deferred hh t ht j)) }
  have ht := native_finite_inner mask bar ν H e
    (fun j ↦ if keep j then target j else 0)
    (fun j ↦ if keep j then need j else e+1) f S' hν hH he
    (by
      intro j
      by_cases hk : keep j=true
      · simpa [hk] using hn j hk
      · simp [hk])
    (by
      intro t ht j
      by_cases hk : keep j=true
      · simpa only [f,hk,ite_true] using enclosure t ht j hk
      · simpa [f,hk,referenceActivity] using he)
    w hw (by simpa [hkw] using deadline)
    (by
      intro j hj hm ht
      by_cases hk : keep j=true
      · simpa only [hk,hkw,ite_true] using pairs j hj hm hk (by simpa [hk] using ht)
      · simp [hk] at ht)
  exact ht

end
end MindFormal.Prospect
