import MindFormal.Chapters.Ch13.DescribedReference
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.DescribedChoice
noncomputable section
open Set

def raisedHit (ν : ℝ) (target need : Fin 2 → ℝ) (e : ℝ) : ℝ :=
  passageTime ν (target 0) 0 (need 0+e)

/-- The source's product test supplies reference window controls. A clipped
rival remains unreachable. A release after the raised hit uses precisely
the separately named qualified-release lead, rather than assuming that a
first-contact product test also orders a refractory overshoot. -/
theorem product_controls (ν H r : ℝ) (target need : Fin 2 → ℝ) (e : ℝ)
    (hν : 0 < ν) (he : 0 ≤ e) (hn : ∀ i, e < need i)
    (hr : 0 ≤ r) (hrH : r ≤ H)
    (hd : need 0+e ≤ referenceActivity ν (target 0) 0 H)
    (hp : 0 < target 1 → (need 0+e)*target 1 < (need 1-e)*target 0)
    (hrelease : raisedHit ν target need e < r →
      need 1-e ≤ referenceActivity ν (target 1) 0 r →
      referenceActivity ν (target 1) 0 r-need 1+e <
        referenceActivity ν (target 0) 0 r-need 0-e) :
    ∃ lower upper : ℝ, 0 ≤ lower ∧ lower ≤ upper ∧ upper ≤ H ∧ r ≤ upper ∧
      (∀ t ∈ Icc (0 : ℝ) H, r ≤ t → t < lower → False) ∧
      need 0+e ≤ referenceActivity ν (target 0) 0 upper ∧
      ∀ t ∈ Icc lower upper, need 1-e ≤ referenceActivity ν (target 1) 0 t →
        referenceActivity ν (target 1) 0 t-need 1+e <
          referenceActivity ν (target 0) 0 t-need 0-e := by
  have hH : 0 ≤ H := hr.trans hrH
  have hn0 : 0 < need 0+e := by linarith [hn 0]
  have hreach : need 0+e < target 0 := by
    by_contra hh
    exact (not_lt_of_ge hd) (unreachable_reference hν hn0 (le_of_not_gt hh) hH)
  have hT0 : 0 < target 0 := hn0.trans hreach
  let v := raisedHit ν target need e
  have hv0 : 0 ≤ v := (passageTime_pos hν hn0 hreach).le
  have hvH : v ≤ H := (qualification_iff hν hn0 hreach).mp hd
  have hv : referenceActivity ν (target 0) 0 v=need 0+e :=
    referenceActivity_at_passage hν hn0 hreach
  have hquiet : ∀ t ∈ Icc (0 : ℝ) v,
      referenceActivity ν (target 1) 0 t < need 1-e := by
    intro t ht
    by_cases hT1 : 0 < target 1
    · have hc : referenceActivity ν (target 1) 0 v*target 0=(need 0+e)*target 1 := by
        rw [← hv]
        unfold referenceActivity
        ring
      have hb : referenceActivity ν (target 1) 0 v < need 1-e := by nlinarith [hp hT1]
      exact ((referenceActivity_strictMono hν hT1).monotone ht.2).trans_lt hb
    · exact unreachable_reference hν (sub_pos.mpr (hn 1))
        ((le_of_not_gt hT1).trans (sub_pos.mpr (hn 1)).le) ht.1
  by_cases hvr : v < r
  · refine ⟨r,r,hr,le_rfl,hrH,le_rfl,?_,?_,?_⟩
    · intro t _ ht ht'
      exact (not_lt_of_ge ht) ht'
    · exact hv.ge.trans ((referenceActivity_strictMono hν hT0).monotone hvr.le)
    · intro t ht hq
      have ht' : t=r := le_antisymm ht.2 ht.1
      subst t
      exact hrelease hvr hq
  · refine ⟨0,v,le_rfl,hv0,hvH,le_of_not_gt hvr,?_,hv.ge,?_⟩
    · intro t ht _ ht'
      exact (not_lt_of_ge ht.1) ht'
    · intro t ht hq
      exact False.elim ((not_lt_of_ge hq) (hquiet t ht))

end
end MindFormal.DescribedChoice
