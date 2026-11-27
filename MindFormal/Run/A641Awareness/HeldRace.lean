import MindFormal.Equations.FirstCrossing

set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false

namespace MindFormal.A641Awareness
noncomputable section

theorem optional_arrival_attained {ν target start : ℝ} (need : Option ℝ)
    (hν : 0 < ν) : optionalPassageTime ν target start need=⊤ ∨
      ∃ t : ℝ,optionalPassageTime ν target start need=(t : WithTop ℝ) ∧
        0 ≤ t ∧ ∃ b,need=some b ∧ b ≤ referenceActivity ν target start t := by
  cases need with
  | none => exact Or.inl rfl
  | some b =>
    by_cases hb : b ≤ start
    · right
      refine ⟨0,by simp [optionalPassageTime,extendedPassageTime,hb],le_rfl,b,rfl,?_⟩
      simpa [referenceActivity] using hb
    · by_cases ht : b < target
      · right
        refine ⟨passageTime ν target start b,
          by simp [optionalPassageTime,extendedPassageTime,hb,ht],
          (passageTime_pos hν (lt_of_not_ge hb) ht).le,b,rfl,?_⟩
        exact (referenceActivity_at_passage hν (lt_of_not_ge hb) ht).ge
      · exact Or.inl (by simp [optionalPassageTime,extendedPassageTime,hb,ht])

/-- All candidates share the physical release. The scores are evaluated
at elapsed time; maximum score and fixed label priority remain separate
from the minimum-arrival comparison, including an immediate release. -/
def ReleasedScoreFirstAt {N : ℕ} (score : Fin N → ℝ → ℝ)
    (bar release t : ℝ) (i : Fin N) : Prop :=
  release ≤ t ∧ bar ≤ score i (t-release) ∧
  (∀ s,release ≤ s → s < t → ∀ j,score j (s-release) < bar) ∧
  (∀ j,score j (t-release) ≤ score i (t-release)) ∧
  (∀ j,score j (t-release)=score i (t-release) → i ≤ j)

theorem released_score_iff {N : ℕ} (score : Fin N → ℝ → ℝ)
    (bar release t : ℝ) (i : Fin N) :
    ReleasedScoreFirstAt score bar release t i ↔ ScoreFirstAt score bar (t-release) i := by
  constructor
  · rintro ⟨ht,hq,he,hm,hp⟩
    refine ⟨sub_nonneg.mpr ht,hq,?_,hm,hp⟩
    intro s hs hst j
    have hh := he (s+release) (by linarith) (by linarith) j
    simpa using hh
  · rintro ⟨ht,hq,he,hm,hp⟩
    refine ⟨by linarith,hq,?_,hm,hp⟩
    intro s hs hst j
    exact he (s-release) (by linarith) (by linarith) j

theorem held_score_arrival_iff {N : ℕ} {ν : ℝ} (hν : 0 < ν)
    (target start : Fin N → ℝ) (need : Fin N → Option ℝ)
    (score : Fin N → ℝ → ℝ) (bar t : ℝ) (i : Fin N)
    (hcal : ∀ j s,0 ≤ s → (bar ≤ score j s ↔
      ∃ b,need j=some b ∧ b ≤ referenceActivity ν (target j) (start j) s)) :
    ScoreFirstAt score bar t i ↔
      0 ≤ t ∧ optionalPassageTime ν (target i) (start i) (need i)=(t : WithTop ℝ) ∧
      (∀ j,(t : WithTop ℝ) ≤ optionalPassageTime ν (target j) (start j) (need j)) ∧
      (∀ j,score j t ≤ score i t) ∧ (∀ j,score j t=score i t → i ≤ j) := by
  have bytime (j : Fin N) {s : ℝ} (hs : 0 ≤ s) :
      optionalPassageTime ν (target j) (start j) (need j) ≤ (s : WithTop ℝ) ↔
      ∃ r,0 ≤ r ∧ r ≤ s ∧ bar ≤ score j r := by
    rw [optionalPassageTime_iff (need j) hν hs]
    constructor
    · rintro ⟨b,hb,r,hr,hrs,hqr⟩
      exact ⟨r,hr,hrs,(hcal j r hr).mpr ⟨b,hb,hqr⟩⟩
    · rintro ⟨r,hr,hrs,hqr⟩
      obtain ⟨b,hb,hbr⟩ := (hcal j r hr).mp hqr
      exact ⟨b,hb,r,hr,hrs,hbr⟩
  constructor
  · rintro ⟨ht,hqual,he,hm,hp⟩
    have hi := (bytime i ht).mpr ⟨t,ht,le_rfl,hqual⟩
    have hmin (j : Fin N) : (t : WithTop ℝ) ≤ optionalPassageTime ν (target j) (start j) (need j) := by
      rcases optional_arrival_attained (need j) hν with htop|⟨s,hs,hs0,hsqual⟩
      · rw [htop];exact le_top
      · rw [hs]
        have hqj := (hcal j s hs0).mpr hsqual
        have hts : t ≤ s := by
          by_contra h
          exact (not_lt_of_ge hqj) (he s hs0 (lt_of_not_ge h) j)
        exact_mod_cast hts
    exact ⟨ht,le_antisymm hi (hmin i),hmin,hm,hp⟩
  · rintro ⟨ht,hi,hmin,hm,hp⟩
    have hqual : bar ≤ score i t := by
      rcases optional_arrival_attained (need i) hν with htop|⟨s,hs,hs0,hsqual⟩
      · rw [hi] at htop
        exact False.elim (WithTop.coe_ne_top htop)
      · have hst : s=t := WithTop.coe_injective (hs.symm.trans hi)
        subst s
        exact (hcal i t ht).mpr hsqual
    refine ⟨ht,hqual,?_,hm,hp⟩
    intro s hs0 hst j
    apply lt_of_not_ge
    intro hqj
    have hj := (bytime j hs0).mpr ⟨s,hs0,le_rfl,hqj⟩
    have hts : (t : WithTop ℝ) ≤ (s : WithTop ℝ) := (hmin j).trans hj
    have hts' : t ≤ s := by exact_mod_cast hts
    linarith

end
end MindFormal.A641Awareness
