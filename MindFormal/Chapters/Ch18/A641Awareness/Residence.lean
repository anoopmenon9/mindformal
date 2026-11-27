import MindTag
import MindFormal.Equations.FirstCrossing

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.A641Awareness
noncomputable section
open Set

def scalarExit (ν target start bar : ℝ) : ℝ :=
  sInf {t : ℝ | 0 ≤ t ∧ referenceActivity ν target start t < bar}

theorem referenceActivity_strictAnti {ν target start : ℝ}
    (hν : 0 < ν) (hs : target < start) :
    StrictAnti (referenceActivity ν target start) := by
  intro s t hst
  have he := Real.exp_lt_exp.mpr (show -ν*t < -ν*s by nlinarith)
  dsimp [referenceActivity]
  nlinarith

theorem descending_residence {ν target start bar : ℝ} (hν : 0 < ν)
    (hs : bar < start) (hb : target < bar) :
    let d := Real.log ((start-target)/(bar-target))/ν
    0 < d ∧ referenceActivity ν target start d=bar ∧
      (∀ t,bar ≤ referenceActivity ν target start t ↔ t ≤ d) ∧
      scalarExit ν target start bar=d := by
  let d := Real.log ((start-target)/(bar-target))/ν
  have hd : d=passageTime ν (-target) (-start) (-bar) := by
    simp only [d,passageTime,neg_sub_neg]
  have hp : 0 < d := hd ▸ passageTime_pos hν (by linarith) (by linarith)
  have ha := referenceActivity_strictAnti hν (hb.trans hs)
  have he : referenceActivity ν target start d=bar := by
    have hh := referenceActivity_at_passage (ν:=ν) (target:= -target)
      (start:= -start) (need:= -bar) hν (by linarith) (by linarith)
    rw [← hd] at hh
    dsimp [referenceActivity] at hh ⊢
    linarith only [hh]
  have hi (t : ℝ) : bar ≤ referenceActivity ν target start t ↔ t ≤ d := by
    constructor
    · intro ht
      by_contra h
      have hh := ha (lt_of_not_ge h)
      rw [he] at hh
      exact (not_lt_of_ge ht) hh
    · intro ht
      simpa only [he] using ha.antitone ht
  refine ⟨hp,he,hi,?_⟩
  unfold scalarExit
  apply csInf_eq_of_forall_ge_of_forall_gt_exists_lt
  · refine ⟨d+1,by linarith,?_⟩
    exact lt_of_not_ge fun hh ↦ by linarith [(hi (d+1)).mp hh]
  · intro t ht
    exact (lt_of_not_ge fun hh ↦ (not_lt_of_ge ((hi t).mpr hh)) ht.2).le
  · intro w hw
    refine ⟨(d+w)/2,⟨by linarith,?_⟩,by linarith⟩
    exact lt_of_not_ge fun hh ↦ by linarith [(hi ((d+w)/2)).mp hh]

theorem bar_start_exit {ν target bar : ℝ} (hν : 0 < ν) (hb : target < bar) :
    scalarExit ν target bar bar=0 := by
  have ha := referenceActivity_strictAnti hν hb
  have he (t : ℝ) (ht : 0 < t) : referenceActivity ν target bar t < bar := by
    simpa only [referenceActivity_zero] using ha ht
  unfold scalarExit
  apply csInf_eq_of_forall_ge_of_forall_gt_exists_lt
  · exact ⟨1,by norm_num,he 1 (by norm_num)⟩
  · intro t ht
    exact ht.1
  · intro w hw
    exact ⟨w/2,⟨by linarith,he _ (by linarith)⟩,by linarith⟩

theorem scalar_infinite_residence {ν target start bar : ℝ} (hν : 0 < ν)
    (hs : bar ≤ start) (hb : bar ≤ target) (t : ℝ) (ht : 0 ≤ t) :
    bar ≤ referenceActivity ν target start t := by
  have hp := (Real.exp_pos (-ν*t)).le
  have hu : Real.exp (-ν*t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have h₁ := mul_nonneg (sub_nonneg.mpr hs) hp
  have h₂ := mul_nonneg (sub_nonneg.mpr hb) (sub_nonneg.mpr hu)
  dsimp [referenceActivity]
  nlinarith only [h₁,h₂]

/-- AS1's held-complete-target scalar comparison. All three descending,
bar-start and infinite-residence branches are stated, including equality
at the residence endpoint. This is a scalar reference calculation, not an
admitted noiseless native run or an assertion about an actual noisy mean. -/
@[clause "23.6" 54]
theorem result_23_6_54_L645 {ν : ℝ} (hν : 0 < ν) :
    (∀ target start bar : ℝ,bar < start → target < bar →
      let d := Real.log ((start-target)/(bar-target))/ν
      0 < d ∧ referenceActivity ν target start d=bar ∧
        (∀ t,bar ≤ referenceActivity ν target start t ↔ t ≤ d) ∧
        scalarExit ν target start bar=d) ∧
    (∀ target bar : ℝ,target < bar → scalarExit ν target bar bar=0) ∧
    (∀ target start bar : ℝ,bar ≤ start → bar ≤ target →
      ∀ t,0 ≤ t → bar ≤ referenceActivity ν target start t) :=
  ⟨fun _ _ _ hs hb ↦ descending_residence hν hs hb,
    fun _ _ hb ↦ bar_start_exit hν hb,
    fun _ _ _ hs hb t ht ↦ scalar_infinite_residence hν hs hb t ht⟩

end
end MindFormal.A641Awareness
