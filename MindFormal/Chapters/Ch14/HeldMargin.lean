import MindFormal.Chapters.Ch14.Margin
set_option linter.style.header false

namespace MindFormal.RevealedChoice
noncomputable section
open Set MeasureTheory
open scoped NNReal

/-- RP1.13's held-reference eligibility correction. The uncensored time is
the existing extended passage time; take its maximum with eligibility and
replace a result beyond the horizon by infinity. Unreachable targets and
eligibility beyond the deadline are retained. -/
theorem held_eligible_time {ν target need release H : ℝ}
    (hν : 0 < ν) (hn : 0 < need) (hr : 0 ≤ release) :
    hitTime (referenceActivity ν target 0) need release H =
      if max (release : WithTop ℝ) (extendedPassageTime ν target 0 need) ≤ (H : WithTop ℝ)
      then max (release : WithTop ℝ) (extendedPassageTime ν target 0 need) else ⊤ := by
  classical
  by_cases hT : need < target
  · simp only [extendedPassageTime,ite_eq_right hn.not_ge,ite_eq_left hT,
      ← WithTop.coe_max,WithTop.coe_le_coe]
    exact hitTime_of_cutoff (fun _ _ ↦ qualification_iff hν hn hT)
  · have empty : ¬ {t | t ∈ Icc release H ∧ need ≤ referenceActivity ν target 0 t}.Nonempty := by
      rintro ⟨t,ht,hq⟩
      exact (unreachable_reference hν hn (le_of_not_gt hT) (hr.trans ht.1)).not_ge hq
    simp only [hitTime,ite_eq_right empty,extendedPassageTime,ite_eq_right hn.not_ge,
      ite_eq_right hT,max_eq_right le_top,top_le_iff,WithTop.coe_ne_top,ite_false]

/-- The held output score's shifted bar is exactly a shifted requirement.
Consequently both signs of the score allowance use `held_eligible_time`,
with need `b + E` or `b - E` and the corresponding eligibility endpoint. -/
theorem held_score_time (ν target need bar shift release H : ℝ)
    (hν : 0 < ν) (hn : 0 < need + shift) (hr : 0 ≤ release) :
    hitTime (fun t ↦ referenceActivity ν target 0 t + bar - need)
      (bar + shift) release H =
      if max (release : WithTop ℝ) (extendedPassageTime ν target 0 (need + shift)) ≤
          (H : WithTop ℝ)
      then max (release : WithTop ℝ) (extendedPassageTime ν target 0 (need + shift)) else ⊤ := by
  classical
  have he : {t | t ∈ Icc release H ∧ bar + shift ≤ referenceActivity ν target 0 t + bar - need} =
      {t | t ∈ Icc release H ∧ need + shift ≤ referenceActivity ν target 0 t} := by
    ext t
    constructor <;> rintro ⟨ht,hq⟩ <;> exact ⟨ht,by linarith⟩
  have eqtime : hitTime (fun t ↦ referenceActivity ν target 0 t + bar - need)
      (bar + shift) release H =
        hitTime (referenceActivity ν target 0) (need + shift) release H := by
    unfold hitTime
    rw [he]
  rw [eqtime,held_eligible_time hν hn hr]

variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]

/-- A computed comparison with the held score identity has exactly these
eligibility-adjusted hit times. The identity is needed only on the certificate
horizon. Substituting the two signs gives the times used in `margin_event`
and `race_bin_probability`, including every censored or unreachable branch. -/
theorem held_comparison_time {E : StateExperiment Ω N n T Λ J} {H : ℝ≥0}
    {B : OwnBox E H} {C : LoadComparison B} (R : OutputComparison C)
    (ν : ℝ) (target need : Fin N → ℝ) (hν : 0 < ν)
    (held : ∀ t ∈ Icc (0 : ℝ) H, ∀ j,
      R.score t j = referenceActivity ν (target j) 0 t + E.mind.reads.actionBar - need j)
    (i : Fin N) (shift release : ℝ) (hn : 0 < need i + shift) (hr : 0 ≤ release) :
    hitTime (fun t ↦ R.score t i) (E.mind.reads.actionBar + shift) release H =
      if max (release : WithTop ℝ) (extendedPassageTime ν (target i) 0 (need i + shift)) ≤
          ↑(H : ℝ)
      then max (release : WithTop ℝ) (extendedPassageTime ν (target i) 0 (need i + shift))
      else ⊤ := by
  have eqtime : hitTime (fun t ↦ R.score t i) (E.mind.reads.actionBar + shift) release H =
      hitTime (fun t ↦ referenceActivity ν (target i) 0 t + E.mind.reads.actionBar - need i)
        (E.mind.reads.actionBar + shift) release H := by
    unfold hitTime
    have he : {t | t ∈ Icc release H ∧ E.mind.reads.actionBar + shift ≤ R.score t i} =
        {t | t ∈ Icc release H ∧ E.mind.reads.actionBar + shift ≤
          referenceActivity ν (target i) 0 t + E.mind.reads.actionBar - need i} := by
      ext t
      apply and_congr_right
      intro ht
      rw [held t ⟨hr.trans ht.1,ht.2⟩ i]
    rw [he]
  rw [eqtime,held_score_time _ _ _ _ _ _ _ hν hn hr]

/-- RP1.13's concrete product and strict deadline margin at common release
zero, on the full learning mind's own noise. This applies `finite_race_own`;
its held identity and uniform error bound concern the computed comparison.
Positive-target rivals are tested, including unoffered native outputs. -/
theorem held_margin_probability {E : StateExperiment Ω N n T Λ J} {H : ℝ≥0}
    {B : OwnBox E H} {C : LoadComparison B} (R : OutputComparison C)
    (hH : H ≤ E.horizon) (ν e : ℝ) (target need : Fin N → ℝ)
    (hν : 0 < ν) (he : 0 < e) (hn : ∀ j, e < need j)
    (held : ∀ t ∈ Icc (0 : ℝ) H, ∀ j,
      R.score t j = referenceActivity ν (target j) 0 t + E.mind.reads.actionBar - need j)
    (error : ∀ t ∈ Icc (0 : ℝ) H, ∀ j, R.error t j ≤ e)
    (w : Fin N) (hw : E.mind.reads.outputs w = true)
    (deadline : need w + e < (1 - Real.exp (-ν * H)) * target w)
    (pairs : ∀ j, j ≠ w → E.mind.reads.outputs j = true → 0 < target j →
      (need w + e) * target j < (need j - e) * target w) :
    1 - B.errorProbability ≤ E.ground.μ.real
      {ω | ∃ t ∈ Icc (0 : ℝ) H, E.supportRecord H false 0 ω = (t, Sum.inl w)} := by
  let : IsProbabilityMeasure E.ground.μ := E.ground.probability
  obtain ⟨good,-,hp,hg⟩ := Choice.finite_race_own R hH ν e target need hν he.le hn held error
  apply hp.trans (measureReal_mono (fun ω hω ↦ ?_))
  apply (hg ω hω).1 w hw _ pairs
  convert deadline.le using 1
  unfold referenceActivity
  ring

end
end MindFormal.RevealedChoice
