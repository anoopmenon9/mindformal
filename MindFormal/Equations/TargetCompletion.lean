import MindFormal.Equations.NativeCompletion
import MindFormal.Equations.Scores
import MindTag
set_option linter.style.header false

namespace MindFormal
noncomputable section
open Filter
open scoped Topology BigOperators

/-- 03.12: with nonnegative rate, target, start and elapsed time, the held
reference activity is nonnegative. This discharges the no-reflection condition
of the reference calculation, without bounding the actual noisy activity. -/
theorem reference_nonnegative {ν target start t : ℝ} (hν : 0 ≤ ν)
    (ha : 0 ≤ target) (hs : 0 ≤ start) (ht : 0 ≤ t) :
    0 ≤ referenceActivity ν target start t := by
  have he : Real.exp (-ν * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have hpos := Real.exp_pos (-ν * t)
  have h1 := mul_nonneg ha (sub_nonneg.mpr he)
  have h2 := mul_nonneg hs hpos.le
  dsimp [referenceActivity]
  nlinarith

/-- 03.12: at any positive adjustment rate, the held reference tends to its
constant target as time tends to infinity, for arbitrary real start and target.
This is the convergence used by the limiting-read clause, not convergence of a
noisy learning path. -/
theorem reference_target_limit {ν : ℝ} (hν : 0 < ν) (target start : ℝ) :
    Tendsto (referenceActivity ν target start) atTop (𝓝 target) := by
  have he : Tendsto (fun t : ℝ ↦ Real.exp (-ν * t)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos hν))
  change Tendsto (fun t : ℝ ↦ target + (start - target) * Real.exp (-ν * t))
    atTop (𝓝 target)
  simpa only [mul_zero, add_zero] using (he.const_mul (start - target)).const_add target

/-- 03.10: for a supplied native action search released at zero, its event
is (t,i) exactly when t is within the horizon and the complete ScoreFirstAt
predicate holds: nonnegative time, qualification, earliestness, maximum score
and fixed tie priority. This connects the previously compiled race predicates
to the native definition, including immediate overshoot. -/
theorem native_action_event_iff {N : ℕ} {score : ℝ → Fin N → ℝ} {ω H t : ℝ}
    (search : NativeSearch (fun s j ↦ score s j - ω) score 0 H) (i : Fin N) :
    search.event = some (t, i) ↔
      t ≤ H ∧ ScoreFirstAt (fun j s ↦ score s j) ω t i := by
  have forward : ∀ s j, search.event = some (s, j) →
      s ≤ H ∧ ScoreFirstAt (fun k u ↦ score u k) ω s j := by
    intro s j he
    have ha := search.attained s j he
    have hq : ω ≤ score s j := sub_nonneg.mp ha.2.2
    refine ⟨ha.2.1, ha.1, hq, ?_, ?_, ?_⟩
    · intro u hu hus k
      exact sub_neg.mp (search.earliest s j he u hu hus k)
    · intro k
      by_cases hk : ω ≤ score s k
      · exact search.maximal s j he k (sub_nonneg.mpr hk)
      · exact (lt_of_not_ge hk).le.trans hq
    · intro k hk
      change score s k = score s j at hk
      exact search.priority s j he k (by rw [hk]; exact ha.2.2) hk
  refine ⟨forward t i, ?_⟩
  rintro ⟨htH, hf⟩
  obtain ⟨s, j, he, hst⟩ := native_qualified_by search ⟨hf.1, htH⟩ i
    (sub_nonneg.mpr hf.2.1)
  have ha := search.attained s j he
  have hts : t ≤ s := by
    by_contra h
    exact (not_lt_of_ge (sub_nonneg.mp ha.2.2))
      (hf.2.2.1 s ha.1 (lt_of_not_ge h) j)
  have hstEq : s = t := le_antisymm hst hts
  subst s
  have hji : j = i := scoreFirstAt_unique_label (forward t j he).2 hf
  simpa [hji] using he

/-- 03.12: assume nonnegative constant targets, a positive common rate, a
continuous read nondecreasing on nonnegative activity, a nonempty qualifying
set whose infimum is positive, and a specified largest target above that
infimum winning all equal-target priority ties. If its logarithmic arrival is
within H, every supplied native action search from zero for these rest-started
reference paths selects that label at exactly that arrival. This proves the
whole held first-choice branch, including arbitrary unreachable rivals; the
live C2-C8 certificate is separate. -/
theorem largest_target_native {N : ℕ} (target : Fin N → ℝ) (read : ℝ → ℝ)
    {ν ω H : ℝ} (hν : 0 < ν) (ha : ∀ j, 0 ≤ target j)
    (hc : Continuous read) (hm : MonotoneOn read (Set.Ici 0))
    (hne : Set.Nonempty {x | 0 ≤ x ∧ ω ≤ read x})
    (hn : 0 < scoreRequirement read ω) (i : Fin N)
    (hi : scoreRequirement read ω < target i)
    (hmax : ∀ j, target j ≤ target i)
    (hp : ∀ j, target j = target i → i ≤ j)
    (hH : passageTime ν (target i) 0 (scoreRequirement read ω) ≤ H)
    (search : NativeSearch
      (fun t j ↦ read (referenceActivity ν (target j) 0 t) - ω)
      (fun t j ↦ read (referenceActivity ν (target j) 0 t)) 0 H) :
    search.event = some (passageTime ν (target i) 0 (scoreRequirement read ω), i) := by
  obtain ⟨t, hf⟩ := largest_target_first target hν hn i hi hmax hp
  have htp : passageTime ν (target i) 0 (scoreRequirement read ω) ≤ t :=
    (qualification_iff hν hn hi).mp hf.2.1
  have hpt : t ≤ passageTime ν (target i) 0 (scoreRequirement read ω) := by
    by_contra h
    have hb := hf.2.2.1 (passageTime ν (target i) 0 (scoreRequirement read ω))
      (passageTime_pos hν hn hi).le (lt_of_not_ge h) i
    dsimp only at hb
    rw [referenceActivity_at_passage hν hn hi] at hb
    exact (lt_irrefl _) hb
  have ht : t = passageTime ν (target i) 0 (scoreRequirement read ω) :=
    le_antisymm hpt htp
  subst t
  apply (native_action_event_iff search i).mpr
  refine ⟨hH, ?_⟩
  apply (scoreFirstAt_iff_firstAt
    (fun j t ↦ read (referenceActivity ν (target j) 0 t))
    (fun j ↦ referenceActivity ν (target j) 0)
    (fun _ ↦ scoreRequirement read ω) ω _ i ?_ ?_ ?_).mpr hf
  · intro j
    exact hc.comp (by unfold referenceActivity; fun_prop)
  · intro j
    rw [referenceActivity_zero]
    apply lt_of_not_ge
    intro hq
    have h := (score_threshold hc hm hne).2 0 le_rfl |>.mp hq
    exact (not_le_of_gt hn) h
  · intro j s hs
    exact (score_threshold hc hm hne).2 _
      (reference_nonnegative hν.le (ha j) le_rfl hs)

/-- 03.12: for nonnegative finite targets and a continuous read nondecreasing
on nonnegative activity with a nonempty qualifying set, let i have a largest
target at or above the qualification infimum and win equal-target priority
ties. If the read is strictly increasing between that infimum and target i,
then the limiting scores select i. This proves the limiting-read branch,
including rivals below the qualifying range; it requires no time or rate. -/
@[clause "03.12" 3]
theorem largest_target_limit_read {N : ℕ} (target : Fin N → ℝ) (read : ℝ → ℝ)
    {ω : ℝ} (ha : ∀ j, 0 ≤ target j) (hc : Continuous read)
    (hm : MonotoneOn read (Set.Ici 0))
    (hne : Set.Nonempty {x | 0 ≤ x ∧ ω ≤ read x}) (i : Fin N)
    (hi : scoreRequirement read ω ≤ target i)
    (hmax : ∀ j, target j ≤ target i)
    (hp : ∀ j, target j = target i → i ≤ j)
    (hstrict : StrictMonoOn read (Set.Icc (scoreRequirement read ω) (target i))) :
    InitialScoreWinner (fun j ↦ read (target j)) ω i := by
  have hthreshold := score_threshold hc hm hne
  have hiq := (hthreshold.2 (target i) (ha i)).mpr hi
  refine ⟨hiq, fun j ↦ hm (ha j) (ha i) (hmax j), ?_⟩
  intro j hj
  change read (target j) = read (target i) at hj
  have hjq : scoreRequirement read ω ≤ target j :=
    (hthreshold.2 (target j) (ha j)).mp (by rw [hj]; exact hiq)
  exact hp j (hstrict.injOn ⟨hjq, hmax j⟩ ⟨hi, le_rfl⟩ hj)

end
end MindFormal
