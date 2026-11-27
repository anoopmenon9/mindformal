import MindFormal.Equations.Basic
import MindTag
set_option linter.style.header false

namespace MindFormal
noncomputable section

/-- 03.19's required fraction of the remaining climb. -/
def climbFraction (target start need : ℝ) : ℝ := (need - start) / (target - start)

/-- 03.19's finite time formula. Outside start < need < target and positive
rate, this total real expression is not a qualification time. -/
noncomputable def passageTime (ν target start need : ℝ) : ℝ :=
  Real.log ((target - start) / (target - need)) / ν

/-- 03.19: a positive rate and a target above the start give a strictly
increasing reference curve, with target and values held fixed. -/
theorem referenceActivity_strictMono {ν target start : ℝ}
    (hν : 0 < ν) (hstart : start < target) :
    StrictMono (referenceActivity ν target start) := by
  intro t₁ t₂ ht
  have he : Real.exp (-ν * t₂) < Real.exp (-ν * t₁) :=
    Real.exp_lt_exp.mpr (by nlinarith)
  dsimp [referenceActivity]
  nlinarith

/-- 03.19: for positive rate and start < need < target, the displayed
logarithmic time is positive. This is the reference branch only. -/
theorem passageTime_pos {ν target start need : ℝ}
    (hν : 0 < ν) (hs : start < need) (hn : need < target) :
    0 < passageTime ν target start need := by
  apply div_pos _ hν
  apply Real.log_pos
  exact (one_lt_div (by linarith : 0 < target - need)).2 (by linarith)

/-- 03.19: substitution of the logarithmic time gives exactly the threshold
for positive rate and start < need < target. No crossing identity is assumed. -/
theorem referenceActivity_at_passage {ν target start need : ℝ}
    (hν : 0 < ν) (hs : start < need) (hn : need < target) :
    referenceActivity ν target start (passageTime ν target start need) = need := by
  have hts : target - start ≠ 0 := ne_of_gt (by linarith)
  have htn : target - need ≠ 0 := ne_of_gt (by linarith)
  have hr : 0 < (target - start) / (target - need) := div_pos (by linarith) (by linarith)
  have hexp : -ν * passageTime ν target start need =
      -Real.log ((target - start) / (target - need)) := by
    dsimp [passageTime]
    field_simp
  rw [referenceActivity, hexp, Real.exp_neg, Real.exp_log hr]
  field_simp
  ring

/-- 03.19: for positive rate and start < need < target, qualification at t
is equivalent to t being at least the logarithmic time. This proves first arrival. -/
theorem qualification_iff {ν target start need t : ℝ}
    (hν : 0 < ν) (hs : start < need) (hn : need < target) :
    need ≤ referenceActivity ν target start t ↔ passageTime ν target start need ≤ t := by
  nth_rw 1 [← referenceActivity_at_passage hν hs hn]
  exact (referenceActivity_strictMono hν (hs.trans hn)).le_iff_le

/-- 03.19: the required fraction lies strictly between zero and one when
start < need < target. Nothing about the winning label is assumed. -/
theorem climbFraction_mem {target start need : ℝ} (hs : start < need) (hn : need < target) :
    0 < climbFraction target start need ∧ climbFraction target start need < 1 := by
  dsimp [climbFraction]
  constructor
  · exact div_pos (by linarith) (by linarith)
  · exact (div_lt_one (by linarith : 0 < target - start)).2 (by linarith)

/-- 03.19.
When start < need < target, the two displayed logarithmic expressions are equal for any real
ν. Interpreting them as 03.19's physical arrival time additionally requires a positive rate. -/
theorem passageTime_fraction {ν target start need : ℝ}
    (hs : start < need) (hn : need < target) :
    passageTime ν target start need = -Real.log (1 - climbFraction target start need) / ν := by
  have hts : target - start ≠ 0 := ne_of_gt (by linarith)
  have htn : target - need ≠ 0 := ne_of_gt (by linarith)
  have hr : (target - start) / (target - need) =
      (1 - climbFraction target start need)⁻¹ := by
    have hf : 1 - climbFraction target start need = (target - need) / (target - start) := by
      dsimp [climbFraction]
      field_simp
      ring
    rw [hf, inv_div]
  rw [passageTime, hr, Real.log_inv]

/-- 03.19: finite crossing times have exactly the order of their fractions
when the positive rate is common, even with unequal starts and thresholds. -/
theorem passageTime_le_iff_fraction {ν target₁ start₁ need₁ target₂ start₂ need₂ : ℝ}
    (hν : 0 < ν) (hs₁ : start₁ < need₁) (hn₁ : need₁ < target₁)
    (hs₂ : start₂ < need₂) (hn₂ : need₂ < target₂) :
    passageTime ν target₁ start₁ need₁ ≤ passageTime ν target₂ start₂ need₂ ↔
      climbFraction target₁ start₁ need₁ ≤ climbFraction target₂ start₂ need₂ := by
  rw [passageTime_fraction hs₁ hn₁, passageTime_fraction hs₂ hn₂,
    div_le_div_iff_of_pos_right hν, neg_le_neg_iff,
    Real.log_le_log_iff (by linarith [(climbFraction_mem hs₂ hn₂).2])
      (by linarith [(climbFraction_mem hs₁ hn₁).2])]
  constructor <;> intro h <;> linarith

/-- A path-based first selection in an initially released race. Fin n is the
fixed priority order; all indexed options are outputs with given required levels. -/
def FirstAt {N : ℕ} (x : Fin N → ℝ → ℝ) (need : Fin N → ℝ) (t : ℝ) (i : Fin N) : Prop :=
  0 ≤ t ∧ need i ≤ x i t ∧
  (∀ s, 0 ≤ s → s < t → ∀ j, x j s < need j) ∧
  (∀ j, need j ≤ x j t → i ≤ j)

/-- 03.19: common starts, a no-smaller target and a no-larger requirement give
a no-larger fraction, on reachable branches. Victory still needs tie handling. -/
theorem ordered_fraction {targetH targetJ start needH needJ : ℝ}
    (hs : start < needH) (hneed : needH ≤ needJ)
    (hreach : needJ < targetJ) (htarget : targetJ ≤ targetH) :
    climbFraction targetH start needH ≤ climbFraction targetJ start needJ := by
  dsimp [climbFraction]
  exact div_le_div₀ (by linarith) (by linarith) (by linarith) (by linarith)

/-- 03.19.
With a positive rate and a start strictly below the requirement, a held target at or below
that requirement leaves the reference strictly below it at every finite nonnegative time.
Equality of target and requirement is included. -/
theorem unreachable_reference {ν target start need t : ℝ}
    (hν : 0 < ν) (hs : start < need) (hn : target ≤ need) (ht : 0 ≤ t) :
    referenceActivity ν target start t < need := by
  have hp := Real.exp_pos (-ν * t)
  have hu : Real.exp (-ν * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  dsimp [referenceActivity]
  nlinarith [mul_nonneg (sub_nonneg.mpr hn) (sub_nonneg.mpr hu)]

/-- 03.19's three-branch first qualification time for a finite requirement.
Top means no finite arrival; an empty qualifying set needs a separate top requirement. -/
def extendedPassageTime (ν target start need : ℝ) : WithTop ℝ :=
  if need ≤ start then 0 else if need < target then ↑(passageTime ν target start need) else ⊤

/-- 03.19.
For a positive rate and a nonnegative deadline, the three-branch reference time is at most
that deadline exactly when the requirement is met at some nonnegative time at or before it.
This includes time-zero qualification and treats an unattained limiting equality as no finite
arrival. -/
theorem extendedPassageTime_iff {ν target start need t : ℝ}
    (hν : 0 < ν) (ht : 0 ≤ t) :
    extendedPassageTime ν target start need ≤ (t : WithTop ℝ) ↔
      ∃ s, 0 ≤ s ∧ s ≤ t ∧ need ≤ referenceActivity ν target start s := by
  by_cases hs : need ≤ start
  · simp only [extendedPassageTime, ite_eq_left hs]
    constructor
    · intro _
      exact ⟨0, le_rfl, ht, by simpa only [referenceActivity_zero] using hs⟩
    · intro _
      exact_mod_cast ht
  · have hs' : start < need := lt_of_not_ge hs
    by_cases hn : need < target
    · simp only [extendedPassageTime, ite_eq_right hs, ite_eq_left hn, WithTop.coe_le_coe]
      constructor
      · intro h
        exact ⟨passageTime ν target start need, (passageTime_pos hν hs' hn).le,
          h, (referenceActivity_at_passage hν hs' hn).ge⟩
      · rintro ⟨s, _, hst, hqual⟩
        exact ((qualification_iff hν hs' hn).1 hqual).trans hst
    · simp only [extendedPassageTime, ite_eq_right hs, ite_eq_right hn]
      constructor
      · intro h
        exact ((WithTop.coe_lt_top t).not_ge h).elim
      · rintro ⟨s, hs0, _, hqual⟩
        exact ((not_le_of_gt (unreachable_reference hν hs' (le_of_not_gt hn) hs0)) hqual).elim

/-- Least finite fraction with fixed priority, ignoring unreachable rivals. -/
def ReachableWinner {N : ℕ} (target start need : Fin N → ℝ) (i : Fin N) : Prop :=
  need i < target i ∧
  (∀ j, need j < target j → climbFraction (target i) (start i) (need i) ≤
    climbFraction (target j) (start j) (need j)) ∧
  (∀ j, need j < target j → climbFraction (target i) (start i) (need i) =
    climbFraction (target j) (start j) (need j) → i ≤ j)

/-- 03.19: with a common positive rate and every start strictly unqualified,
a label is first at some finite time iff it wins the least reachable fraction
and fixed-priority test. Rivals may now be unreachable, including target=need.
The requirements remain finite real numbers; initial-score and noisy cases
are separate, so this is still less than the whole Claim. -/
theorem firstAt_exists_iff_reachableWinner {N : ℕ} {ν : ℝ}
    (target start need : Fin N → ℝ) (hν : 0 < ν)
    (hs : ∀ j, start j < need j) (i : Fin N) :
    (∃ t, FirstAt (fun j ↦ referenceActivity ν (target j) (start j)) need t i) ↔
      ReachableWinner target start need i := by
  constructor
  · rintro ⟨t, ht, hi, hbefore, hpriority⟩
    have hreach : need i < target i := by
      by_contra hn
      exact (not_le_of_gt (unreachable_reference hν (hs i) (le_of_not_gt hn) ht)) hi
    have htime : t = passageTime ν (target i) (start i) (need i) := by
      apply le_antisymm _ ((qualification_iff hν (hs i) hreach).1 hi)
      by_contra h
      have hb := hbefore _ (passageTime_pos hν (hs i) hreach).le (lt_of_not_ge h) i
      dsimp only at hb
      rw [referenceActivity_at_passage hν (hs i) hreach] at hb
      exact lt_irrefl _ hb
    subst t
    have hmin : ∀ j, need j < target j →
        passageTime ν (target i) (start i) (need i) ≤
          passageTime ν (target j) (start j) (need j) := by
      intro j hj
      by_contra h
      have hb := hbefore _ (passageTime_pos hν (hs j) hj).le (lt_of_not_ge h) j
      dsimp only at hb
      rw [referenceActivity_at_passage hν (hs j) hj] at hb
      exact lt_irrefl _ hb
    refine ⟨hreach, fun j hj ↦
      (passageTime_le_iff_fraction hν (hs i) hreach (hs j) hj).1 (hmin j hj), ?_⟩
    intro j hj heq
    apply hpriority j
    apply (qualification_iff hν (hs j) hj).2
    exact (passageTime_le_iff_fraction hν (hs j) hj (hs i) hreach).2 heq.ge
  · rintro ⟨hi, hmin, hpriority⟩
    refine ⟨passageTime ν (target i) (start i) (need i),
      (passageTime_pos hν (hs i) hi).le,
      (referenceActivity_at_passage hν (hs i) hi).ge, ?_, ?_⟩
    · intro s hs0 hsi j
      by_cases hj : need j < target j
      · apply lt_of_not_ge
        intro hqual
        have ht := (qualification_iff hν (hs j) hj).1 hqual
        have ho := (passageTime_le_iff_fraction hν (hs i) hi (hs j) hj).2 (hmin j hj)
        exact (not_lt_of_ge (ho.trans ht)) hsi
      · exact unreachable_reference hν (hs j) (le_of_not_gt hj) hs0
    · intro j hqual
      have hj : need j < target j := by
        by_contra h
        exact (not_le_of_gt (unreachable_reference hν (hs j) (le_of_not_gt h)
          (passageTime_pos hν (hs i) hi).le)) hqual
      apply hpriority j hj
      apply le_antisymm (hmin j hj)
      exact (passageTime_le_iff_fraction hν (hs j) hj (hs i) hi).1
        ((qualification_iff hν (hs j) hj).1 hqual)

/-- 03.19: allowing unreachable rivals, a highest-value finite first choice
exists exactly when a highest-value label wins the finite-fraction priority
test. Values are fixed beforehand; all starts are below finite requirements,
and the common rate is positive. No finite fraction therefore means no action. -/
theorem highestValue_mixed_iff {N : ℕ} {ν : ℝ}
    (target start need U : Fin N → ℝ) (hν : 0 < ν)
    (hs : ∀ j, start j < need j) :
    (∃ i, (∃ t, FirstAt (fun j ↦ referenceActivity ν (target j) (start j)) need t i) ∧
      (∀ j, U j ≤ U i)) ↔
    (∃ i, ReachableWinner target start need i ∧ (∀ j, U j ≤ U i)) := by
  simp_rw [firstAt_exists_iff_reachableWinner target start need hν hs]

/-- An empty qualifying set is represented by none; some need has a finite
activity threshold. The resulting time is top when qualification is impossible. -/
def optionalPassageTime (ν target start : ℝ) (need : Option ℝ) : WithTop ℝ :=
  need.elim ⊤ (extendedPassageTime ν target start)

/-- 03.19: the time formula also handles an empty qualifying set. Under a
positive rate and nonnegative deadline, arrival occurs by that deadline iff
a finite requirement exists and is met along the reference by then. -/
theorem optionalPassageTime_iff {ν target start t : ℝ} (need : Option ℝ)
    (hν : 0 < ν) (ht : 0 ≤ t) :
    optionalPassageTime ν target start need ≤ (t : WithTop ℝ) ↔
      ∃ h, need = some h ∧ ∃ s, 0 ≤ s ∧ s ≤ t ∧ h ≤ referenceActivity ν target start s := by
  cases need with
  | none => simp [optionalPassageTime]
  | some h => simpa [optionalPassageTime] using
      extendedPassageTime_iff (target := target) (start := start) (need := h) hν ht

/-- Native V first choice for supplied scores: earliest qualification, largest
score at that time, then fixed priority among equal scores. -/
def ScoreFirstAt {N : ℕ} (score : Fin N → ℝ → ℝ) (ω t : ℝ) (i : Fin N) : Prop :=
  0 ≤ t ∧ ω ≤ score i t ∧
  (∀ s, 0 ≤ s → s < t → ∀ j, score j s < ω) ∧
  (∀ j, score j t ≤ score i t) ∧ (∀ j, score j t = score i t → i ≤ j)

/-- The largest qualifying initial score, with fixed priority for exact ties. -/
def InitialScoreWinner {N : ℕ} (score : Fin N → ℝ) (ω : ℝ) (i : Fin N) : Prop :=
  ω ≤ score i ∧ (∀ j, score j ≤ score i) ∧ (∀ j, score j = score i → i ≤ j)

/-- 03.19: immediate native selection compares actual initial scores, not
only arrival times. For any supplied score paths, choice of i at time zero is
equivalent to i having a qualifying maximum initial score and winning its ties. -/
theorem scoreFirstAt_zero_iff {N : ℕ} (score : Fin N → ℝ → ℝ) (ω : ℝ) (i : Fin N) :
    ScoreFirstAt score ω 0 i ↔ InitialScoreWinner (fun j ↦ score j 0) ω i := by
  constructor
  · rintro ⟨_, hqual, _, hmax, hpriority⟩
    exact ⟨hqual, hmax, hpriority⟩
  · rintro ⟨hqual, hmax, hpriority⟩
    exact ⟨le_rfl, hqual, fun _ hs0 hs _ ↦ (not_lt_of_ge hs0 hs).elim, hmax, hpriority⟩

/-- 03.19: at immediate qualification, agreement with the predeclared value
benchmark is exactly membership of the largest-initial-score winner in its
maximizing set. This covers the initial branch for supplied native scores;
it does not assert that a given activity requirement represents a score read. -/
@[clause "03.19" 3]
theorem highestValue_initial_iff {N : ℕ} (score : Fin N → ℝ → ℝ)
    (U : Fin N → ℝ) (ω : ℝ) :
    (∃ i, ScoreFirstAt score ω 0 i ∧ ∀ j, U j ≤ U i) ↔
      (∃ i, InitialScoreWinner (fun j ↦ score j 0) ω i ∧ ∀ j, U j ≤ U i) := by
  simp_rw [scoreFirstAt_zero_iff]

end
end MindFormal
