import MindFormal.Equations.PassageContinuation
import MindTag
import MindFormal.Equations.NativeCore
set_option linter.style.header false

namespace MindFormal
noncomputable section
open MeasureTheory

/-- 03.10: when release is no later than H, a supplied native search selects
a specified label immediately exactly when it qualifies at release, maximizes
the score over qualifying labels, and wins every equal-score tie by the fixed
order. This proves the general immediate branch, allowing strict overshoot and
multiple qualifiers; it does not prescribe any later event. -/
theorem native_release_iff {N : ℕ} {guard score : ℝ → Fin N → ℝ} {release H : ℝ}
    (search : NativeSearch guard score release H) (hr : release ≤ H) (i : Fin N) :
    search.event = some (release, i) ↔
      0 ≤ guard release i ∧
      (∀ j, 0 ≤ guard release j → score release j ≤ score release i) ∧
      (∀ j, 0 ≤ guard release j → score release j = score release i → i ≤ j) := by
  constructor
  · intro he
    exact ⟨(search.attained release i he).2.2,
      search.maximal release i he, search.priority release i he⟩
  · rintro ⟨hiq, hmax, hpriority⟩
    obtain ⟨t, j, he, ht⟩ := native_qualified_by search ⟨le_rfl, hr⟩ i hiq
    have ha := search.attained t j he
    have htr : t = release := le_antisymm ht ha.1
    subst t
    have hs : score release j = score release i := le_antisymm
      (hmax j ha.2.2) (search.maximal release j he i hiq)
    have hji : j = i := le_antisymm
      (search.priority release j he i hiq hs.symm) (hpriority j ha.2.2 hs)
    simpa [hji] using he

/-- 03.10: if every guard is strictly negative at release and a native search
records (t,i), all guards at t are at most zero and the selected guard is zero.
Continuity and earliestness are supplied by NativeSearch; the proof establishes
contact for the whole finite family, for action or the joint focus guard. -/
theorem native_guard_contact {N : ℕ} {guard score : ℝ → Fin N → ℝ}
    {release H t : ℝ} (search : NativeSearch guard score release H) (i : Fin N)
    (he : search.event = some (t, i)) (hstart : ∀ j, guard release j < 0) :
    guard t i = 0 ∧ ∀ j, guard t j ≤ 0 := by
  have ha := search.attained t i he
  have contact : ∀ j, 0 ≤ guard t j → guard t j = 0 := by
    intro j hj
    exact firstContact_eq_zero ha.1
      ((search.continuous_guard j).mono (Set.Icc_subset_Icc le_rfl ha.2.1))
      (hstart j) hj (fun s hs hst ↦ search.earliest t i he s hs hst j)
  refine ⟨contact i ha.2.2, fun j ↦ ?_⟩
  by_cases hj : 0 ≤ guard t j
  · exact (contact j hj).le
  · exact (lt_of_not_ge hj).le

/-- 03.10: for a supplied action search with guards equal to score minus a
common threshold, if all scores start strictly below threshold and (t,i) is
recorded, i's score equals threshold and every other score is no larger.
This proves the action maximum-contact clause without assuming a differentiable
path or independent noises. -/
theorem native_action_contact {N : ℕ} {score : ℝ → Fin N → ℝ} {ω release H t : ℝ}
    (search : NativeSearch (fun s j ↦ score s j - ω) score release H) (i : Fin N)
    (he : search.event = some (t, i)) (hstart : ∀ j, score release j < ω) :
    score t i = ω ∧ ∀ j, score t j ≤ ω := by
  have h := native_guard_contact search i he (fun j ↦ sub_neg.mpr (hstart j))
  exact ⟨sub_eq_zero.mp h.1, fun j ↦ sub_nonpos.mp (h.2 j)⟩

/-- 03.10: for a supplied focus search with the awareness/attention minimum
as guard and the attention score as ranking read, assume every joint guard is
strictly negative at release and (t,i) is recorded. Every joint guard at t is
nonpositive; i satisfies both qualifications, and either awareness or attention
is exactly at its bar. Thus equality of the attention score alone is not required. -/
theorem native_focus_contact {N : ℕ} {activity attention : ℝ → Fin N → ℝ}
    {α ι release H t : ℝ}
    (search : NativeSearch
      (fun s j ↦ min (activity s j - α) (attention s j - ι)) attention release H)
    (i : Fin N) (he : search.event = some (t, i))
    (hstart : ∀ j, min (activity release j - α) (attention release j - ι) < 0) :
    (α ≤ activity t i ∧ ι ≤ attention t i) ∧
      (activity t i = α ∨ attention t i = ι) ∧
      ∀ j, min (activity t j - α) (attention t j - ι) ≤ 0 := by
  obtain ⟨hzero, hupper⟩ := native_guard_contact search i he hstart
  have hq := (focus_qualification (activity t i) α (attention t i) ι).mp hzero.ge
  refine ⟨hq, ?_, hupper⟩
  rcases le_total (activity t i - α) (attention t i - ι) with h | h
  · rw [min_eq_left h] at hzero
    exact Or.inl (sub_eq_zero.mp hzero)
  · rw [min_eq_right h] at hzero
    exact Or.inr (sub_eq_zero.mp hzero)

/-- 03.10: with N+1 candidates sharing a constant score above or at its
threshold, and release no later than H, every supplied native action search
selects label zero at release. The arbitrary common score may overshoot; this
proves the constant-read tie example and fixed-priority branch. -/
theorem native_constant_tie {N : ℕ} {value ω release H : ℝ} (hv : ω ≤ value)
    (hr : release ≤ H)
    (search : NativeSearch (fun _ (_ : Fin (N + 1)) ↦ value - ω)
      (fun _ _ ↦ value) release H) : search.event = some (release, 0) := by
  apply (native_release_iff search hr 0).mpr
  exact ⟨sub_nonneg.mpr hv, fun _ _ ↦ le_rfl, fun j _ _ ↦ Fin.zero_le j⟩

/-- 03.10: on any probability-distributed run space, let each realization
supply a native search with N+1 constant identical scores value >= threshold
and release <= H. The event selecting label zero at release has probability one.
The underlying run can have arbitrary dependence or innovations; this constructs
the tie read, not an admitted stochastic run. -/
theorem native_constant_tie_probability {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {N : ℕ} {value ω release H : ℝ}
    (hv : ω ≤ value) (hr : release ≤ H)
    (search : Ω → NativeSearch (fun _ (_ : Fin (N + 1)) ↦ value - ω)
      (fun _ _ ↦ value) release H) :
    μ.real {z | (search z).event = some (release, 0)} = 1 := by
  have he : {z | (search z).event = some (release, 0)} = Set.univ := by
    ext z
    simp [native_constant_tie hv hr (search z)]
  rw [he]
  simp

end
end MindFormal
