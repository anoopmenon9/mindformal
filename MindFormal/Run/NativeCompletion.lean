import MindFormal.Run.AdmittedCurrentState
import MindFormal.Run.ResidualSearchShift
set_option linter.style.header false

namespace MindFormal
noncomputable section
open Set MeasureTheory ProbabilityTheory RetainedClock
open scoped NNReal

variable {Ω A : Type*} [MeasurableSpace Ω] [Fintype A] [Nonempty A]
  {N n : A → ℕ} {T Λ : A → Type*} [∀ a, Fintype (T a)] [∀ a, Fintype (Λ a)]
  {J : Type*} [Fintype J]

/-- The next native slot after the closed encounter prefix. Its index is
computed from that prefix, so already completed acts are never collected again. -/
def AdmittedGroup.nextNative (E : AdmittedGroup Ω A N n T Λ J)
    (τ : Ω → ℝ≥0) (d : A × Bool) (ω : Ω) : WithTop ℝ≥0 :=
  (E.data.globalData ω).hitTime d
    (nextIndex (((E.data.globalData ω).toFinite (τ ω)).history d).val)

/-- The selected slot is strictly after the cut, or permanently absent.
This follows from native censoring, including cut-time events in the prefix. -/
theorem admitted_nextNative_after (E : AdmittedGroup Ω A N n T Λ J)
    (τ : Ω → ℝ≥0) (d : A × Bool) (ω : Ω) : (τ ω : WithTop ℝ≥0) < E.nextNative τ d ω := by
  let D := E.data.globalData ω
  let S := (D.toFinite (τ ω)).observe (D.toFinite (τ ω)).path d
  have hh : ((D.toFinite (τ ω)).history d).val = nativeActionHistory S :=
    (physical_group_solution (D.toFinite (τ ω)) d.1).2 d.2
  apply lt_of_not_ge
  intro ht
  have hn := (physicalGroupGlobal_hitTime_le D (τ ω) d
    (nextIndex ((D.toFinite (τ ω)).history d).val)).mp ht
  rw [hh] at hn
  exact hn (native_next_none S)

/-- Selecting the first unfinished slot at a stopping cut preserves the
stopping-time property. The slot index is observable at the cut, and each
fixed native slot is a stopping time on the original common ground. -/
theorem admitted_nextNative_stopping (E : AdmittedGroup Ω A N n T Λ J)
    {τ : Ω → ℝ≥0}
    (hτ : IsStoppingTime E.ground.filtration (fun ω ↦ (τ ω : WithTop ℝ≥0))) (d : A × Bool) :
    IsStoppingTime E.ground.filtration (E.nextNative τ d) := by
  have hm : Measurable[hτ.measurableSpace] (fun ω ↦
      nextIndex (((E.data.globalData ω).toFinite (τ ω)).history d).val) :=
    nextIndex_measurable.comp (measurable_subtype_coe.comp
      ((measurable_pi_apply d).comp (admittedGroup_stopped_history E hτ)))
  intro t
  have he : {ω | E.nextNative τ d ω ≤ t} = ⋃ k : ℕ,
      (({ω | nextIndex (((E.data.globalData ω).toFinite (τ ω)).history d).val = k} ∩
        {ω | (τ ω : WithTop ℝ≥0) ≤ t}) ∩
        {ω | (E.data.globalData ω).hitTime d k ≤ t}) := by
    ext ω
    simp only [mem_ofPred_eq, mem_iUnion, mem_inter_iff]
    constructor
    · intro h
      exact ⟨_, ⟨rfl, (admitted_nextNative_after E τ d ω).le.trans h⟩, h⟩
    · rintro ⟨k, ⟨hk, _⟩, ht⟩
      simpa only [AdmittedGroup.nextNative, hk] using ht
  rw [he]
  apply MeasurableSet.iUnion
  intro k
  have hk : MeasurableSet[hτ.measurableSpace]
      {ω | nextIndex (((E.data.globalData ω).toFinite (τ ω)).history d).val = k} :=
    hm (measurableSet_singleton k)
  exact (hk.2 t).inter (((physicalGroup_adapted_stopping E.data).2.2.2.2.1 d k) t)

/-- A required first native act, with a finite relative timeout. Absence
produces the deadline, never a fictitious act. -/
def AdmittedGroup.cappedNextNative (E : AdmittedGroup Ω A N n T Λ J)
    (τ : Ω → ℝ≥0) (H : ℝ≥0) (d : A × Bool) (ω : Ω) : ℝ≥0 :=
  min ((E.nextNative τ d ω).untopD (τ ω + H)) (τ ω + H)

theorem admitted_cappedNextNative_coe (E : AdmittedGroup Ω A N n T Λ J)
    (τ : Ω → ℝ≥0) (H : ℝ≥0) (d : A × Bool) (ω : Ω) :
    (E.cappedNextNative τ H d ω : WithTop ℝ≥0) =
      min (E.nextNative τ d ω) (τ ω + H : ℝ≥0) := by
  unfold AdmittedGroup.cappedNextNative
  cases E.nextNative τ d ω with
  | top => simp
  | coe r => exact WithTop.coe_min _ _

theorem admitted_cappedNextNative_stopping (E : AdmittedGroup Ω A N n T Λ J)
    {τ : Ω → ℝ≥0}
    (hτ : IsStoppingTime E.ground.filtration (fun ω ↦ (τ ω : WithTop ℝ≥0)))
    (H : ℝ≥0) (d : A × Bool) :
    IsStoppingTime E.ground.filtration
      (fun ω ↦ (E.cappedNextNative τ H d ω : WithTop ℝ≥0)) := by
  simp_rw [admitted_cappedNextNative_coe]
  have hd := isStoppingTime_add_const hτ H
  simp only [← WithTop.coe_add] at hd
  exact (admitted_nextNative_stopping E hτ d).min hd

/-- An encounter completes when every declared participant has supplied
its next V act, or the common relative deadline arrives. Empty lists end
at the entering cut. Duplicate participants do not change the maximum. -/
def AdmittedGroup.completion (E : AdmittedGroup Ω A N n T Λ J)
    (τ : Ω → ℝ≥0) (H : ℝ≥0) : List A → Ω → ℝ≥0
  | [], ω => τ ω
  | a :: rest, ω => max (E.cappedNextNative τ H (a,false) ω) (E.completion τ H rest ω)

/-- The complete first-acts/deadline instrument is a stopping time of the
original group, for every finite participant list and every stopping entry. -/
theorem admitted_completion_stopping (E : AdmittedGroup Ω A N n T Λ J)
    {τ : Ω → ℝ≥0}
    (hτ : IsStoppingTime E.ground.filtration (fun ω ↦ (τ ω : WithTop ℝ≥0)))
    (H : ℝ≥0) (participants : List A) :
    IsStoppingTime E.ground.filtration
      (fun ω ↦ (E.completion τ H participants ω : WithTop ℝ≥0)) := by
  induction participants with
  | nil => exact hτ
  | cons a rest ih =>
    simpa only [AdmittedGroup.completion, WithTop.coe_max] using
      (admitted_cappedNextNative_stopping E hτ H (a,false)).max ih

/-- The completion lies between entry and the common finite deadline,
including an empty participant list and a zero deadline. -/
theorem admitted_completion_bounds (E : AdmittedGroup Ω A N n T Λ J)
    (τ : Ω → ℝ≥0) (H : ℝ≥0) (participants : List A) (ω : Ω) :
    τ ω ≤ E.completion τ H participants ω ∧
      E.completion τ H participants ω ≤ τ ω + H := by
  induction participants with
  | nil => exact ⟨le_rfl, le_add_of_nonneg_right (show (0 : ℝ≥0) ≤ H from bot_le)⟩
  | cons a rest ih =>
    exact ⟨ih.1.trans (le_max_right _ _), max_le (min_le_right _ _) ih.2⟩

/-- Consecutive actual completion times use the same native clocks and
the newly computed closed prefix; no reset schedule is introduced. -/
def AdmittedGroup.completionTimes (E : AdmittedGroup Ω A N n T Λ J)
    (τ : Ω → ℝ≥0) (H : ℝ≥0) (participants : List A) : ℕ → Ω → ℝ≥0
  | 0 => τ
  | k+1 => E.completion (E.completionTimes τ H participants k) H participants

/-- Every encounter in the recursively completed actual sequence is a
stopping time. No conditional-kernel identification is assumed here. -/
theorem admitted_completionTimes_stopping (E : AdmittedGroup Ω A N n T Λ J)
    {τ : Ω → ℝ≥0}
    (hτ : IsStoppingTime E.ground.filtration (fun ω ↦ (τ ω : WithTop ℝ≥0)))
    (H : ℝ≥0) (participants : List A) (k : ℕ) :
    IsStoppingTime E.ground.filtration
      (fun ω ↦ (E.completionTimes τ H participants k ω : WithTop ℝ≥0)) := by
  induction k with
  | zero => exact hτ
  | succ k ih => exact admitted_completion_stopping E ih H participants

end
end MindFormal
