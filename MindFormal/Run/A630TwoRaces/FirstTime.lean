import MindFormal.Run.A630TwoRaces.NativePaths
import MindFormal.Tools.NativeTimes
set_option linter.style.header false

namespace MindFormal.A630TwoRaces
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld
open scoped NNReal

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
  (r : ObservedContinuation μ ℱ A N n V Λ J)

def guardProcess (a : A) (c : Bool) (t : ℝ≥0) (ω : Ω) : Fin (N a) → ℝ :=
  (r.member a).reads.guards c (physicalRetract (r.path a t ω))

theorem guardProcess_continuous (a : A) (c : Bool) (ω : Ω) (i : Fin (N a)) :
    Continuous fun t ↦ guardProcess r a c t ω i :=
  (continuous_apply i).comp (((r.member a).reads.guards c).continuous.comp
    (continuous_physicalRetract.comp (r.continuous a ω)))

theorem guardProcess_adapted (a : A) (c : Bool) (i : Fin (N a)) :
    StronglyAdapted ℱ (fun t ω ↦ guardProcess r a c t ω i) := by
  intro t
  exact ((continuous_apply i).comp (((r.member a).reads.guards c).continuous.comp
    continuous_physicalRetract)).comp_stronglyMeasurable (r.adapted a t)

/-- The unbounded first native qualification from empty entering records. -/
def firstQualification (a : A) (c : Bool) : Ω → WithTop ℝ≥0 :=
  nativeTime (guardProcess r a c) (fun _ ↦ ((0 : ℝ≥0) : WithTop ℝ≥0))

theorem firstQualification_stopping (a : A) (c : Bool) :
    IsStoppingTime ℱ (firstQualification r a c) :=
  isStoppingTime_nativeTime (guardProcess_adapted r a c)
    (guardProcess_continuous r a c) (isStoppingTime_const ℱ 0)

theorem guardProcess_native (a : A) (c : Bool) (H : ℝ≥0) (ω : Ω)
    {s : ℝ} (hs : s ∈ Icc 0 (H : ℝ)) (i : Fin (N a)) :
    r.nativeGuard H ω a c s i = guardProcess r a c s.toNNReal ω i := by
  unfold ObservedContinuation.nativeGuard
  rw [ContinuousMap.coe_IccExtend, Set.IccExtend_of_mem _ _ hs]
  rfl

theorem firstQualification_native_le (a : A) (c : Bool) (H : ℝ≥0) (ω : Ω)
    (hr : r.release a ω c = 0) {t : ℝ≥0} (ht : t ≤ H) :
    firstQualification r a c ω ≤ t ↔
      firstTime (firstSearch r H ω a c hr) ≤ ((t : ℝ) : WithTop ℝ) := by
  rw [firstQualification, nativeTime_le_iff (guardProcess_continuous r a c ω),
    firstTime_le_iff _ ⟨t.coe_nonneg, by exact_mod_cast ht⟩]
  constructor
  · rintro ⟨s, hst, _, i, hi⟩
    refine ⟨s, ⟨s.coe_nonneg, by exact_mod_cast hst⟩, i, ?_⟩
    rw [guardProcess_native r a c H ω
      ⟨s.coe_nonneg, by exact_mod_cast hst.trans ht⟩, Real.toNNReal_coe]
    exact hi
  · rintro ⟨s, hs, i, hi⟩
    refine ⟨s.toNNReal, Real.toNNReal_le_iff_le_coe.mpr hs.2, bot_le, i, ?_⟩
    rw [guardProcess_native r a c H ω
      ⟨hs.1, hs.2.trans (show (t : ℝ) ≤ H from ht)⟩] at hi
    exact hi

theorem firstQualification_of_event (a : A) (c : Bool) (H : ℝ≥0) (ω : Ω)
    (hr : r.release a ω c = 0) {t : ℝ} {i : Fin (N a)}
    (hit : (firstSearch r H ω a c hr).event = some (t, i)) :
    firstQualification r a c ω = (t.toNNReal : WithTop ℝ≥0) := by
  have ht := (firstSearch r H ω a c hr).attained t i hit
  have hH : firstQualification r a c ω ≤ H :=
    (firstQualification_native_le r a c H ω hr le_rfl).mpr (by
      simpa only [firstTime, hit, WithTop.coe_le_coe] using ht.2.1)
  apply eq_of_le_coe_iff
  intro s
  by_cases hs : s ≤ H
  · rw [firstQualification_native_le r a c H ω hr hs]
    simp only [firstTime, hit, WithTop.coe_le_coe, Real.toNNReal_le_iff_le_coe]
  · have hHs : H ≤ s := (le_of_not_ge hs)
    exact iff_of_true (hH.trans (WithTop.coe_le_coe.mpr hHs))
      (WithTop.coe_le_coe.mpr ((Real.toNNReal_le_iff_le_coe.mpr ht.2.1).trans hHs))

/-- First-action score bounds need hold only through the first action.
The absence branch is contradicted at the finite deadline; the attained
branch is checked at its own native time. -/
theorem prefix_first_winner (a : A) (c : Bool) (H : ℝ≥0) (ω : Ω)
    (hr : r.release a ω c = 0) (w : Fin (N a))
    (deadline : (H : WithTop ℝ≥0) ≤ firstQualification r a c ω →
      0 ≤ r.nativeGuard H ω a c H w)
    (rivals : ∀ t ∈ Icc 0 (H : ℝ),
      (t.toNNReal : WithTop ℝ≥0) ≤ firstQualification r a c ω →
      ∀ j, j ≠ w → r.nativeGuard H ω a c t j < 0) :
    ∃ t, (firstSearch r H ω a c hr).event = some (t, w) := by
  cases hit : (firstSearch r H ω a c hr).event with
  | none =>
    have hh : (H : WithTop ℝ≥0) ≤ firstQualification r a c ω := by
      apply le_of_not_gt
      intro hh
      have hle := (firstQualification_native_le r a c H ω hr le_rfl).mp hh.le
      simp only [firstTime, hit, WithTop.top_le_iff, WithTop.coe_ne_top] at hle
    have hn := (firstSearch r H ω a c hr).deferred hit H ⟨H.coe_nonneg, le_rfl⟩ w
    exact False.elim (hn.not_ge (deadline hh))
  | some p =>
    have ht := (firstSearch r H ω a c hr).attained p.1 p.2 hit
    have hq := firstQualification_of_event r a c H ω hr hit
    have hw : p.2 = w := by
      by_contra h
      exact (rivals p.1 ⟨ht.1, ht.2.1⟩ (by rw [hq]) p.2 h).not_ge ht.2.2
    exact ⟨p.1, congrArg some (Prod.ext rfl hw)⟩

end
end MindFormal.A630TwoRaces
