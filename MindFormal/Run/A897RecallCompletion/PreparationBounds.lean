import MindFormal.Run.A897RecallCompletion.RecordRead
import MindFormal.Run.A881RecallReports.NumeralCredit

set_option linter.style.header false
set_option linter.style.longLine false
set_option backward.isDefEq.respectTransparency false

/-! Native acquisition and suppression consequences for the same list
experiment. Complete signed II and all original innovations are retained;
zero initial links are allowed without being required. -/
namespace MindFormal.A897RecallCompletion
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld CompanionAttention CompanionBounds A881NativeBudgets
open GivenCompleteHistory GivenHistoryDynamics
open scoped NNReal

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)

/-- Current word/context acquisition followed by a one-sided bill for
all adverse later II change. No initial memorized pair is assumed. -/
theorem native_list_link (floor : A674GeneralNoise.FloorOnly E) :
    ∀ᵐ ω ∂μ, ∀ k a (H : ℝ≥0), H ≤ (E.equations.window k).time ω →
      ∀ (i j : Fin (N a)) (s t r : ℝ≥0), s ≤ t → t ≤ r → r ≤ H →
      ∀ aLo pLo pHi wHi error mLo bW later bR : ℝ,
      BindingEnclosure E a ω i j s t aLo pLo pHi wHi error mLo →
      |innovation E k a (.inl (i, j)) ω t - innovation E k a (.inl (i, j)) ω s| ≤ bW →
      -later ≤ ∫ u in (t : ℝ)..r, writer E a ω u.toNNReal (.inl (i, j)) →
      -bR ≤ innovation E k a (.inl (i, j)) ω r - innovation E k a (.inl (i, j)) ω t →
      mindRelation (E.observed.path a s ω) i j +
        mLo * bindingMargin (E.observed.member a).β aLo pLo pHi wHi error * ((t : ℝ) - s) -
        bW - later - bR ≤ mindRelation (E.observed.path a r ω) i j := by
  filter_upwards [native_binding E floor, coordinate_increment E,
    A674GeneralNoise.floor_only_push E floor]
    with ω hb hi hp k a H hH i j s t r hst htr hrH
      aLo pLo pHi wHi error mLo bW later bR C hn hl hnr
  have hbind := hb k a H hH i j s t hst (htr.trans hrH)
    aLo pLo pHi wHi error mLo bW C hn
  have hinc := hi k a H hH (.inl (i, j)) t r htr hrH
  rw [(hp a r).1 i j, (hp a t).1 i j, sub_self, add_zero] at hinc
  change mindRelation (E.observed.path a r ω) i j - mindRelation (E.observed.path a t ω) i j = _ at hinc
  linarith

/-- One source interval can suppress an output at a later eligible V
time. The anchor is an actual state, not an activity reset. The zero-target
post-answer example is U=0, t-r≥theta; general signed-input suppression
and failed-candidate anchors use the same bound. -/
theorem native_list_suppression (a : A) (i : Fin (N a))
    (hlo : (E.normal.range a).lower (.inr (.inl i)) = some 0)
    (hup : (E.normal.range a).upper (.inr (.inl i)) = none) :
    ∀ᵐ ω ∂μ, ∀ r t : ℝ, 0 ≤ r → r ≤ t → t ≤ 32 → ∀ x U b : ℝ,
      0 ≤ b → activityPath E a i ω r ≤ x →
      (∀ u ∈ Icc r t, targetPath E a i ω u ≤ U) →
      (∀ u ∈ Icc r t, |innovationPath E a i ω u - innovationPath E a i ω r| ≤ b) →
      nativeOutput E a ω i t.toNNReal = activityPath E a i ω t →
      Real.exp (-(E.observed.member a).activity.ν * (t - r)) * x +
        U * (1 - Real.exp (-(E.observed.member a).activity.ν * (t - r))) + 4 * b <
          (E.observed.member a).reads.actionBar →
      nativeActionGuard E a ω i t.toNNReal < 0 := by
  filter_upwards [native_interval_upper E a i 32 hlo hup]
    with ω hω r t hr hrt ht x U b hb hx htarget hnoise ho hprice
  have hu := hω r t hr hrt ht U b hb htarget hnoise
  have hmul := mul_le_mul_of_nonneg_left hx
    (Real.exp_pos (-(E.observed.member a).activity.ν * (t - r))).le
  rw [native_action_guard]
  split
  · rw [ho]
    linarith
  · norm_num

end
end MindFormal.A897RecallCompletion
