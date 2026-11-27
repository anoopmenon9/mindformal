import MindFormal.Run.A881RecallReports.DetailActivity
import MindFormal.Run.CompanionSearch.RecallMargins

set_option linter.style.header false
set_option linter.style.longLine false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A881RecallReports
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld CompanionAttention CompanionBounds
open scoped NNReal BigOperators

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)

def detailGain (a : A) (h Xc P : ℝ) : ℝ :=
  Xc * (1 - Real.exp (-(E.observed.member a).activity.ν * h)) / P

/-- Full comparison pool, two qualifying margins and every other enabled
output, including origin and rejection answers. Scores equal activity only
for the two tested details; no unrelated content is deleted from the pool. -/
structure DetailProbePremises (a : A) (e d c : Fin (N a)) (H : ℝ≥0) (k : ℕ)
    (s h eb dT b J₀ Xc : ℝ) (Jcmp : Fin (N a) → ℝ) (ω : Ω) : Prop where
  different : e ≠ d
  pool_nonnegative : ∀ i, 0 ≤ Jcmp i
  numerator_e : Jcmp e = J₀ + Xc * mindRelation (E.observed.path a s.toNNReal ω) e c
  numerator_d : Jcmp d = J₀ + Xc * mindRelation (E.observed.path a s.toNNReal ω) d c
  target_e_positive : 0 ≤ Jcmp e / pool (E.observed.member a).activity.σ Jcmp -
    (E.observed.member a).activity.g
  target_d_positive : 0 ≤ Jcmp d / pool (E.observed.member a).activity.σ Jcmp -
    (E.observed.member a).activity.g
  start_difference : |activityPath E a e ω s - activityPath E a d ω s| ≤ eb
  target : ∀ i ∈ ({e, d} : Finset (Fin (N a))), ∀ t ∈ Icc s (s + h),
    |targetPath E a i ω t - normalizedTarget (E.observed.member a).activity.σ
      (E.observed.member a).activity.g Jcmp i| ≤ dT
  noise : ∀ i ∈ ({e, d} : Finset (Fin (N a))), ∀ t ∈ Icc s (s + h),
    |innovationPath E a i ω t - innovationPath E a i ω s| ≤ b
  qualification_margin : ∀ i ∈ ({e, d} : Finset (Fin (N a))),
    (E.observed.member a).reads.actionBar <
      comparisonActivity E a h (activityPath E a i ω s)
        (normalizedTarget (E.observed.member a).activity.σ (E.observed.member a).activity.g Jcmp i) -
      comparisonError E a h 0 dT b
  release : (nativeClock E a H ω false).release k = s + h
  prior : ∀ j < k, ∀ t q, ((nativeClock E a H ω false).search j).event = some (t, q) → t < s
  carried_release : E.observed.release a ω false ≤ s + h
  enabled_e : (E.observed.member a).reads.outputs e = true
  enabled_d : (E.observed.member a).reads.outputs d = true
  score_e : nativeOutput E a ω e (s + h).toNNReal = activityPath E a e ω (s + h)
  score_d : nativeOutput E a ω d (s + h).toNNReal = activityPath E a d ω (s + h)
  other_outputs : ∀ i, i ≠ e → i ≠ d → (E.observed.member a).reads.outputs i = true →
    nativeOutput E a ω i (s + h).toNNReal < (E.observed.member a).reads.actionBar

theorem native_detail_probe (a : A) (e d c : Fin (N a)) (H : ℝ≥0)
    (helo : (E.normal.range a).lower (.inr (.inl e)) = some 0)
    (heup : (E.normal.range a).upper (.inr (.inl e)) = none)
    (hdlo : (E.normal.range a).lower (.inr (.inl d)) = some 0)
    (hdup : (E.normal.range a).upper (.inr (.inl d)) = none) :
    ∀ᵐ ω ∂μ, ∀ (k : ℕ) (s h eb dT b J₀ Xc : ℝ) (Jcmp : Fin (N a) → ℝ),
      0 ≤ s → 0 ≤ h → s + h ≤ H → 0 ≤ b →
      DetailProbePremises E a e d c H k s h eb dT b J₀ Xc Jcmp ω →
      let P := pool (E.observed.member a).activity.σ Jcmp
      let gap := mindRelation (E.observed.path a s.toNNReal ω) e c -
        mindRelation (E.observed.path a s.toNNReal ω) d c
      |(nativeOutput E a ω e (s + h).toNNReal - nativeOutput E a ω d (s + h).toNNReal) -
        detailGain E a h Xc P * gap| ≤ detailError E a h eb dT b ∧
      (detailError E a h eb dT b < detailGain E a h Xc P * gap →
        ((nativeClock E a H ω false).search k).event = some (s + h, e)) ∧
      (detailGain E a h Xc P * gap < -detailError E a h eb dT b →
        ((nativeClock E a H ω false).search k).event = some (s + h, d)) := by
  filter_upwards [native_detail_difference E a e d H helo heup hdlo hdup,
    A881NativeBudgets.native_interval_tracking E a e H helo heup,
    A881NativeBudgets.native_interval_tracking E a d H hdlo hdup]
    with ω hdiff he hd k s h eb dT b J₀ Xc Jcmp hs hh hH hb p
  dsimp only
  let θ := normalizedTarget (E.observed.member a).activity.σ (E.observed.member a).activity.g Jcmp
  have hde := hdiff s h (θ e) (θ d) eb dT b hs hh hH hb p.start_difference
    (p.target e (by simp)) (p.target d (by simp)) (p.noise e (by simp)) (p.noise d (by simp))
  have hθ : θ e - θ d = Xc / pool (E.observed.member a).activity.σ Jcmp *
      (mindRelation (E.observed.path a s.toNNReal ω) e c -
        mindRelation (E.observed.path a s.toNNReal ω) d c) :=
    detail_positive_pool_difference p.numerator_e p.numerator_d p.target_e_positive p.target_d_positive
  rw [hθ, ← p.score_e, ← p.score_d] at hde
  have hform : (1 - Real.exp (-(E.observed.member a).activity.ν * h)) *
      (Xc / pool (E.observed.member a).activity.σ Jcmp *
        (mindRelation (E.observed.path a s.toNNReal ω) e c -
          mindRelation (E.observed.path a s.toNNReal ω) d c)) =
      detailGain E a h Xc (pool (E.observed.member a).activity.σ Jcmp) *
        (mindRelation (E.observed.path a s.toNNReal ω) e c -
          mindRelation (E.observed.path a s.toNNReal ω) d c) := by dsimp only [detailGain]; ring
  rw [hform] at hde
  have qual (i : Fin (N a)) (hi : i ∈ ({e, d} : Finset (Fin (N a))))
      (hit : ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ H →
        ∀ (R : ℝ → ℝ) (y₀ e₀ dT b : ℝ), IntervalIntegrable R volume s H → 0 ≤ b →
        |activityPath E a i ω s - y₀| ≤ e₀ →
        (∀ u ∈ Icc s t, |targetPath E a i ω u - R u| ≤ dT) →
        (∀ u ∈ Icc s t, |innovationPath E a i ω u - innovationPath E a i ω s| ≤ b) →
        |activityPath E a i ω t - expConv (E.observed.member a).activity.ν y₀
          (fun u ↦ R (s + u)) (t - s)| ≤
          e₀ * Real.exp (-(E.observed.member a).activity.ν * (t - s)) +
          dT * (1 - Real.exp (-(E.observed.member a).activity.ν * (t - s))) + 4 * b) :
      (E.observed.member a).reads.actionBar < activityPath E a i ω (s + h) := by
    have ht := hit s (s + h) hs (by linarith) hH (fun _ ↦ θ i)
      (activityPath E a i ω s) 0 dT b intervalIntegrable_const hb (by simp)
      (p.target i hi) (p.noise i hi)
    simp only [add_sub_cancel_left, A640SharedReports.expConv_constant
      (E.observed.member a).activity.ν_pos] at ht
    have hq := p.qualification_margin i hi
    dsimp only [comparisonActivity, comparisonError] at hq
    linarith [(abs_le.mp ht).1]
  have qe := qual e (by simp) he
  have qd := qual d (by simp) hd
  rw [← p.score_e] at qe
  rw [← p.score_d] at qd
  refine ⟨hde, ?_, ?_⟩
  · intro hsep
    have hwin : nativeOutput E a ω d (s + h).toNNReal < nativeOutput E a ω e (s + h).toNNReal := by
      linarith [(abs_le.mp hde).1]
    apply native_action_at_release_qualified E a H ω k (s + h) e p.release
      (by linarith) hH p.carried_release p.enabled_e qe.le
    intro j hje hjout _
    by_cases hjd : j = d
    · simpa only [hjd] using hwin
    · exact (p.other_outputs j hje hjd hjout).trans qe
  · intro hsep
    have hwin : nativeOutput E a ω e (s + h).toNNReal < nativeOutput E a ω d (s + h).toNNReal := by
      linarith [(abs_le.mp hde).2]
    apply native_action_at_release_qualified E a H ω k (s + h) d p.release
      (by linarith) hH p.carried_release p.enabled_d qd.le
    intro j hjd hjout _
    by_cases hje : j = e
    · simpa only [hje] using hwin
    · exact (p.other_outputs j hje hjd hjout).trans qd

end
end MindFormal.A881RecallReports
