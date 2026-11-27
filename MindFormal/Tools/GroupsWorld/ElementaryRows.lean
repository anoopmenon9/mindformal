import MindFormal.Tools.GroupsWorld.RowLinearity
set_option linter.style.header false
set_option maxSynthPendingDepth 5

/-! A dense space of finite predictable rectangles in the Hilbert space of
original loading rows. The original source type remains unrestricted. -/

namespace MindFormal.GroupsWorld
noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology InnerProductSpace
open ItoFiltration

variable {Ω J : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
  {ℱ : Filtration ℝ≥0 mΩ}

structure RowRectangle (ℱ : Filtration ℝ≥0 mΩ) (T : ℝ≥0) (J : Type*) where
  source : J
  left : ℝ≥0
  right : ℝ≥0
  ordered : left ≤ right
  end_le : right ≤ T
  event : Set Ω
  known : MeasurableSet[ℱ left] event

def singleRow (T : ℝ≥0) (j : J) (f : Lp ℝ 2 (predMeasure ℱ μ T)) :
    OriginalRow ℱ μ T J := by
  classical
  exact @lp.single J (fun _ : J ↦ Lp ℝ 2 (predMeasure ℱ μ T))
    (fun _ ↦ inferInstance) inferInstance 2 j f

theorem singleRow_apply_self (T : ℝ≥0) (j : J) (f : Lp ℝ 2 (predMeasure ℱ μ T)) :
    singleRow T j f j = f := by
  classical
  exact Pi.single_eq_same _ _

theorem singleRow_apply_ne (T : ℝ≥0) (j k : J) (hkj : k ≠ j)
    (f : Lp ℝ 2 (predMeasure ℱ μ T)) : singleRow T j f k = 0 := by
  classical
  exact Pi.single_eq_of_ne hkj _

def rectangleRow [IsFiniteMeasure μ] {T : ℝ≥0} (R : RowRectangle ℱ T J) :
    OriginalRow ℱ μ T J :=
  singleRow T R.source (emb μ T (rect R.ordered R.end_le R.known))

def elementaryRow [IsFiniteMeasure μ] (T : ℝ≥0) :
    (RowRectangle ℱ T J →₀ ℝ) →ₗ[ℝ] OriginalRow ℱ μ T J :=
  Finsupp.linearCombination ℝ rectangleRow

theorem elementaryRow_denseRange [IsFiniteMeasure μ] (T : ℝ≥0) :
    DenseRange (elementaryRow (ℱ := ℱ) (μ := μ) (J := J) T) := by
  classical
  suffices hperp : (LinearMap.range (elementaryRow (ℱ := ℱ) (μ := μ) (J := J) T))ᗮ = ⊥ by
    rw [denseRange_iff_closure_range, ← LinearMap.coe_range (elementaryRow T),
      ← Submodule.topologicalClosure_coe, Submodule.topologicalClosure_eq_top_iff.mpr hperp,
      Submodule.top_coe]
  rw [Submodule.eq_bot_iff]
  intro g hg
  apply Subtype.ext
  funext j
  change g j = 0
  have hz : g j = 0 := eq_zero_of_inner_rect (g j) fun a b hab hbT F hF ↦ by
    let R : RowRectangle ℱ T J := ⟨j, a, b, hab, hbT, F, hF⟩
    have hR : rectangleRow (μ := μ) R ∈ LinearMap.range (elementaryRow T) := by
      exact ⟨Finsupp.single R 1, by simp only [elementaryRow,
        Finsupp.linearCombination_single, one_smul]⟩
    have h := (Submodule.mem_orthogonal _ g).mp hg _ hR
    have he := @lp.inner_single_left J ℝ inferInstance
      (fun _ : J ↦ Lp ℝ 2 (predMeasure ℱ μ T)) (fun _ ↦ inferInstance)
        (fun _ ↦ inferInstance) inferInstance j (emb μ T (rect hab hbT hF)) g
    exact he.symm.trans h
  exact hz

variable [IsProbabilityMeasure μ] {B : J → ℝ≥0 → Ω → ℝ}

theorem rowIntegral_single (hB : BrownianFiltration μ ℱ B) (T : ℝ≥0) (j : J)
    (f : Lp ℝ 2 (predMeasure ℱ μ T)) :
    rowIntegral hB T (singleRow T j f) = ito hB j T f := by
  classical
  have hs := rowIntegral_hasSum hB T (singleRow T j f)
  have he (k : J) : ito hB k T (singleRow T j f k) =
      if k = j then ito hB j T f else 0 := by
    by_cases hkj : k = j
    · subst k
      simp only [singleRow_apply_self, ite_true]
    · rw [singleRow_apply_ne _ _ _ hkj, map_zero, ite_eq_right hkj]
  simp_rw [he] at hs
  exact hs.unique (hasSum_ite_eq j (ito hB j T f))

theorem rowCont_rectangle_at (hB : BrownianFiltration μ ℱ B) {T : ℝ≥0}
    (R : RowRectangle ℱ T J) (t : ℝ≥0) :
    rowCont hB T (rectangleRow R) t =ᵐ[μ] fun ω ↦
      R.event.indicator (fun _ ↦ (1 : ℝ)) ω *
        (B R.source (min t R.right) ω - B R.source (min t R.left) ω) := by
  have hv := rowCont_version hB T t (rectangleRow (μ := μ) R)
  change rowCont hB T (rectangleRow R) t =ᵐ[μ]
    (conditionalL2 ℱ μ (min t T) (rowIntegral hB T (rectangleRow R)) : Ω → ℝ) at hv
  rw [rectangleRow, rowIntegral_single, conditionalL2_ito] at hv
  have hb : min R.right (min t T) = min t R.right := by
    rw [min_left_comm, min_eq_left R.end_le]
  have ha : min R.left (min t T) = min t R.left := by
    rw [min_left_comm, min_eq_left (R.ordered.trans R.end_le)]
  refine hv.trans ((itoAt_rect hB R.source R.ordered R.end_le R.known (min t T)).trans ?_)
  filter_upwards with ω
  rw [hb, ha]
  by_cases hω : ω ∈ R.event
  · simp only [Set.indicator_of_mem hω, one_mul]
  · simp only [Set.indicator_of_notMem hω, zero_mul]

end
end MindFormal.GroupsWorld
