/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/
import MindFormal.Tools.A1553NativeStopping.CutTranslation
import MindFormal.Tools.CountableScopeRepair.Projection
import MindFormal.Tools.GroupsWorld.RowLinearity

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

/-! The stochastic integral commutes with bounded stopping cuts. The comparison uses the cut of
each original Brownian source. Predictable rectangles give differences of stopped constant
integrals, and density extends the calculation to square-integrable predictable rows. -/

namespace MindFormal.A1553NativeStopping
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory ItoFiltration A699Shared GroupsWorld
open scoped NNReal ENNReal
attribute [local instance] Classical.propDecidable

variable {Ω J : Type*} [mΩ : MeasurableSpace Ω] [Fintype J] {ℱ : Filtration ℝ≥0 mΩ}
  {τ : Ω → ℝ≥0} (hτ : IsStoppingTime ℱ (fun ω ↦ (τ ω : WithTop ℝ≥0)))
  {μ : Measure Ω} [IsProbabilityMeasure μ] {B : J → ℝ≥0 → Ω → ℝ}
  (hB : BrownianFiltration μ ℱ B) {H T : ℝ≥0} (hbound : ∀ ω, τ ω + H ≤ T)

set_option maxHeartbeats 1000000 in
-- The Lp equality unfolds the original and elapsed predictable measures.
omit [Fintype J] in
private theorem shifted_rect {a b : ℝ≥0} (hab : a ≤ b) (hbT : b ≤ T) {F : Set Ω}
    (hF : MeasurableSet[ℱ a] F) :
    shiftedScalar (μ := μ) hτ hbound (emb μ T (rect hab hbT hF)) =
      restrictPred (stopSet (elapsedDate τ b F))
        (measurableSet_stopSet (elapsedDate_stopping hτ (ℱ.mono hab _ hF))) (constRow H 1) -
      restrictPred (stopSet (elapsedDate τ a F))
        (measurableSet_stopSet (elapsedDate_stopping hτ hF)) (constRow H 1) := by
  let P := predMeasure (cutFiltration hτ) μ H
  let C := constRow (ℱ := cutFiltration hτ) (μ := μ) H 1
  let E (x : ℝ≥0) := stopSet (elapsedDate τ x F)
  have hEa : MeasurableSet[(cutFiltration hτ).predictable] (E a) :=
    measurableSet_stopSet (elapsedDate_stopping hτ hF)
  have hEb : MeasurableSet[(cutFiltration hτ).predictable] (E b) :=
    measurableSet_stopSet (elapsedDate_stopping hτ (ℱ.mono hab _ hF))
  have hm := calendarPoint_predictable hτ
  have hp : @MeasurePreserving _ _ (cutFiltration hτ).predictable ℱ.predictable
      (calendarPoint τ) P (shiftedMeasure hτ H) :=
    @MeasurePreserving.mk _ _ (cutFiltration hτ).predictable ℱ.predictable
      (calendarPoint τ) P (shiftedMeasure hτ H) hm rfl
  have hr := (@MeasurePreserving.quasiMeasurePreserving _ _ (cutFiltration hτ).predictable
    ℱ.predictable _ _ _ hp).ae (ae_mono (shiftedMeasure_le (μ := μ) hτ hbound)
      (coeFn_emb T (rect hab hbT hF)))
  apply Lp.ext
  change _ =ᵐ[P] ⇑(restrictPred (μ := μ) (T := H) (E b) hEb C - restrictPred (E a) hEa C)
  filter_upwards [shiftedScalar_ae hτ hbound (emb μ T (rect hab hbT hF)), hr,
    Lp.coeFn_sub (restrictPred (μ := μ) (T := H) (E b) hEb C) (restrictPred (E a) hEa C),
    coeFn_indicatorCLM (E b) hEb C, coeFn_indicatorCLM (E a) hEa C,
    coeFn_constRow (ℱ := cutFiltration hτ) (μ := μ) H 1, ae_mem_pred_horizon (μ := μ)
      (ℱ := cutFiltration hτ) H] with p h1 h2 h3 h4 h5 h6 hh
  rw [h1, h2, uncurry_rect hab hbT hF, h3, Pi.sub_apply, h4, h5]
  rcases p with ⟨s, ω⟩
  have hs : 0 < s := hh.1.1
  have htest (x : ℝ≥0) (hw : ω ∈ F) : (s, ω) ∈ E x ↔ τ ω + s ≤ x := by
    simp only [E, stopSet, mem_ofPred_eq, elapsedDate, hw, ite_true, WithTop.coe_le_coe]
    by_cases hx : τ ω ≤ x
    · rw [le_tsub_iff_right hx, add_comm]
    · have hlt := lt_of_not_ge hx
      rw [tsub_eq_zero_of_le hlt.le]
      exact iff_of_false (not_le.mpr hs) (not_le.mpr (hlt.trans_le le_self_add))
  by_cases hw : ω ∈ F
  · have hsA (ha : τ ω + s ≤ a) : (τ ω + s, ω) ∉ Ioc a b ×ˢ F :=
      fun h ↦ (not_lt_of_ge ha) h.1.1
    have hsB (hb : b < τ ω + s) : (τ ω + s, ω) ∉ Ioc a b ×ˢ F :=
      fun h ↦ (not_le_of_gt hb) h.1.2
    change (Ioc a b ×ˢ F).indicator (fun _ ↦ (1 : ℝ)) (τ ω + s, ω) = _
    rcases le_or_gt (τ ω + s) a with ha | ha
    · rw [indicator_of_notMem (hsA ha), indicator_of_mem ((htest b hw).2 (ha.trans hab)),
        indicator_of_mem ((htest a hw).2 ha), h6, sub_self]
    · rcases le_or_gt (τ ω + s) b with hb | hb
      · rw [indicator_of_mem (show (τ ω + s, ω) ∈ Ioc a b ×ˢ F from ⟨⟨ha, hb⟩, hw⟩),
          indicator_of_mem ((htest b hw).2 hb),
          indicator_of_notMem (mt (htest a hw).1 (not_le.mpr ha)), h6, sub_zero]
      · rw [indicator_of_notMem (hsB hb),
          indicator_of_notMem (mt (htest b hw).1 (not_le.mpr hb)),
          indicator_of_notMem (mt (htest a hw).1 (not_le.mpr ha)), sub_self]
  · have hmE (x : ℝ≥0) : (s, ω) ∈ E x := by simp [E, stopSet, elapsedDate, hw]
    rw [indicator_of_notMem (show calendarPoint τ (s, ω) ∉ Ioc a b ×ˢ F from fun h ↦ hw h.2),
      indicator_of_mem (hmE b), indicator_of_mem (hmE a), sub_self]

omit [Fintype J] in
private theorem itoCont_sub (h : BrownianFiltration μ ℱ B) (j : J) (T : ℝ≥0)
    (f g : Lp ℝ 2 (predMeasure ℱ μ T)) :
    ∀ᵐ ω ∂μ, ∀ t, itoCont B j T (f - g) t ω = itoCont B j T f t ω - itoCont B j T g t ω := by
  refine ae_forall_eq_of_continuous (itoCont_continuous h j T _) ?_ fun t ↦ ?_
  · filter_upwards [itoCont_continuous h j T f, itoCont_continuous h j T g] with ω hf hg
    exact hf.sub hg
  · have hh := itoCont_version h j T (f - g) t
    rw [map_sub] at hh
    filter_upwards [hh, itoCont_version h j T f t, itoCont_version h j T g t,
      Lp.coeFn_sub (itoAt h j T (min t T) f) (itoAt h j T (min t T) g)] with ω h1 h2 h3 h4
    rw [h1, h4, Pi.sub_apply, h2, h3]

include hB in
omit [Fintype J] in
private theorem itoCont_rect (j : J) {a b : ℝ≥0} (hab : a ≤ b) (hbT : b ≤ T) {F : Set Ω}
    (hF : MeasurableSet[ℱ a] F) : ∀ᵐ ω ∂μ, ∀ t,
    itoCont B j T (emb μ T (rect hab hbT hF)) t ω =
      F.indicator (fun ω ↦ B j (min b t) ω - B j (min a t) ω) ω := by
  refine ae_forall_eq_of_continuous (itoCont_continuous hB j T _) ?_ fun t ↦ ?_
  · filter_upwards [(hB.brownian j).cont] with ω hw
    by_cases hω : ω ∈ F
    · simp only [indicator_of_mem hω]
      exact (hw.comp (continuous_const.min continuous_id)).sub
        (hw.comp (continuous_const.min continuous_id))
    · simp only [indicator_of_notMem hω]
      exact continuous_const
  · have hmin (a' : ℝ≥0) (ha' : a' ≤ T) : min a' (min t T) = min a' t := by
      rw [min_comm t T, ← min_assoc, min_eq_left ha']
    apply (itoCont_version hB j T _ t).trans
    simpa only [hmin a (hab.trans hbT), hmin b hbT] using itoAt_rect hB j hab hbT hF (min t T)

omit [Fintype J] in
private theorem cut_evaluation (j : J) (f : Lp ℝ 2 (predMeasure ℱ μ T))
    {σ : Ω → ℝ≥0} (hσ : IsStoppingTime ℱ (fun ω ↦ (σ ω : WithTop ℝ≥0)))
    (hσT : ∀ ω, σ ω ≤ T) :
    ⇑(itoAt hB j T T (restrictPred (stopSet fun ω ↦ (σ ω : WithTop ℝ≥0))
      (measurableSet_stopSet hσ) f)) =ᵐ[μ] fun ω ↦ itoCont B j T f (σ ω) ω := by
  filter_upwards [itoCont_version hB j T (restrictPred _ (measurableSet_stopSet hσ) f) T,
    itoCont_stopSet_all hB j T f hσ] with ω h1 h2
  simp only [min_self] at h1
  rw [← h1, h2, stoppedProcess, min_eq_right (WithTop.coe_le_coe.mpr (hσT ω))]
  rfl

private theorem cut_increment {V : Type*} [AddGroup V] (v : ℝ≥0 → V) (a s t : ℝ≥0) :
    v (s + min t (a - s)) - v s = v (min a (s + t)) - v (min a s) := by
  rcases le_total s a with h | h
  · rw [add_min, add_tsub_cancel_of_le h, min_comm (s + t), min_eq_right h]
  · rw [tsub_eq_zero_of_le h, min_eq_right zero_le, add_zero,
      min_eq_left (h.trans le_self_add), min_eq_left h, sub_self, sub_self]

set_option linter.unusedFintypeInType false in
include hB in
private theorem cut_rect_integral (j : J) {a b : ℝ≥0} (hab : a ≤ b) (hbT : b ≤ T)
    {F : Set Ω} (hF : MeasurableSet[ℱ a] F) (t : ℝ≥0) :
    ∀ᵐ ω ∂μ, itoCont (cutBrownian B τ) j H
      (shiftedScalar hτ hbound (emb μ T (rect hab hbT hF))) t ω =
      itoCont B j T (emb μ T (rect hab hbT hF)) (τ ω + min t H) ω -
        itoCont B j T (emb μ T (rect hab hbT hF)) (τ ω) ω := by
  let hc := cut_brownian_ground hB hτ
  let C := constRow (ℱ := cutFiltration hτ) (μ := μ) H 1
  let L (x : ℝ≥0) (hx : MeasurableSet[ℱ x] F) :=
    restrictPred (stopSet (elapsedDate τ x F))
      (measurableSet_stopSet (elapsedDate_stopping hτ hx)) C
  let hFb := ℱ.mono hab _ hF
  rw [shifted_rect hτ hbound hab hbT hF]
  filter_upwards [itoCont_sub hc j H (L b hFb) (L a hF),
    itoCont_stopSet_all hc j H C (elapsedDate_stopping hτ hFb),
    itoCont_stopSet_all hc j H C (elapsedDate_stopping hτ hF),
    CountableScopeRepair.itoCont_constant hc H j 1, cutBrownian_original hB τ,
    itoCont_rect hB j hab hbT hF]
    with ω hsub hb ha hconst hsource hrect
  rw [hsub t, hb t, ha t, hrect, hrect]
  by_cases hw : ω ∈ F
  · have hcoe (s : ℝ≥0) : (s : WithTop ℝ≥0).untopA = s := rfl
    change ∀ s, itoCont (cutBrownian B τ) j H C s ω = _ at hconst
    simp only [stoppedProcess, elapsedDate, hw, ite_true, ← WithTop.coe_min, hcoe,
      indicator_of_mem hw]
    rw [hconst, hconst]
    simp only [one_mul, hsource, add_zero, sub_self, sub_zero]
    rw [min_right_comm t (b - τ ω) H, min_right_comm t (a - τ ω) H]
    have hz := cut_increment (fun s ↦ B j s ω) b (τ ω) (min t H)
    have hz' := cut_increment (fun s ↦ B j s ω) a (τ ω) (min t H)
    rw [hz, hz']
    ring
  · simp [stoppedProcess, elapsedDate, hw]

set_option maxHeartbeats 1000000 in
-- Identifying the two continuous linear maps unfolds distinct predictable measures.
set_option linter.unusedFintypeInType false in
include hB in
/-- At a bounded random cut the original Itô integral's increment equals the elapsed integral
against the corresponding original shifted Brownian source. -/
theorem itoCont_shifted (j : J) (f : Lp ℝ 2 (predMeasure ℱ μ T)) : ∀ᵐ ω ∂μ, ∀ t,
    itoCont (cutBrownian B τ) j H (shiftedScalar hτ hbound f) t ω =
      itoCont B j T f (τ ω + min t H) ω - itoCont B j T f (τ ω) ω := by
  let hc := cut_brownian_ground hB hτ
  refine ae_forall_eq_of_continuous (itoCont_continuous hc j H _) ?_ fun t ↦ ?_
  · filter_upwards [itoCont_continuous hB j T f] with ω hw
    exact (hw.comp (continuous_const.add (continuous_id.min continuous_const))).sub continuous_const
  · let σ (ω : Ω) := τ ω + min t H
    let hσ := cut_add_stopping hτ (min t H)
    have hσT (ω : Ω) : σ ω ≤ T := (add_le_add le_rfl (min_le_right t H)).trans (hbound ω)
    have hτT (ω : Ω) : τ ω ≤ T := (le_self_add : τ ω ≤ τ ω + H).trans (hbound ω)
    let R (γ : Ω → ℝ≥0) (hγ : IsStoppingTime ℱ (fun ω ↦ (γ ω : WithTop ℝ≥0))) :=
      (itoAt hB j T T).comp (restrictPred (stopSet (fun ω ↦ (γ ω : WithTop ℝ≥0)))
        (measurableSet_stopSet hγ))
    have heq : (itoAt hc j H (min t H)).comp (shiftedScalar hτ hbound) = R σ hσ - R τ hτ := by
      apply clm_ext_rect
      intro a b hab hb F hF
      let g := emb μ T (rect hab hb hF)
      apply Lp.ext
      simp only [ContinuousLinearMap.comp_apply, sub_apply]
      filter_upwards [cut_rect_integral hτ hB hbound j hab hb hF t,
        itoCont_version hc j H (shiftedScalar hτ hbound g) t,
        cut_evaluation hB j g hσ hσT, cut_evaluation hB j g hτ hτT,
        Lp.coeFn_sub (R σ hσ g) (R τ hτ g)] with ω h1 h2 h3 h4 h5
      change _ = (R σ hσ g - R τ hτ g) ω
      rw [h5, Pi.sub_apply, ← h2]
      exact h1.trans (congrArg₂ (· - ·) h3.symm h4.symm)
    have heval := DFunLike.congr_fun heq f
    simp only [ContinuousLinearMap.comp_apply, sub_apply] at heval
    filter_upwards [itoCont_version hc j H (shiftedScalar hτ hbound f) t,
      cut_evaluation hB j f hσ hσT, cut_evaluation hB j f hτ hτT,
      Lp.coeFn_sub (R σ hσ f) (R τ hτ f)] with ω h1 h2 h3 h4
    rw [h1, heval, h4, Pi.sub_apply]
    exact congrArg₂ (· - ·) h2 h3

/-- Translate the coordinate functions of a finite joint stochastic row. -/
def shiftedRow (f : OriginalRow ℱ μ T J) : OriginalRow (cutFiltration hτ) μ H J :=
  ⟨fun j ↦ shiftedScalar hτ hbound (f j), @Memℓp.all J
    (fun _ : J ↦ Lp ℝ 2 (predMeasure (cutFiltration hτ) μ H)) 2
    (fun _ ↦ inferInstance) _ _⟩

/-- Read the translated row on an individual original source. -/
theorem shiftedRow_apply (f : OriginalRow ℱ μ T J) (j : J) :
    shiftedRow hτ hbound f j = shiftedScalar hτ hbound (f j) := rfl

/-- The random translation of a row takes every source in the same original family along the
same cut. This transports the full native stochastic increment, including dependent loadings. -/
theorem rowCont_shifted (f : OriginalRow ℱ μ T J) : ∀ᵐ ω ∂μ, ∀ t,
    rowCont (cut_brownian_ground hB hτ) H (shiftedRow hτ hbound f) t ω =
      rowCont hB T f (τ ω + min t H) ω - rowCont hB T f (τ ω) ω := by
  filter_upwards [rowCont_finite (cut_brownian_ground hB hτ) H (shiftedRow hτ hbound f),
    rowCont_finite hB T f, ae_all_iff.mpr fun j ↦ itoCont_shifted hτ hB hbound j (f j)]
    with ω h1 h2 h3 t
  rw [h1, h2, h2]
  simp only [itoVecCont, ← Finset.sum_sub_distrib, shiftedRow_apply]
  exact Finset.sum_congr rfl fun j _ ↦ h3 j t

end
end MindFormal.A1553NativeStopping
