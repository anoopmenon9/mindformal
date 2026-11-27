import MindFormal.Tools.CountableScopeRepair.Tail
import MindFormal.Tools.GroupsWorld.ElementaryRows
import MindFormal.Tools.GroupsWorld.RowCutMaximal
import MindFormal.Tools.ConstantIntegral
import MindFormal.Tools.ContinuousSources
set_option linter.style.header false

namespace MindFormal.CountableScopeRepair
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology
open ItoFiltration GroupsWorld

variable {Ω J C : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} [Fintype C]

def projectedRow (H : ℝ≥0) (a : C → ℝ) (f : C → OriginalRow ℱ μ H J) :
    OriginalRow ℱ μ H J := ∑ c, a c • f c

omit [Fintype C] in
theorem rowCont_sum (hB : BrownianFiltration μ ℱ B) (H : ℝ≥0)
    (s : Finset C) (f : C → OriginalRow ℱ μ H J) :
    ∀ᵐ ω ∂μ, ∀ t, rowCont hB H (∑ c ∈ s, f c) t ω =
      ∑ c ∈ s, rowCont hB H (f c) t ω := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using rowCont_loading_zero hB H
  | @insert c s hc ih =>
    filter_upwards [ih, rowCont_add hB H (f c) (∑ i ∈ s, f i)] with ω hi ha t
    simpa only [Finset.sum_insert hc] using (ha t).trans (congrArg (_ + ·) (hi t))

theorem rowCont_projected (hB : BrownianFiltration μ ℱ B) (H : ℝ≥0)
    (a : C → ℝ) (f : C → OriginalRow ℱ μ H J) :
    ∀ᵐ ω ∂μ, ∀ t, rowCont hB H (projectedRow H a f) t ω =
      ∑ c, a c * rowCont hB H (f c) t ω := by
  filter_upwards [rowCont_sum hB H Finset.univ (fun c ↦ a c • f c),
    ae_all_iff.mpr fun c ↦ rowCont_smul hB H (a c) (f c)] with ω hs hc t
  exact (hs t).trans (Finset.sum_congr rfl fun c _ ↦ hc c t)

omit [IsProbabilityMeasure μ] in
theorem projectedRow_coe [Countable J] (H : ℝ≥0) (a : C → ℝ)
    (f : C → OriginalRow ℱ μ H J) :
    ∀ᵐ z ∂predMeasure ℱ μ H, ∀ j,
      projectedRow H a f j z = ∑ c, a c * f c j z := by
  have hi (j : J) : projectedRow H a f j = ∑ c, a c • f c j := by
    change (∑ c, a c • f c) j = _
    simp only [lp.coeFn_sum, Finset.sum_apply, lp.coeFn_smul, Pi.smul_apply]
  filter_upwards [ae_all_iff.mpr fun j ↦ Lp.coeFn_fun_finsetSum Finset.univ
    (fun c ↦ a c • f c j), ae_all_iff.mpr fun j ↦ ae_all_iff.mpr fun c ↦
      Lp.coeFn_smul (a c) (f c j)] with z hs hc j
  rw [hi j]
  exact (hs j).trans (Finset.sum_congr rfl fun c _ ↦ hc j c)

omit [Fintype C] in
theorem rowCont_single (hB : BrownianFiltration μ ℱ B) (H : ℝ≥0) (j : J)
    (f : Lp ℝ 2 (predMeasure ℱ μ H)) :
    ∀ᵐ ω ∂μ, ∀ t, rowCont hB H (singleRow H j f) t ω = itoCont B j H f t ω := by
  apply continuous_versions_indistinguishable (rowCont_continuous hB H _)
    (itoCont_continuous hB j H f)
  intro t
  have hv := rowCont_version hB H t (singleRow H j f)
  change rowCont hB H (singleRow H j f) t =ᵐ[μ]
    ⇑(conditionalL2 ℱ μ (min t H) (rowIntegral hB H (singleRow H j f))) at hv
  rw [rowIntegral_single, conditionalL2_ito] at hv
  exact hv.trans (itoCont_version hB j H f t).symm

omit [Fintype C] in
theorem itoCont_constant (hB : BrownianFiltration μ ℱ B) (H : ℝ≥0) (j : J)
    (c : ℝ) : ∀ᵐ ω ∂μ, ∀ t, itoCont B j H (constRow (ℱ := ℱ) (μ := μ) H c) t ω =
      c * (B j (min t H) ω - B j 0 ω) := by
  apply ae_forall_eq_of_continuous (itoCont_continuous hB j H _)
  · filter_upwards [(hB.brownian j).cont] with ω hω
    exact continuous_const.mul ((hω.comp (continuous_id.min continuous_const)).sub continuous_const)
  · intro t
    have he := itoAt_elementary hB j (show 0 ≤ H from bot_le) le_rfl
      (fun _ ↦ c) measurable_const (C := |c|) (fun _ ↦ le_rfl) (min t H)
    have hv := itoCont_version hB j H (constRow (ℱ := ℱ) (μ := μ) H c) t
    rw [constRow_eq_elementary] at hv
    filter_upwards [hv, he] with ω h1 h2
    rw [constRow_eq_elementary]
    apply h1.trans
    simpa only [min_eq_right (min_le_right t H),
      min_eq_left (show (0 : ℝ≥0) ≤ min t H from bot_le)] using h2

omit [Fintype C] in
theorem rowCont_single_const (hB : BrownianFiltration μ ℱ B) (H : ℝ≥0) (j : J)
    (c : ℝ) [Countable J] :
    ∀ᵐ ω ∂μ, ∀ t, t ≤ H → rowCont hB H (singleRow H j (constRow (ℱ := ℱ) (μ := μ) H c)) t ω =
      c * BrownianFiltration.continuousSources B ω j t := by
  filter_upwards [rowCont_single hB H j (constRow (ℱ := ℱ) (μ := μ) H c),
    itoCont_constant hB H j c, hB.continuousSources_eq] with ω hs hc hb t ht
  rw [hs t, hc t, min_eq_left ht, ← hb j t, ← hb j 0,
    BrownianFiltration.continuousSources_zero, sub_zero]

end
end MindFormal.CountableScopeRepair
