import MindFormal.Run.ConditionalRowBudget
import MindFormal.Tools.Moments
set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false

namespace MindFormal
noncomputable section
open Set MeasureTheory ProbabilityTheory

/-- FR8 normalization and union accounting. `group` is the observed
rating event, `past` is a prompt-measurable preparation family, and `bad`
is the future row union. Only their joint masses enter; there is no
independence assumption. A measurable cover handles the supremum event
without adding any measurability premise about an excursion. -/
theorem preparation_future_budget {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (group past bad : Set Ω)
    (hgroup : MeasurableSet group) (_hpast : MeasurableSet past)
    (hpos : 0 < μ.real group) {ε s : ℝ} (hε : 0 ≤ ε) (_hs : 0 ≤ s)
    (hpre : μ.real (group ∩ pastᶜ) ≤ ε)
    (hfuture : μ.real (group ∩ past ∩ bad) ≤ s*μ.real (group ∩ past)) :
    ∃ good : Set Ω, MeasurableSet good ∧ good ⊆ group ∩ past ∧ good ⊆ badᶜ ∧
      (cond μ group).real goodᶜ ≤ min 1 (min 1 (ε/μ.real group)+min 1 s) := by
  have hne : μ group ≠ 0 := by
    intro he
    have : μ.real group=0 := by simp [Measure.real,he]
    linarith
  have := cond_isProbabilityMeasure (μ := μ) hne
  have hπ : 0 ≤ min 1 (ε/μ.real group) := le_min zero_le_one (div_nonneg hε hpos.le)
  have hbar : 0 ≤ min 1 s := le_min zero_le_one _hs
  by_cases hbig : 1 ≤ min 1 (ε/μ.real group)+min 1 s
  · refine ⟨∅,MeasurableSet.empty,empty_subset _,empty_subset _,?_⟩
    simp only [compl_empty,probReal_univ,min_eq_left hbig]
    exact le_rfl
  have hsmall : min 1 (ε/μ.real group)+min 1 s < 1 := lt_of_not_ge hbig
  have hratio : ε/μ.real group < 1 := by
    by_contra hr
    rw [min_eq_left (le_of_not_gt hr)] at hsmall
    linarith
  have hs1 : s < 1 := by
    by_contra hr
    rw [min_eq_left (le_of_not_gt hr)] at hsmall
    linarith
  have hμsub : μ.real (group ∩ past) ≤ μ.real group := measureReal_mono inter_subset_left
  have hf : μ.real (group ∩ past ∩ bad) ≤ s*μ.real group :=
    hfuture.trans (mul_le_mul_of_nonneg_left hμsub _hs)
  let failure := (group ∩ pastᶜ) ∪ (group ∩ past ∩ bad)
  have hfail : μ.real failure ≤ ε+s*μ.real group :=
    (measureReal_union_le _ _).trans (add_le_add hpre hf)
  obtain ⟨cover,hcover,hcm,hce⟩ := exists_measurable_superset μ failure
  let good := group \ cover
  have hgm : MeasurableSet good := hgroup.diff hcm
  have hgP : good ⊆ group ∩ past := by
    intro ω hω
    refine ⟨hω.1,?_⟩
    by_contra hn
    exact hω.2 (hcover (Or.inl ⟨hω.1,hn⟩))
  have hgb : good ⊆ badᶜ := by
    intro ω hω hb
    exact hω.2 (hcover (Or.inr ⟨hgP hω,hb⟩))
  refine ⟨good,hgm,hgP,hgb,?_⟩
  rw [min_eq_right (le_of_lt hratio),min_eq_right hs1.le]
  apply le_min (by simp)
  rw [live_cond_real μ group goodᶜ hgroup]
  apply (div_le_iff₀ hpos).mpr
  have hsub : group ∩ goodᶜ ⊆ cover := by
    intro ω hω
    by_contra hn
    exact hω.2 ⟨hω.1,hn⟩
  have hcoverReal : μ.real cover=μ.real failure := congrArg ENNReal.toReal hce
  have hmass := (measureReal_mono hsub).trans_eq hcoverReal
  have hcancel : (ε/μ.real group+s)*μ.real group=ε+s*μ.real group := by
    field_simp
  rw [hcancel]
  exact hmass.trans hfail

/-- The optional stratum form of FR8's preparation normalization. Good
histories in the stratum have the observed category; errors are charged
before conditioning and never silently discarded after grouping. -/
theorem preparation_stratum_denominator {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (stratum good group : Set Ω)
    (_hs : MeasurableSet stratum) (hg : MeasurableSet good)
    {w ε : ℝ} (hw : w ≤ μ.real stratum) (hε : μ.real goodᶜ ≤ ε)
    (hsub : stratum ∩ good ⊆ group) : w-ε ≤ μ.real group := by
  have hm := measureReal_inter_add_sdiff (μ := μ) (s := stratum) hg
  have hbad : μ.real (stratum \ good) ≤ ε :=
    (measureReal_mono (show stratum \ good ⊆ goodᶜ from sdiff_subset_compl _ _)).trans hε
  have hgood := measureReal_mono (μ := μ) hsub
  linarith

end
end MindFormal
