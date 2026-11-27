import MindFormal.Chapters.Ch20.PreparationOnset
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Algebra.BigOperators.Ring.Finset

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.Readiness
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]

/-- RD6.1's count uses the original global output record and a strict
pre-onset inequality; a mark at onset belongs to the response instead. -/
def preparatoryMarks (E : StateExperiment Ω N n T Λ J) (τ : Ω → ℝ≥0)
    (o : Fin N) (ω : Ω) : Set ℕ :=
  {k | ∃ t, (E.supportHistory ω).event false k = some (t,o) ∧ t < (τ ω : ℝ)}

def preparatoryCount (E : StateExperiment Ω N n T Λ J) (τ : Ω → ℝ≥0)
    (o : Fin N) (ω : Ω) : ℕ := (preparatoryMarks E τ o ω).ncard

/-- Native refractory spacing proves finiteness at every finite onset,
without a bound on the onset or a supplied finite-count premise. -/
theorem preparatory_marks_finite (E : StateExperiment Ω N n T Λ J)
    (τ : Ω → ℝ≥0) (o : Fin N) (ω : Ω) :
    (preparatoryMarks E τ o ω).Finite := by
  apply (physicalGlobal_event_count (E.supportHistory ω) (τ ω) false).1.subset
  rintro k ⟨t,he,ht⟩
  simp only [mem_ofPred_eq,he,censorNativeEvent,ht.le,ite_true,ne_eq,reduceCtorEq,not_false_eq_true]

private theorem preparatory_slot_iff (E : StateExperiment Ω N n T Λ J)
    (τ : Ω → ℝ≥0) (o : Fin N) (L : ℝ≥0) (hL : ∀ ω, τ ω ≤ L) (ω : Ω) (k : ℕ) :
    k ∈ preparatoryMarks E τ o ω ↔
      (E.supportRecord L false k ω).2 = Sum.inl o ∧
        (E.supportRecord L false k ω).1 < (τ ω : ℝ) := by
  constructor
  · rintro ⟨t,he,ht⟩
    have hf : (E.supportHistory ω).finiteEvent L false k = some (t,o) := by
      rw [physicalGlobal_event_eq]
      exact (censorNativeEvent_some _ _ _).mpr ⟨he,ht.le.trans (hL ω)⟩
    rw [(slot_iff_event E L k ω t o).mpr hf]
    exact ⟨rfl,ht⟩
  · rintro ⟨hl,ht⟩
    have hf := (slot_iff_event E L k ω (E.supportRecord L false k ω).1 o).mp
      (Prod.ext rfl hl)
    rw [physicalGlobal_event_eq] at hf
    exact ⟨_,((censorNativeEvent_some _ _ _).mp hf).1,ht⟩

/-- RD6.1: the actual preparatory count is measurable for every bounded
stopping onset. The deterministic finite summation is derived from native
spacing and closed-prefix agreement, not assumed of the action record. -/
theorem preparatory_count_measurable (E : StateExperiment Ω N n T Λ J)
    {τ : Ω → ℝ≥0}
    (hτ : IsStoppingTime E.ground.filtration (fun ω ↦ (τ ω : WithTop ℝ≥0)))
    (L : ℝ≥0) (hL : ∀ ω, τ ω ≤ L) (o : Fin N) :
    Measurable (preparatoryCount E τ o) := by
  classical
  let M := ⌊(L : ℝ) / E.mind.pause false⌋₊ + 1
  let P := fun k ω ↦ (E.supportRecord L false k ω).2 = Sum.inl o ∧
    (E.supportRecord L false k ω).1 < (τ ω : ℝ)
  have hcap (ω : Ω) (k : ℕ) (hk : k ∈ preparatoryMarks E τ o ω) : k < M := by
    obtain ⟨t,he,ht⟩ := hk
    have hf : (E.supportHistory ω).finiteEvent L false k = some (t,o) := by
      rw [physicalGlobal_event_eq]
      exact (censorNativeEvent_some _ _ _).mpr ⟨he,ht.le.trans (hL ω)⟩
    have hb := native_event_index_cap
      (((E.supportHistory ω).toFinite L).observe
        ((E.supportHistory ω).toFinite L).coupledPath false) hf
    exact Nat.lt_succ_of_le hb
  have he (ω : Ω) : preparatoryCount E τ o ω =
      ∑ k ∈ Finset.range M, if P k ω then (1 : ℕ) else 0 := by
    have hs : preparatoryMarks E τ o ω =
        (Finset.filter (fun k ↦ P k ω) (Finset.range M) : Set ℕ) := by
      ext k
      simp only [Finset.mem_coe,Finset.mem_filter,Finset.mem_range]
      exact ⟨fun hk ↦ ⟨hcap ω k hk,(preparatory_slot_iff E τ o L hL ω k).mp hk⟩,
        fun hk ↦ (preparatory_slot_iff E τ o L hL ω k).mpr hk.2⟩
    rw [preparatoryCount,hs,Set.ncard_coe_finset]
    rw [Finset.sum_boole]
    rfl
  rw [funext he]
  apply Finset.measurable_sum
  intro k _
  have hmτ : Measurable (fun ω ↦ (τ ω : ℝ)) := by
    have hm : Measurable τ := by
      simpa only [WithTop.untopD_coe] using hτ.measurable'.untopD 0
    exact hm.subtype_coe
  exact Measurable.ite
    ((measurableSet_eq_fun (E.support_record_measurable L false k).snd measurable_const).inter
      (measurableSet_lt (E.support_record_measurable L false k).fst hmτ))
    measurable_const measurable_const

/-- RD6.1's delivered primary cost, on the original own input. -/
def deliveredCost (E : StateExperiment Ω N n T Λ J) (τ : Ω → ℝ≥0)
    (b : Fin n) (ω : Ω) : ℝ :=
  ∫ s in (0 : ℝ)..(τ ω : ℝ),
    E.mind.delivery (fun i : E.mind.primary ↦ (E.supportHistory ω).input s i.val) b

private theorem compact_own_input_measurable (E : StateExperiment Ω N n T Λ J)
    (L : ℝ≥0) : Measurable (fun p : Ω × HorizonTime (L : ℝ) ↦
      (E.supportHistory p.1).input p.2) := by
  classical
  let S := E.own.data.toPhysicalNoiseData
  have hm := causalWorld_compact_input_measurable S.μ S.filtration S.world S.causal L
  have hr := (physicalBrownian_adapted_stopping S).2.1 L
  have hg := S.filtration.mono (show (0 : ℝ≥0) ≤ L from bot_le) _
    (physicalBrownian_good_measurable S)
  have he : (fun p : Ω × HorizonTime (L : ℝ) ↦ (S.globalData p.1).input p.2) =
      (fun p ↦ if S.Good p.1 then
        strictPastInput S.world p.2 (((S.globalData p.1).toFinite L).coupledHistory false).val
          p.1 else 0) := by
    funext p
    rw [physicalGlobal_input_eq _ L _ p.2.property]
    simp only [PhysicalWorld.input,PhysicalGlobalData.toFinite,max_eq_left p.2.property.1,
      PhysicalNoiseData.globalData,strictPastInput]
  have ha : Measurable[S.filtration L |>.prod inferInstance]
      (fun p : Ω × HorizonTime (L : ℝ) ↦ (S.globalData p.1).input p.2) := by
    rw [he]
    let : MeasurableSpace Ω := S.filtration L
    have hh := (measurable_pi_apply false).comp hr
    have hw := hm.comp ((measurable_fst.prodMk (hh.comp measurable_fst)).prodMk measurable_snd)
    exact Measurable.ite (hg.preimage measurable_fst) hw measurable_const
  exact ha.mono (sup_le_sup (MeasurableSpace.comap_mono (S.filtration.le L)) le_rfl) le_rfl

attribute [local irreducible] PhysicalGlobalData.input

/-- RD6.1: primary delivered cost is measurable for every bounded stopping
onset. Joint measurability of the endogenous strict-past input is derived
from the primitive causal world and the adapted native prefix. No cost
expectation or integrability premise is used or asserted. -/
theorem delivered_cost_measurable (E : StateExperiment Ω N n T Λ J)
    {τ : Ω → ℝ≥0}
    (hτ : IsStoppingTime E.ground.filtration (fun ω ↦ (τ ω : WithTop ℝ≥0)))
    (L : ℝ≥0) (hL : ∀ ω, τ ω ≤ L) (b : Fin n) :
    Measurable (deliveredCost E τ b) := by
  let q : ℝ → HorizonTime (L : ℝ) := Set.projIcc (0 : ℝ) (L : ℝ) L.coe_nonneg
  have hq : Measurable q := continuous_projIcc.measurable
  let u := fun p : Ω × ℝ ↦
    (fun i : E.mind.primary ↦ (E.supportHistory p.1).input (q p.2) i.val)
  have hemb : Measurable (fun p : Ω × ℝ ↦ (p.1,q p.2)) :=
    measurable_fst.prodMk (hq.comp measurable_snd)
  have hv := (compact_own_input_measurable E L).comp hemb
  have hu : Measurable u := by
    apply Measurable.of_eval
    intro i
    exact (measurable_pi_apply i.val).comp hv
  have hup (p : Ω × ℝ) : 0 ≤ u p := by
    intro i
    change 0 ≤ (E.supportHistory p.1).input (q p.2) i.val
    unfold PhysicalGlobalData.input
    exact (E.supportHistory p.1).nonnegative _
      (((E.supportHistory p.1).toFinite (q p.2).val.toNNReal).coupledHistory false).property
      _ (le_max_right _ _) i.val
  have hp := positiveVector_properties (J := E.mind.primary)
  have hd := locallyLipschitz_retract E.admission.delivery_lipschitz hp.1 hp.2.2.1 hp.2.1
  have hk : Measurable (fun p ↦ E.mind.delivery (u p) b) := by
    have hm := (measurable_pi_apply b).comp (hd.continuous.measurable.comp hu)
    convert hm using 1
    funext p
    simp only [Function.comp_apply,hp.2.2.2 _ (hup p)]
  have hmτ : Measurable (fun ω ↦ (τ ω : ℝ)) := by
    have hm : Measurable τ := by
      simpa only [WithTop.untopD_coe] using hτ.measurable'.untopD 0
    exact hm.subtype_coe
  have hA : MeasurableSet {p : Ω × ℝ | 0 < p.2 ∧ p.2 ≤ (τ p.1 : ℝ)} :=
    (measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_le measurable_snd (hmτ.comp measurable_fst))
  have hm := (hk.indicator hA).stronglyMeasurable.integral_prod_right' (ν := volume)
  convert hm.measurable using 1
  funext ω
  symm
  rw [deliveredCost,intervalIntegral.integral_of_le (τ ω).coe_nonneg]
  rw [← integral_indicator measurableSet_Ioc]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun s ↦ by
    by_cases hs : s ∈ Ioc (0 : ℝ) (τ ω : ℝ)
    · have hqeq : (q s : ℝ) = s := by
        exact congrArg Subtype.val (Set.projIcc_of_mem (h := L.coe_nonneg)
          ⟨hs.1.le,hs.2.trans (hL ω)⟩)
      simp only [Set.indicator_of_mem hs]
      rw [Set.indicator_of_mem (show (ω,s) ∈
        {p : Ω × ℝ | 0 < p.2 ∧ p.2 ≤ (τ p.1 : ℝ)} from hs)]
      simp only [u,hqeq]
    · simp only [Set.indicator_of_notMem hs]
      exact Set.indicator_of_notMem (show (ω,s) ∉
        {p : Ω × ℝ | 0 < p.2 ∧ p.2 ≤ (τ p.1 : ℝ)} from hs) _

end
end MindFormal.Readiness
