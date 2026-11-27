import MindFormal.Example.PageReductions.ZeroReturn
import MindFormal.Tools.ContinuousSources
import MindFormal.Tools.ContinuousReadEvents
set_option linter.style.header false

/-! R3's sign-dependent opposite-barrier bill. The entering sign is in the
old filtration; the whole future source is independent of that sign. -/
namespace MindFormal.PageReductions.Preparation
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal
variable {Ω J : Type*} [mΩ : MeasurableSpace Ω] [Countable J]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {F : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ}

private theorem hit_measurable {X : ℝ≥0 → Ω → ℝ}
    (hm : ∀ t, Measurable (X t)) (hc : ∀ ω, Continuous (fun t ↦ X t ω))
    (h : ℝ≥0) (c : ℝ) : MeasurableSet {ω | ∃ t ≤ h, c ≤ X t ω} := by
  have he := measurableSet_interval_hit (ℱ := ⊤)
    (fun t ↦ (hm t).stronglyMeasurable) hc 0 h c
  simpa only [mem_Icc,zero_le,true_and] using he

/-- Exact reflection bill for a barrier whose direction is selected from
the entering information. There is one normal-tail price, not a union of
two sign prices. The event is on the ground's original Brownian sources. -/
theorem opposite_hit_probability (hB : BrownianFiltration μ F B)
    (complete : ∀ s : Set Ω, μ s = 0 → MeasurableSet[F 0] s)
    (j : J) (a h : ℝ≥0) (hh : h ≠ 0) {c : ℝ} (hc : 0 ≤ c)
    (S : Set Ω) (hS : MeasurableSet[F a] S) :
    μ.real {ω | (ω ∈ S ∧ ∃ t ≤ h, B j (a+t) ω-B j a ω ≤ -c) ∨
      (ω ∉ S ∧ ∃ t ≤ h, c ≤ B j (a+t) ω-B j a ω)} =
        2*(gaussianReal 0 h).real (Ici c) := by
  let Y := fun ω k t ↦ BrownianFiltration.continuousSources B ω k (a+t)-
    BrownianFiltration.continuousSources B ω k a
  have he : Y =ᵐ[μ] BrownianFiltration.future B a := by
    filter_upwards [hB.continuousSources_eq] with ω hω
    funext k t
    exact congrArg₂ (· - ·) (hω k (a+t)) (hω k a)
  have hcont (ω : Ω) : Continuous (Y ω j) :=
    ((BrownianFiltration.continuousSources B ω j).continuous.comp
      (continuous_const.add continuous_id)).sub continuous_const
  have hYm (t) : Measurable (fun ω ↦ Y ω j t) :=
    ((hB.continuousSources_adapted complete j (a+t)).mono (F.le _) le_rfl).sub
      ((hB.continuousSources_adapted complete j a).mono (F.le _) le_rfl)
  have hyB : IsBrownianReal (fun t ω ↦ Y ω j t) μ := {
    toIsPreBrownianReal := ((hB.brownian j).shift a).toIsPreBrownianReal.congr
      (fun t ↦ he.mono fun ω hh ↦ (congrFun (congrFun hh j) t).symm)
    cont := Filter.Eventually.of_forall hcont }
  let U := {ω | ∃ t ≤ h, c ≤ Y ω j t}
  let D := {ω | ∃ t ≤ h, c ≤ -Y ω j t}
  have hU : MeasurableSet U := hit_measurable hYm hcont h c
  have hD : MeasurableSet D := hit_measurable (fun t ↦ (hYm t).neg)
    (fun ω ↦ (hcont ω).neg) h c
  have hUf : MeasurableSet[MeasurableSpace.comap Y inferInstance] U := by
    let : MeasurableSpace Ω := MeasurableSpace.comap Y inferInstance
    have hy : Measurable Y := Measurable.of_comap_le le_rfl
    exact hit_measurable
      (fun t ↦ (measurable_pi_apply t).comp ((measurable_pi_apply j).comp hy)) hcont h c
  have hDf : MeasurableSet[MeasurableSpace.comap Y inferInstance] D := by
    let : MeasurableSpace Ω := MeasurableSpace.comap Y inferInstance
    have hy : Measurable Y := Measurable.of_comap_le le_rfl
    exact hit_measurable
      (fun t ↦ ((measurable_pi_apply t).comp ((measurable_pi_apply j).comp hy)).neg)
      (fun ω ↦ (hcont ω).neg) h c
  have hi : @IndepFun Ω (J → ℝ≥0 → ℝ) Ω mΩ inferInstance (F a)
      (BrownianFiltration.future B a) id μ := by
    simpa only [IndepFun_iff_Indep,MeasurableSpace.comap_id] using hB.future_indep a
  have hi' : Indep (MeasurableSpace.comap Y inferInstance) (F a) μ := by
    simpa only [IndepFun_iff_Indep,MeasurableSpace.comap_id] using
      hi.congr he.symm (Filter.EventuallyEq.refl ..)
  have hUp := BrownianFiltration.reflection_principle hyB hc hh
  have hDp := BrownianFiltration.reflection_principle hyB.neg hc hh
  change μ.real U = _ at hUp
  change μ.real D = _ at hDp
  have hSU : μ.real (Sᶜ ∩ U) = μ.real Sᶜ*μ.real U := by
    rw [inter_comm]
    have hp := (Indep_iff _ _ _).mp hi' U Sᶜ hUf hS.compl
    simpa only [Measure.real,ENNReal.toReal_mul,mul_comm] using congrArg ENNReal.toReal hp
  have hSD : μ.real (S ∩ D) = μ.real S*μ.real D := by
    rw [inter_comm]
    have hp := (Indep_iff _ _ _).mp hi' D S hDf hS
    simpa only [Measure.real,ENNReal.toReal_mul,mul_comm] using congrArg ENNReal.toReal hp
  have htotal : μ.real ((S ∩ D) ∪ (Sᶜ ∩ U)) = 2*(gaussianReal 0 h).real (Ici c) := by
    have hd : Disjoint (S ∩ D) (Sᶜ ∩ U) :=
      Set.disjoint_left.mpr fun ω h1 h2 ↦ h2.1 h1.1
    rw [measureReal_union hd ((F.le a S hS).compl.inter hU),hSD,hSU,hUp,hDp]
    have hs := probReal_add_probReal_compl (μ := μ) (F.le a S hS)
    rw [← add_mul,hs,one_mul]
  refine (measureReal_congr ?_).trans htotal
  filter_upwards [he] with ω hω
  apply propext
  change _ ↔ (ω ∈ S ∧ ∃ t ≤ h, c ≤ -Y ω j t) ∨ (ω ∉ S ∧ ∃ t ≤ h, c ≤ Y ω j t)
  simp only [hω,BrownianFiltration.future]
  have hn (x : ℝ) : x ≤ -c ↔ c ≤ -x := by constructor <;> intro hx <;> linarith
  simp only [hn]

end
end MindFormal.PageReductions.Preparation
