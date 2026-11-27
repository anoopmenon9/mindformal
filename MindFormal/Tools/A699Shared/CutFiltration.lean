import MindFormal.Tools.BrownianStrongMarkov
import MindFormal.Tools.NativeTimes
import MindFormal.Tools.GroupsWorld.StoppedReads
set_option linter.style.header false

namespace MindFormal.A699Shared
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal

variable {Ω J : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
  {ℱ : Filtration ℝ≥0 mΩ} {B : J → ℝ≥0 → Ω → ℝ}

theorem cut_add_stopping {τ : Ω → ℝ≥0}
    (hτ : IsStoppingTime ℱ (fun ω ↦ (τ ω : WithTop ℝ≥0))) (s : ℝ≥0) :
    IsStoppingTime ℱ (fun ω ↦ ((τ ω + s : ℝ≥0) : WithTop ℝ≥0)) := by
  simpa only [WithTop.coe_add] using isStoppingTime_add_const hτ s

/-- The elapsed filtration is the original information at τ+t, including
all observed and unobserved world information already present there. -/
def cutFiltration {τ : Ω → ℝ≥0}
    (hτ : IsStoppingTime ℱ (fun ω ↦ (τ ω : WithTop ℝ≥0))) : Filtration ℝ≥0 mΩ where
  seq t := (cut_add_stopping hτ t).measurableSpace
  mono' := fun s t hst ↦ (cut_add_stopping hτ s).measurableSpace_mono
    (cut_add_stopping hτ t) (fun _ ↦ WithTop.coe_le_coe.mpr (add_le_add le_rfl hst))
  le' t := (cut_add_stopping hτ t).measurableSpace_le

theorem cutFiltration_zero {τ : Ω → ℝ≥0}
    (hτ : IsStoppingTime ℱ (fun ω ↦ (τ ω : WithTop ℝ≥0))) :
    cutFiltration hτ 0 = hτ.measurableSpace := by
  simp only [cutFiltration, add_zero]

/-- A continuous original adapted state remains adapted after the cut,
without any Markov or independence assumption on that state. -/
theorem cut_adapted {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] {X : ℝ≥0 → Ω → E}
    (ha : StronglyAdapted ℱ X) (hc : ∀ ω, Continuous (fun t ↦ X t ω))
    {τ : Ω → ℝ≥0} (hτ : IsStoppingTime ℱ (fun ω ↦ (τ ω : WithTop ℝ≥0))) :
    StronglyAdapted (cutFiltration hτ) (fun t ω ↦ X (τ ω + t) ω) := by
  intro t
  exact (GroupsWorld.measurable_progressive_sample
    (ha.isStronglyProgressive_of_continuous hc) (cut_add_stopping hτ t)).stronglyMeasurable

/-- The actual original noise increments after a finite stopping cut
have Brownian finite-dimensional laws and continuous paths. They are the
original increments on the same samples, rather than a replacement bank. -/
theorem cut_source_brownian [Finite J] [IsProbabilityMeasure μ]
    (hB : BrownianFiltration μ ℱ B) {τ : Ω → ℝ≥0}
    (hτ : IsStoppingTime ℱ (fun ω ↦ (τ ω : WithTop ℝ≥0))) (j : J) :
    IsBrownianReal (fun t ω ↦ B j (τ ω + t) ω - B j (τ ω) ω) μ := by
  have hi : IdentDistrib (BrownianFiltration.futureAt B τ)
      (fun ω j t ↦ B j t ω) μ μ :=
    ⟨hB.aemeasurable_futureAt hτ,
      (Measurable.of_eval fun j ↦ Measurable.of_eval fun t ↦ hB.measurable j t).aemeasurable,
      hB.map_futureAt_eq_paths hτ⟩
  constructor
  · constructor
    intro I
    have hm : Measurable (fun w : J → ℝ≥0 → ℝ ↦ I.restrict (w j)) :=
      I.measurable_restrict.comp (measurable_pi_apply j)
    exact (hi.comp hm).symm.hasLaw ((hB.brownian j).hasLaw I)
  · filter_upwards [(hB.brownian j).cont] with ω hc
    exact (hc.comp (continuous_const.add continuous_id)).sub continuous_const

/-- All original increments after elapsed time s are independent of the
full information at τ+s. This proves the filtration hypothesis needed by
fresh-increment arguments; it asserts no independence of the future world
from these increments or from preparation. -/
theorem cut_source_future_indep [Finite J] [IsProbabilityMeasure μ]
    (hB : BrownianFiltration μ ℱ B) {τ : Ω → ℝ≥0}
    (hτ : IsStoppingTime ℱ (fun ω ↦ (τ ω : WithTop ℝ≥0))) (s : ℝ≥0) :
    Indep (cutFiltration hτ s)
      (MeasurableSpace.comap (fun ω (p : J × ℝ≥0) ↦
        (B p.1 (τ ω + (s + p.2)) ω - B p.1 (τ ω) ω) -
          (B p.1 (τ ω + s) ω - B p.1 (τ ω) ω)) inferInstance) μ := by
  have hi := (hB.futureAt_indep (cut_add_stopping hτ s)).symm
  have hm : Measurable (fun w : J → ℝ≥0 → ℝ ↦ fun p : J × ℝ≥0 ↦ w p.1 p.2) :=
    Measurable.of_eval fun p ↦ (measurable_pi_apply p.2).comp (measurable_pi_apply p.1)
  have he : (fun ω (p : J × ℝ≥0) ↦
      (B p.1 (τ ω + (s + p.2)) ω - B p.1 (τ ω) ω) -
        (B p.1 (τ ω + s) ω - B p.1 (τ ω) ω)) =
      (fun w : J → ℝ≥0 → ℝ ↦ fun p : J × ℝ≥0 ↦ w p.1 p.2) ∘
        BrownianFiltration.futureAt B (fun ω ↦ τ ω + s) := by
    funext ω p
    simp only [Function.comp_apply, BrownianFiltration.futureAt, BrownianFiltration.future,
      add_assoc, sub_sub_sub_cancel_right]
  rw [he, ← MeasurableSpace.comap_comp]
  exact indep_of_indep_of_le_right hi (MeasurableSpace.comap_mono hm.comap_le)

end
end MindFormal.A699Shared
