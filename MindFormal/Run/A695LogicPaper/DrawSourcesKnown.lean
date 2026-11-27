import MindFormal.Run.A695LogicPaper.DrawAdapted
import MindFormal.Tools.A695LogicPaper.DrawInnovation
import MindFormal.Tools.A695LogicPaper.DrawLocal

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.A695LogicPaper.PrivatePaper
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter
open scoped NNReal

variable {Ω J T Λ : Type*} [MeasurableSpace Ω]
  [Fintype J] [Fintype T] [Fintype Λ] {N n : ℕ}

/-- The auxiliary ideal comparison, hence its bit, is known at the end of
its actual original-source window. This also accounts for the Borel extension
used only off continuous source paths. -/
theorem freshContrast_at_known (E : StateExperiment Ω N n T Λ J)
    (a : ℝ≥0) (coeff : J → ℝ) (ν G : ℝ) (h : ℝ≥0) :
    Measurable[E.ground.filtration (a+h)]
      (freshContrast E.ground.brownian (fun _ ↦ a) coeff ν G h) := by
  have hB : BrownianFiltration E.ground.μ E.ground.filtration E.ground.brownian :=
    E.bridge.brownian
  let past := fun ω j t ↦
    BrownianFiltration.continuousSources E.ground.brownian ω j (a+min t h)-
      BrownianFiltration.continuousSources E.ground.brownian ω j a
  have hp : Measurable[E.ground.filtration (a+h)] past := by
    have had := hB.continuousSources_adapted E.completed
    have hmono : ∀ {s t : ℝ≥0},s ≤ t → E.ground.filtration s ≤ E.ground.filtration t :=
      E.ground.filtration.mono
    let : MeasurableSpace Ω := E.ground.filtration (a+h)
    refine Measurable.of_eval fun j ↦ Measurable.of_eval fun t ↦ ?_
    exact ((had j (a+min t h)).mono
      (hmono (add_le_add le_rfl (min_le_right t h))) le_rfl).sub
      ((had j a).mono
        (hmono (le_add_right le_rfl)) le_rfl)
  let F := fun ω ↦ filteredSource ν G h (normalizedPath coeff (past ω))
  have hm : Measurable[E.ground.filtration (a+h)] F :=
    (filteredSource_measurable ν G h).comp ((normalizedPath_measurable coeff).comp hp)
  have he : F=ᵐ[E.ground.μ]
      freshContrast E.ground.brownian (fun _ ↦ a) coeff ν G h := by
    filter_upwards [hB.continuousSources_eq,
      ae_all_iff.mpr fun j ↦ (hB.brownian j).cont] with ω hc hb
    apply filteredSource_local
    · exact (continuous_finsetSum _ fun j _ ↦
        (((BrownianFiltration.continuousSources E.ground.brownian ω j).continuous.comp
          (continuous_const.add (continuous_id.min continuous_const))).sub
          continuous_const).const_mul (coeff j)).const_mul _
    · exact (continuous_finsetSum _ fun j _ ↦
        (((hb j).comp (continuous_const.add continuous_id)).sub continuous_const).const_mul
          (coeff j)).const_mul _
    · intro s hs
      unfold normalizedPath
      congr 1
      apply Finset.sum_congr rfl
      intro j _
      simp only [past,min_eq_left hs,hc j,BrownianFiltration.futureAt,
        BrownianFiltration.future]
  intro s hs
  apply filtration_measurable_of_ae E (a+h) (hs.preimage hm)
  filter_upwards [he] with ω hω
  change (F ω ∈ s)=(_ ∈ s)
  rw [hω]

end
end MindFormal.A695LogicPaper.PrivatePaper
