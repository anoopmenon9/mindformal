import MindFormal.Example.CompanionNativeSupport.ReleaseConvergence
set_option linter.style.header false

namespace MindFormal.CompanionNativeSupport.ReleaseDeadline
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
open A617PaperConsumers.Formation (Billed billedRow)
attribute [local instance] Classical.propDecidable

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The actual original two-copy innovation tube, including the full
physical construction's conull conditions. -/
def PairedGood (G : EquationGround Ω (Bool × Coord))
    (hG : CompletedEquationGround G) (c : CouplingParameter) (ω : Ω) : Prop :=
  let B₀ := coupledGround G identicalParameter
  let B₁ := coupledGround G c
  (experiment B₀
    (coupledGround_completed G hG identicalParameter)).own.data.toPhysicalNoiseData.Good ω ∧
  (experiment B₁ (coupledGround_completed G hG c)).own.data.toPhysicalNoiseData.Good ω ∧
  ∀ t ∈ Icc (0 : ℝ) horizon, ∀ d : Billed,
    |((experiment B₀ (coupledGround_completed G hG identicalParameter)).supportHistory ω).driver
      t.toNNReal (billedRow d)| ≤ radius ∧
    |((experiment B₁ (coupledGround_completed G hG c)).supportHistory ω).driver
      t.toNNReal (billedRow d)| ≤ radius

/-- Complete native state and matched first/second clock times converge
on good events with the original escape bill. The observation norm is the
maximum of the uniform full-state error and all four matched-time errors. -/
theorem native_good_observation_limit (G : EquationGround Ω (Bool × Coord))
    (hG : CompletedEquationGround G) :
    ∃ E : CouplingParameter → Set Ω,
      (∀ c, MeasurableSet (E c) ∧ G.μ.real (E c)ᶜ ≤ 567 / 10 ^ 6 ∧
        ∀ ω ∈ E c, PairedGood G hG c ω) ∧
      ∀ δ : ℝ, 0 < δ → Tendsto
        (fun c ↦ G.μ.real {ω | ω ∈ E c ∧ δ ≤
          ‖nativeObservation (coupledGround G c) (coupledGround_completed G hG c) ω -
            nativeObservation (coupledGround G identicalParameter)
              (coupledGround_completed G hG identicalParameter) ω‖})
        (𝓝 identicalParameter) (𝓝 0) := by
  have := G.probability
  classical
  have he (c : CouplingParameter) : ∃ E : Set Ω,
      MeasurableSet E ∧ G.μ.real Eᶜ ≤ 567 / 10 ^ 6 ∧
        ∀ ω ∈ E, PairedGood G hG c ω :=
    native_pair_escape (coupledGround G identicalParameter) (coupledGround G c)
      (coupledGround_completed G hG identicalParameter) (coupledGround_completed G hG c) rfl
  choose E hm hp hg using he
  refine ⟨E,fun c ↦ ⟨hm c,hp c,hg c⟩,?_⟩
  intro δ hδ
  have ht := tendstoInMeasure_iff_measureReal_norm.mp
    (native_bounded_observation_limit G hG) δ hδ
  apply squeeze_zero (fun _ ↦ measureReal_nonneg) (fun c ↦ ?_) ht
  refine measureReal_mono ?_ (measure_ne_top _ _)
  intro ω hω
  have hgood := hg c ω hω.1
  have h₀ := bounded_observation_eq (coupledGround G identicalParameter)
    (coupledGround_completed G hG identicalParameter) ω hgood.1
    (fun t ht d ↦ (hgood.2.2 t ht d).1)
  have h₁ := bounded_observation_eq (coupledGround G c)
    (coupledGround_completed G hG c) ω hgood.2.1
    (fun t ht d ↦ (hgood.2.2 t ht d).2)
  change δ ≤ ‖boundedNativeObservation (coupledGround G c)
    (coupledGround_completed G hG c) ω -
      boundedNativeObservation (coupledGround G identicalParameter)
        (coupledGround_completed G hG identicalParameter) ω‖
  simpa only [h₀,h₁] using hω.2

end
end MindFormal.CompanionNativeSupport.ReleaseDeadline
