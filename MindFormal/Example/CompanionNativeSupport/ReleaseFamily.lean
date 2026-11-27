import MindFormal.Example.CompanionNativeSupport.ReleaseHalf
set_option linter.style.header false

namespace MindFormal.CompanionNativeSupport.ReleaseDeadline
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
attribute [local instance] Classical.propDecidable

variable {Ω : Type*} [MeasurableSpace Ω]

/-- One good-event family simultaneously supports the original state/time
limit, the exact half-event reads in both races and the unconditional error
allowance. Every event retains the complete original 108-path innovation bill. -/
theorem native_reference_family (G : EquationGround Ω (Bool × Coord))
    (hG : CompletedEquationGround G) :
    ∃ E : CouplingParameter → Set Ω,
      (∀ c, MeasurableSet (E c) ∧ G.μ.real (E c)ᶜ ≤ 567/10^6 ∧
        ∀ ω ∈ E c, PairedGood G hG c ω) ∧
      (∀ c, -1 < c.val ∧ c.val < 1 → ∀ race,
        let D := {ω | referenceDisagreement
          ((experiment (coupledGround G identicalParameter)
            (coupledGround_completed G hG identicalParameter)).supportHistory ω)
          ((experiment (coupledGround G c)
            (coupledGround_completed G hG c)).supportHistory ω) race}
        G.μ.real (D ∩ E c) = G.μ.real (E c)/2 ∧
          |G.μ.real D-1/2| ≤ G.μ.real (E c)ᶜ/2) ∧
      ∀ δ : ℝ, 0 < δ → Tendsto
        (fun c ↦ G.μ.real {ω | ω ∈ E c ∧ δ ≤
          ‖nativeObservation (coupledGround G c) (coupledGround_completed G hG c) ω -
            nativeObservation (coupledGround G identicalParameter)
              (coupledGround_completed G hG identicalParameter) ω‖})
        (𝓝 identicalParameter) (𝓝 0) := by
  let := G.probability
  have hx (c : CouplingParameter) : ∃ E : Set Ω,
      MeasurableSet E ∧ G.μ.real Eᶜ ≤ 567/10^6 ∧
      (∀ ω ∈ E, PairedGood G hG c ω) ∧
      (-1 < c.val ∧ c.val < 1 → ∀ race, G.μ.real {ω | ω ∈ E ∧ referenceDisagreement
        ((experiment (coupledGround G identicalParameter)
          (coupledGround_completed G hG identicalParameter)).supportHistory ω)
        ((experiment (coupledGround G c)
          (coupledGround_completed G hG c)).supportHistory ω) race} = G.μ.real E/2) := by
    by_cases hc : -1 < c.val ∧ c.val < 1
    · obtain ⟨E,hm,hp,hg,hh⟩ := native_reference_half G hG c hc
      exact ⟨E,hm,hp,hg,fun _ ↦ hh⟩
    · obtain ⟨E,hm,hp,hg⟩ := native_pair_escape
        (coupledGround G identicalParameter) (coupledGround G c)
        (coupledGround_completed G hG identicalParameter) (coupledGround_completed G hG c) rfl
      exact ⟨E,hm,hp,hg,fun h ↦ (hc h).elim⟩
  choose E hm hp hg hh using hx
  refine ⟨E,fun c ↦ ⟨hm c,hp c,hg c⟩,?_,?_⟩
  · intro c hc race
    dsimp only
    let D := {ω | referenceDisagreement
      ((experiment (coupledGround G identicalParameter)
        (coupledGround_completed G hG identicalParameter)).supportHistory ω)
      ((experiment (coupledGround G c)
        (coupledGround_completed G hG c)).supportHistory ω) race}
    have hhalf : G.μ.real (D ∩ E c) = G.μ.real (E c)/2 := by
      convert hh c hc race using 1
      congr 1
      ext ω
      exact and_comm
    exact ⟨hhalf,half_event_total_error D (E c) (hm c) hhalf⟩
  · intro δ hδ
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
