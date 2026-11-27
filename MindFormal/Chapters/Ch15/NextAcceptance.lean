import MindFormal.Chapters.Ch15.Transactions
set_option linter.style.header false

namespace MindFormal.Transactions
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped NNReal
variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]

/-- TX1.1's next-acceptance identity is the tower property on the same
actual process. The next context retains the entering information (`retains`);
it can be the complete history. Both kernels are computed conditional
distributions, never supplied transitions or an asserted reduced Markov state.
Take f to be the indicator of the declared ACCEPT mark. The general integrable
test also retains price and timing reads. -/
theorem next_acceptance_own {X : Type*} [MeasurableSpace X]
    [StandardBorelSpace X] [Nonempty X]
    (E : StateExperiment Ω N n T Λ J) (enter next : Ω → X)
    (he : Measurable enter) (hn : Measurable next)
    (retains : MeasurableSpace.comap enter inferInstance ≤ MeasurableSpace.comap next inferInstance)
    (H H' : ℝ≥0) (k l : ℕ) (f : ActionSlot (Fin N) → ℝ)
    (hf : StronglyMeasurable f)
    (hi : Integrable (fun ω ↦ f (E.supportRecord H' false l ω)) E.ground.μ) :
    let : IsProbabilityMeasure E.ground.μ := E.ground.probability
    E.ground.μ[fun ω ↦ f (E.supportRecord H' false l ω) |
      MeasurableSpace.comap enter inferInstance] =ᵐ[E.ground.μ]
      fun ω ↦ ∫ r, (∫ a, f a ∂encounterKernel E.ground.μ next
        (E.supportRecord H' false l) r.1) ∂encounterKernel E.ground.μ enter
          (record E next H k) (enter ω) := by
  let : IsProbabilityMeasure E.ground.μ := E.ground.probability
  let A : X → ℝ := fun x ↦ ∫ a, f a ∂encounterKernel E.ground.μ next
    (E.supportRecord H' false l) x
  have hA : StronglyMeasurable A := hf.integral_kernel
  have hnext := encounter_conditional_read E.ground.μ next
    (E.supportRecord H' false l) hn (E.support_record_measurable H' false l) f hf hi
  have hAi : Integrable (fun ω ↦ A (next ω)) E.ground.μ := integrable_condExp.congr hnext
  have houter := marked_transition_own_floor_corner E enter next he hn H k
    (fun r ↦ A r.1) (hA.comp_measurable measurable_fst) hAi
  have htower := condExp_condExp_of_le (μ := E.ground.μ)
    (f := fun ω ↦ f (E.supportRecord H' false l ω)) retains hn.comap_le
  exact htower.symm.trans ((condExp_congr_ae hnext).trans houter)

/-- TX1.1 specialized to the actual ACCEPT mark. Its indicator is proved
measurable and integrable; the inner read is the next-context conditional
acceptance probability itself. No integrability premise is left to a caller. -/
theorem next_acceptance_probability_own {X : Type*} [MeasurableSpace X]
    [StandardBorelSpace X] [Nonempty X]
    (E : StateExperiment Ω N n T Λ J) (enter next : Ω → X)
    (he : Measurable enter) (hn : Measurable next)
    (retains : MeasurableSpace.comap enter inferInstance ≤ MeasurableSpace.comap next inferInstance)
    (H H' : ℝ≥0) (k l : ℕ) (accept : Fin N) :
    let : IsProbabilityMeasure E.ground.μ := E.ground.probability
    let A : Set (ActionSlot (Fin N)) := {a | a.2 = Sum.inl accept}
    E.ground.μ[fun ω ↦ A.indicator (fun _ ↦ (1 : ℝ)) (E.supportRecord H' false l ω) |
      MeasurableSpace.comap enter inferInstance] =ᵐ[E.ground.μ]
      fun ω ↦ ∫ r, (encounterKernel E.ground.μ next
        (E.supportRecord H' false l) r.1).real A ∂encounterKernel E.ground.μ enter
          (record E next H k) (enter ω) := by
  let : IsProbabilityMeasure E.ground.μ := E.ground.probability
  let A : Set (ActionSlot (Fin N)) := {a | a.2 = Sum.inl accept}
  have hA : MeasurableSet A := measurable_snd (measurableSet_singleton _)
  have hf : StronglyMeasurable (A.indicator (fun _ ↦ (1 : ℝ))) :=
    stronglyMeasurable_const.indicator hA
  have hi : Integrable (fun ω ↦ A.indicator (fun _ ↦ (1 : ℝ))
      (E.supportRecord H' false l ω)) E.ground.μ := by
    change Integrable ((E.supportRecord H' false l ⁻¹' A).indicator
      (fun _ : Ω ↦ (1 : ℝ))) E.ground.μ
    exact (integrable_const (1 : ℝ)).indicator
      (hA.preimage (E.support_record_measurable H' false l))
  have h := next_acceptance_own E enter next he hn retains H H' k l _ hf hi
  have hp (x : X) : (∫ a, A.indicator (fun _ ↦ (1 : ℝ)) a ∂encounterKernel
      E.ground.μ next (E.supportRecord H' false l) x) =
      (encounterKernel E.ground.μ next (E.supportRecord H' false l) x).real A := by
    simpa only [smul_eq_mul,mul_one] using
      (integral_indicator_const (μ := encounterKernel E.ground.μ next
        (E.supportRecord H' false l) x) (1 : ℝ) hA)
  simp_rw [hp] at h
  exact h

end
end MindFormal.Transactions
