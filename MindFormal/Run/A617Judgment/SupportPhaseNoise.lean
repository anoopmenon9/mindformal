import MindFormal.Run.StoppedOwnAllowance
set_option linter.style.header false

namespace MindFormal.A617Judgment
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter
open scoped NNReal BigOperators
open MathFin.ItoIntegralL2 (timeMeasure)
variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
    [Fintype T] [Fintype Λ] [Fintype J]

/-- A deterministic phase of the same original run has its own duration
price. Its loading is evaluated on the actual received input and state. -/
theorem native_phase_noise (E : StateExperiment Ω N n T Λ J)
    (a h : ℝ≥0) (hh : 0 < h) (hah : a + h ≤ E.horizon)
    (b Γ : CoordinateIndex (Fin N) n T Λ → ℝ) (hb : ∀ c, 0 < b c)
    (hload : ∀ ω, E.own.data.toPhysicalNoiseData.Good ω →
      ∀ s ∈ Ioc a (a + h), ∀ c, ∑ j, (E.ownLoading ω s c j) ^ 2 ≤ (Γ c) ^ 2) :
    ∃ A : Set Ω,MeasurableSet A ∧
      1-(∑ c,StateExperiment.conditionalRowPrice (b c) (Γ c) h) ≤ E.ground.μ.real A ∧
      ∀ ω ∈ A,E.own.data.toPhysicalNoiseData.Good ω ∧
        ∀ t ∈ Icc a (a+h),∀ c,
          |(E.supportHistory ω).driver t c-(E.supportHistory ω).driver a c| ≤ b c := by
  have hτ := isStoppingTime_const E.ground.filtration a
  have hσ := isStoppingTime_const E.ground.filtration E.horizon
  obtain ⟨A,hA,_,hμ,hgood⟩ := E.stoppedOwnAllowance_event id hτ hσ h hh
    (A:=univ) MeasurableSet.univ b Γ hb
  have := E.ground.probability
  simp only [probReal_univ,mul_one] at hμ
  refine ⟨A,hA,hμ,?_⟩
  intro ω hω
  obtain ⟨hg,hn⟩ := hgood ω hω
  refine ⟨hg,?_⟩
  intro t ht c
  have hl : ∀ᵐ s : ℝ≥0 ∂timeMeasure.restrict (Ioc 0 E.horizon),
      (a : WithTop ℝ≥0) < s ∧ (s : WithTop ℝ≥0) ≤ a+h ∧
        (s : WithTop ℝ≥0) ≤ E.horizon →
          ∑ j,(E.ownLoading ω s c j)^2 ≤ (Γ c)^2 :=
    Eventually.of_forall fun s hs ↦ hload ω hg s
      ⟨by exact_mod_cast hs.1,by exact_mod_cast hs.2.1⟩ c
  have htH : t ≤ E.horizon := ht.2.trans hah
  have haH : a ≤ E.horizon := (le_add_of_nonneg_right h.coe_nonneg).trans hah
  have hn' := hn c hl t htH
  rw [stoppedProcess_eq_of_le (τ:=fun _ : Ω ↦ (a : WithTop ℝ≥0)+(h : WithTop ℝ≥0))
      (by exact_mod_cast ht.2),
    stoppedProcess_eq_of_ge (τ:=fun _ : Ω ↦ (a : WithTop ℝ≥0))
      (by exact_mod_cast ht.1)] at hn'
  change |stoppedProcess (fun t ω ↦ E.ownPath t ω c)
      (fun _ : Ω ↦ (E.horizon : WithTop ℝ≥0)) t ω-
    stoppedProcess (fun t ω ↦ E.ownPath t ω c)
      (fun _ : Ω ↦ (E.horizon : WithTop ℝ≥0)) a ω| < b c at hn'
  rw [stoppedProcess_eq_of_le (by exact_mod_cast htH),
    stoppedProcess_eq_of_le (by exact_mod_cast haH),
    ← E.own_driver_eq hg,← E.own_driver_eq hg] at hn'
  exact hn'.le

end
end MindFormal.A617Judgment
