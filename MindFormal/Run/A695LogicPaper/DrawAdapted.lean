import MindFormal.Run.RestartedExcursion

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.A695LogicPaper.PrivatePaper
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter
open scoped NNReal symmDiff
attribute [local instance] Classical.decEq Classical.propDecidable

variable {Ω J T Λ : Type*} [MeasurableSpace Ω]
  [Fintype J] [Fintype T] [Fintype Λ] {N n : ℕ}

theorem filtration_measurable_of_ae (E : StateExperiment Ω N n T Λ J)
    (t : ℝ≥0) {A B : Set Ω} (hA : MeasurableSet[E.ground.filtration t] A)
    (he : A=ᵐ[E.ground.μ] B) : MeasurableSet[E.ground.filtration t] B := by
  have hn := E.completed (A ∆ B) (measure_symmDiff_eq_zero_iff.mpr he)
  have ht := E.ground.filtration.mono (show (0 : ℝ≥0) ≤ t from bot_le) _ hn
  simpa only [symmDiff_symmDiff_cancel_left] using hA.symmDiff ht

/-- Exact own-driver excursions are known at their endpoint even with
state-dependent Draw loadings. Countable observations of the adapted own
driver suffice; no independence or constant-noise identity is used. -/
theorem own_excursion_at_known (E : StateExperiment Ω N n T Λ J)
    {D : Type*} [Countable D]
    (rows : D → CoordinateIndex (Fin N) n T Λ) (b : D → ℝ) (a h : ℝ≥0) :
    MeasurableSet[E.ground.filtration (a+h)]
      (E.ownExcursion rows b (fun _ ↦ a) h) := by
  let coeff (d : D) (c : CoordinateIndex (Fin N) n T Λ) : ℝ :=
    if c=rows d then 1 else 0
  let future := fun ω c t ↦ E.ownPath (a+min t h) ω c-E.ownPath a ω c
  have hm : Measurable[E.ground.filtration (a+h)] future := by
    have hown := E.ownDriver.adapted
    have hmono : ∀ {s t : ℝ≥0},s ≤ t → E.ground.filtration s ≤ E.ground.filtration t :=
      E.ground.filtration.mono
    let : MeasurableSpace Ω := E.ground.filtration (a+h)
    refine Measurable.of_eval fun c ↦ Measurable.of_eval fun t ↦ ?_
    exact ((hown c (a+min t h)).measurable.mono
      (hmono (add_le_add le_rfl (min_le_right t h))) le_rfl).sub
      ((hown c a).measurable.mono
        (hmono (le_add_right le_rfl)) le_rfl)
  have hs := (RestartedExcursion.sampled_measurable coeff b h).preimage hm
  apply filtration_measurable_of_ae E (a+h) hs
  filter_upwards [E.ownDriver.continuous] with ω hc
  apply propext
  have hcont : ∀ c,Continuous (future ω c) := by
    intro c
    exact (((continuous_apply c).comp hc).comp
      (continuous_const.add (continuous_id.min continuous_const))).sub continuous_const
  rw [mem_preimage,RestartedExcursion.sampled_iff coeff b h _ hcont]
  change (∃ d,∃ t ≤ h,b d ≤ |∑ c,coeff d c*future ω c t|) ↔
    ∃ d,∃ t ≤ h,b d ≤ |E.ownPath (a+t) ω (rows d)-E.ownPath a ω (rows d)|
  apply exists_congr
  intro d
  apply exists_congr
  intro t
  apply and_congr_right
  intro ht
  have hsum : (∑ c,coeff d c*future ω c t)=future ω (rows d) t := by
    rw [Finset.sum_eq_single (rows d)]
    · simp only [coeff,ite_true,one_mul]
    · intro c _ hc
      simp only [coeff,hc,ite_false,zero_mul]
    · intro hn
      exact (hn (Finset.mem_univ _)).elim
  rw [hsum]
  simp only [future,min_eq_left ht]

end
end MindFormal.A695LogicPaper.PrivatePaper
