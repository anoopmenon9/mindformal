import MindFormal.Example.A695LearningValue.PriceProtectedLabel

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695LearningValue.Price
noncomputable section
open Set MeasureTheory PriceStatistics
open scoped NNReal
attribute [local instance] Classical.decEq Classical.propDecidable
variable {Ω : Type*} [mΩ : MeasurableSpace Ω]

def protectedD (Q : Protection) {noise : ℝ} (hn : 0 < noise)
    (G : EquationGround Ω Sources) (hG : CompletedEquationGround G) (ω : Ω) : ℝ :=
  distinction (protectedLaw 0 Q hn G hG ω) (protectedLaw 1 Q hn G hG ω)
def protectedX (Q : Protection) {noise : ℝ} (hn : 0 < noise)
    (G : EquationGround Ω Sources) (hG : CompletedEquationGround G) (ω : Ω) : ℝ :=
  excess (protectedLaw 0 Q hn G hG ω) (protectedLaw 1 Q hn G hG ω)

/-- An acquired positive native bank, unchanged actual training and pulse,
and a positive subsequent price display preserve both distinct fine labels
with their finite conditional error bounds. Products are formed at the
shared training information before averaging; exact noisy equality is
neither assumed nor asserted. -/
theorem protected_outcomes (G : EquationGround Ω Sources) (hG : CompletedEquationGround G)
    {ε : ℝ} (he : 0 < ε) (he1 : ε ≤ 1 / 2) :
    ∃ Q : Protection, ∃ noise : ℝ, ∃ hn : 0 < noise,
      ∃ dose seed, 0 ≤ dose ∧ MeasurableSet seed ∧ MeasurableSet[G.filtration 8] seed ∧
        0 < G.μ seed ∧ ‖rows false dose-limitingRow false‖ < Q.P.d/2 ∧
        (∀ ω ∈ seed, Prepared false false Q.P hn G hG ω) ∧
        (∀ ω ∈ seed, ∀ view t, t ∈ Icc 0 (8+pulseLength) →
          (protectedGlobal view Q.ρ_positive.le Q.ρ_small Q.P hn G hG ω).state t=
            (nativeGlobal false false view Q.P.s_positive hn G hG ω).state t) ∧
        (∀ᵐ ω ∂G.μ, ω ∈ seed → ∀ view : Fin 2,
          1-ε ≤ (observedLaw false false view Q.P hn G hG ω).mass
              (labelCode (winner false false view)) ∧
            1-ε ≤ (protectedLaw view Q hn G hG ω).mass
              (labelCode (winner false false view))) ∧
        bounds True ε (average G.μ seed (D false false Q.P hn G hG))
          (average G.μ seed (X false false Q.P hn G hG)) ∧
        bounds True ε (average G.μ seed (protectedD Q hn G hG))
          (average G.μ seed (protectedX Q hn G hG)) := by
  let := G.probability
  obtain ⟨Q⟩ := protection_exists
  obtain ⟨noise,hn,hchance⟩ := futureTube_small G Q.P he
  obtain ⟨dose,seed,hdose,hm,hpast,hpos,hrows,hprep⟩ := paid_seed false false Q.P hn G hG
  have hb (view : Fin 2) : ∀ᵐ ω ∂G.μ, ω ∈ seed →
      1-ε ≤ (observedLaw false false view Q.P hn G hG ω).mass
        (labelCode (winner false false view)) := by
    have hr := ConditionalLabels.raw_lower_on_seed (μ := G.μ) (G.filtration 8)
      (G.filtration.le _) _ (observedLabel_measurable false false view Q.P hn G hG)
      (labelCode (winner false false view)) seed hpast (1-ε) (by
        intro A hA hAs
        apply (hchance noise hn le_rfl A hA).trans
        apply measureReal_mono
        · intro ω hω
          have hp := hprep ω (hAs hω.1) view
          exact ⟨hω.1,native_read_success false false view Q.P hn G hG ω hp.1 hp.2.1
            (future_driver_bound false false view Q.P hn G hG ω hp.1 hω.2)⟩
        · exact measure_ne_top _ _)
    filter_upwards [hr,observedLaw_mass false false view Q.P hn G hG] with ω hr hl hs
    rw [hl]
    exact hr hs
  have hp (view : Fin 2) : ∀ᵐ ω ∂G.μ, ω ∈ seed →
      1-ε ≤ (protectedLaw view Q hn G hG ω).mass (labelCode (winner false false view)) := by
    have hr := ConditionalLabels.raw_lower_on_seed (μ := G.μ) (G.filtration 8)
      (G.filtration.le _) _ (protectedLabel_measurable view Q hn G hG)
      (labelCode (winner false false view)) seed hpast (1-ε) (by
        intro A hA hAs
        apply (hchance noise hn le_rfl A hA).trans
        apply measureReal_mono
        · intro ω hω
          have hp := hprep ω (hAs hω.1) view
          exact ⟨hω.1,protected_success view Q hn G hG ω hp.1 hp.2.1
            (future_driver_bound false false view Q.P hn G hG ω hp.1 hω.2)⟩
        · exact measure_ne_top _ _)
    have hl := ConditionalLabels.law_eq_raw (μ := G.μ) (G.filtration 8)
      (G.filtration.le _) _ (protectedLabel_measurable view Q hn G hG) (Fin.last 3)
    filter_upwards [hr,hl] with ω hr hl hs
    rw [show (protectedLaw view Q hn G hG ω).mass
      (labelCode (winner false false view))=_ from hl _]
    exact hr hs
  have hall : ∀ᵐ ω ∂G.μ, ω ∈ seed → ∀ view : Fin 2,
      1-ε ≤ (observedLaw false false view Q.P hn G hG ω).mass
          (labelCode (winner false false view)) ∧
        1-ε ≤ (protectedLaw view Q hn G hG ω).mass (labelCode (winner false false view)) := by
    filter_upwards [ae_all_iff.mpr hb,ae_all_iff.mpr hp] with ω hb hp hs view
    exact ⟨hb view hs,hp view hs⟩
  have hmb (view : Fin 2) (i : Fin 4) :
      Measurable (fun ω ↦ (observedLaw false false view Q.P hn G hG ω).mass i) :=
    ConditionalLabels.law_mass_measurable _ (G.filtration.le _) _ _ i
  have hmp (view : Fin 2) (i : Fin 4) :
      Measurable (fun ω ↦ (protectedLaw view Q hn G hG ω).mass i) :=
    ConditionalLabels.law_mass_measurable _ (G.filtration.le _) _ _ i
  have hbb : ∀ᵐ ω ∂G.μ, ω ∈ seed →
      1-2*ε ≤ D false false Q.P hn G hG ω ∧
        (1-2*ε)^2 ≤ X false false Q.P hn G hG ω := by
    filter_upwards [hall] with ω hh hs
    exact label_bounds false false _ _ he.le he1 (hh hs 0).1 (hh hs 1).1
  have hpb : ∀ᵐ ω ∂G.μ, ω ∈ seed →
      1-2*ε ≤ protectedD Q hn G hG ω ∧ (1-2*ε)^2 ≤ protectedX Q hn G hG ω := by
    filter_upwards [hall] with ω hh hs
    exact label_bounds false false _ _ he.le he1 (hh hs 0).2 (hh hs 1).2
  refine ⟨Q,noise,hn,dose,seed,hdose,hm,hpast,hpos,hrows,hprep,?_,hall,?_,?_⟩
  · intro ω hs view t ht
    exact (protected_prefix view Q.ρ_positive.le Q.ρ_small Q.P hn G hG ω (hprep ω hs view).1).2
      t ht
  · exact ⟨average_lower hm hpos (distinction_integrable _ _ (hmb 0) (hmb 1))
        (hbb.mono fun _ hh hs ↦ (hh hs).1),
      average_lower hm hpos (excess_integrable _ _ (hmb 0) (hmb 1))
        (hbb.mono fun _ hh hs ↦ (hh hs).2)⟩
  · exact ⟨average_lower hm hpos (distinction_integrable _ _ (hmp 0) (hmp 1))
        (hpb.mono fun _ hh hs ↦ (hh hs).1),
      average_lower hm hpos (excess_integrable _ _ (hmp 0) (hmp 1))
        (hpb.mono fun _ hh hs ↦ (hh hs).2)⟩

end
end MindFormal.A695LearningValue.Price
