import MindFormal.Example.A695LearningValue.PricePaidSeed

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695LearningValue.Price
noncomputable section
open Set MeasureTheory
open scoped NNReal
attribute [local instance] Classical.decEq Classical.propDecidable

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]

def Prepared (information priced : Bool) (P : ReadBudget information)
    {noise : ℝ} (hn : 0 < noise) (G : EquationGround Ω Sources)
    (hG : CompletedEquationGround G) (ω : Ω) : Prop :=
  ∀ view : Fin 2,
    (nativeExperiment information priced view
      P.s_positive hn G hG).data.toPhysicalNoiseData.Good ω ∧
    ‖(nativeGlobal information priced view P.s_positive hn G hG ω).state 8-
      pulseState information priced view (fun _ ↦ P.v) (trainingTrace priced) 0‖ ≤ P.d ∧
    (∀ b, 0 < mindValue
      ((nativeGlobal information priced view P.s_positive hn G hG ω).state 8) hub b ()) ∧
    (nativeGlobal information priced view P.s_positive hn G hG ω).state 8=
      (nativeGlobal information priced 0 P.s_positive hn G hG ω).state 8

/-- Positive native preparation is paid once per world. At its shared
training information, every intended diagnostic label has conditional
chance at least 1-epsilon. The same original future sources supply both
marginals; independence is introduced only in the declared product read. -/
theorem conditional_read (information : Bool) (P : ReadBudget information)
    (G : EquationGround Ω Sources) (hG : CompletedEquationGround G)
    {ε : ℝ} (he : 0 < ε) :
    ∃ noise : ℝ, ∃ hn : 0 < noise, ∀ priced : Bool,
      ∃ (dose : ℝ) (seed : Set Ω), 0 ≤ dose ∧ MeasurableSet seed ∧
        MeasurableSet[G.filtration 8] seed ∧ 0 < G.μ seed ∧
        ‖rows priced dose-limitingRow priced‖ < P.d/2 ∧
        (∀ ω ∈ seed, Prepared information priced P hn G hG ω) ∧
        ∀ᵐ ω ∂G.μ, ω ∈ seed → ∀ view : Fin 2,
          1-ε ≤ (observedLaw information priced view P hn G hG ω).mass
            (labelCode (winner information priced view)) := by
  let := G.probability
  obtain ⟨noise,hn,hchance⟩ := futureTube_small G P he
  refine ⟨noise,hn,?_⟩
  intro priced
  obtain ⟨dose,seed,hdose,hm,hpast,hpos,hrows,hprep⟩ := paid_seed information priced P hn G hG
  refine ⟨dose,seed,hdose,hm,hpast,hpos,hrows,hprep,?_⟩
  have hraw (view : Fin 2) : ∀ᵐ ω ∂G.μ, ω ∈ seed →
      1-ε ≤ ConditionalLabels.raw (μ := G.μ) (G.filtration 8)
        (observedLabel information priced view P hn G hG)
        (labelCode (winner information priced view)) ω := by
    apply ConditionalLabels.raw_lower_on_seed _ (G.filtration.le _)
      _ (observedLabel_measurable information priced view P hn G hG) _ seed hpast (1-ε)
    intro A hA hAs
    apply (hchance noise hn le_rfl A hA).trans
    apply measureReal_mono
    · intro ω hω
      refine ⟨hω.1,?_⟩
      have hp := hprep ω (hAs hω.1) view
      exact native_read_success information priced view P hn G hG ω hp.1 hp.2.1
        (future_driver_bound information priced view P hn G hG ω hp.1 hω.2)
    · exact measure_ne_top _ _
  have hrawall := ae_all_iff.mpr hraw
  have hlawall := ae_all_iff.mpr (fun view : Fin 2 ↦
    observedLaw_mass information priced view P hn G hG)
  filter_upwards [hrawall,hlawall] with ω hω hl hseed view
  rw [hl view]
  exact hω view hseed

end
end MindFormal.A695LearningValue.Price
