import MindFormal.Example.A617Judgment.FiveRead
import MindFormal.Example.A617Judgment.FiveNumerics
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

/-! The evaluated all-moving J15 certificate on the constructed original
native experiment. F1 supplies the single event, rather than an event premise. -/
namespace MindFormal.A617Judgment.FiveContent
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld ItoFiltration
open scoped NNReal BigOperators ENNReal
attribute [local instance] Classical.propDecidable

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : Noise → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  {r : Native hB}

def Certificate (L : r.Regulator) (ω : Ω) : Prop :=
  ((1 / 2:ℝ≥0) : WithTop ℝ≥0) < (parameters L).stop ω ∧
    (∀ t ≤ (1 / 2:ℝ≥0), InCorridorBox 0 (parameters L).X (parameters L).Xr
      (parameters L).W (parameters L).v ((actual L).path () t ω)) ∧
    (∀ t ∈ Icc 0 (1 / 2:ℝ), ∀ i,
      |GivenCompleteHistory.likelihood (actual L) () 1 t.toNNReal ω i -
        (comparison L).reference i t| ≤ (comparison L).errorBound i t) ∧
    (∀ k ≤ 2, ((actual L).records (1 / 2) ω () false).val.val k =
      ((k:ℝ) / 4, Sum.inl 4)) ∧
    (∀ k ≤ 2, ∃ i, ((actual L).records (1 / 2) ω () true).val.val k =
      ((k:ℝ) / 5, Sum.inl i)) ∧
    (∀ t : ℝ≥0, (t:ℝ) ∈ Ioo 0 (1 / 4) → (actual L).input t ω () = inputVector 1) ∧
    (∀ t : ℝ≥0, (t:ℝ) ∈ Ioo (1 / 4) (1 / 2) → (actual L).input t ω () = inputVector 2) ∧
    389089 / 1000000 <
      GivenCompleteHistory.likelihood (actual L) () 1 (1 / 2) ω 0 -
      GivenCompleteHistory.likelihood (actual L) () 1 (1 / 2) ω 1

theorem finite_certificate (L : r.Regulator) : ∃ good : Set Ω,
    MeasurableSet good ∧ 1-80*Real.exp (-100:ℝ) ≤ μ.real good ∧
      ∀ ω ∈ good, Certificate L ω := by
  obtain ⟨good,hm,_,hp,hg⟩ := (template L).likelihood_event 1 (by norm_num)
  refine ⟨good,hm,?_,?_⟩
  · change 1-(noise L).failure ≤ μ.real good at hp
    linarith [failure_bound L]
  · intro ω hω
    obtain ⟨he,hbox,hr⟩ := hg ω hω
    have hread : ∀ t ∈ Icc 0 (1 / 2:ℝ), ∀ i,
        |GivenCompleteHistory.likelihood (actual L) () 1 t.toNNReal ω i -
          (comparison L).reference i t| ≤ (comparison L).errorBound i t := by
      intro t ht i
      simpa only [template,actual,div_one] using hr t ht i
    refine ⟨he,hbox,hread,actual_act_calendar L ω,actual_focus_calendar L ω,
      actual_input_first L ω,actual_input_second L ω,?_⟩
    have h0 := hread (1 / 2) ⟨by norm_num,le_rfl⟩ 0
    have h1 := hread (1 / 2) ⟨by norm_num,le_rfl⟩ 1
    have hc : 418857 / 1000000 <
        (comparison L).reference 0 (1 / 2) - (comparison L).reference 1 (1 / 2) := by
      rw [reference_contrast]
      exact reference_numeric
    norm_num only [Real.toNNReal_div, Real.toNNReal_one, Real.toNNReal_ofNat] at h0 h1
    linarith [(abs_le.mp h0).1,(abs_le.mp h1).2,read_error L 0,read_error L 1]

/-- All primitive data are instantiated before the source's existence claim.
The only ground assumptions are the original usual Brownian filtration. -/
theorem exists_certificate [ℱ.IsRightContinuous]
    (hnull : ∀ s : Set Ω, μ s = 0 → MeasurableSet[ℱ 0] s) :
    ∃ r : Native hB, ∃ L : r.Regulator, ∃ good : Set Ω,
      MeasurableSet good ∧ 1-80*Real.exp (-100:ℝ) ≤ μ.real good ∧
        ∀ ω ∈ good, Certificate L ω := by
  obtain ⟨r⟩ := PrimitiveGroup.exists_native_continuation primitive hB hnull
  obtain ⟨L⟩ := r.exists_regulator hnull
  exact ⟨r,L,finite_certificate L⟩

end
end MindFormal.A617Judgment.FiveContent
