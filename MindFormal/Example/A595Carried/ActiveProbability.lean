import MindFormal.Example.A595Carried.ActiveNoise

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A595Carried.Active
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal
attribute [local instance] Classical.decEq Classical.propDecidable

def failure : ℝ := 36*Real.exp (-50)

variable {Ω : Type*} [MeasurableSpace Ω] (B : EquationGround Ω Coord)
  (hB : CompletedEquationGround B)

/-- The event and its original-source price are constructed for each
threshold; the event may depend on that threshold. No independence of the
native act, its causal feedback and this certificate is assumed. -/
theorem certified_native_band (ω : ℝ) :
    ∃ good : Set Ω,MeasurableSet good ∧ 1-failure≤B.μ.real good ∧
      ∀ z∈good,
        (ω≤referenceScore horizon-scoreError →
          z∈actEvent B hB (show 0<noise by norm_num [noise]) ω) ∧
        (z∈actEvent B hB (show 0<noise by norm_num [noise]) ω →
          ω≤referenceScore horizon+scoreError) := by
  let := B.probability
  let hn : 0<noise := by norm_num [noise]
  let E := experiment B hB noise ω hn
  have hp : B.μ.real (bad B hB hn ω) ≤ failure := by
    have h := noise_price B hB hn ω
    norm_num [noise,allowance,horizon,failure] at h ⊢
    exact h
  have hr : ∀ᵐ z ∂B.μ,z∉bad B hB hn ω →
      (ω≤referenceScore horizon-scoreError → z∈actEvent B hB hn ω) ∧
      (z∈actEvent B hB hn ω → ω≤referenceScore horizon+scoreError) := by
    filter_upwards [noise_window B hB hn ω,physicalBrownian_good_ae E.own.data.toPhysicalNoiseData]
      with z hw hz hb
    exact native_endpoint_band B hB hn ω z hz (hw hb)
  obtain ⟨good,hm,hp,hg⟩ := Page.certified_event B.μ (bad B hB hn ω) univ
    (fun z ↦ (ω≤referenceScore horizon-scoreError → z∈actEvent B hB hn ω) ∧
      (z∈actEvent B hB hn ω → ω≤referenceScore horizon+scoreError))
    (ε:=0) hp (by simp) (by
      filter_upwards [hr] with z hz hb _
      exact hz hb)
  exact ⟨good,hm,by simpa using hp,hg⟩

def probability (ω : ℝ) : ℝ :=
  B.μ.real (actEvent B hB (show 0<noise by norm_num [noise]) ω)

theorem probability_bounds (ω : ℝ) : 0≤probability B hB ω ∧ probability B hB ω≤1 := by
  let := B.probability
  exact ⟨measureReal_nonneg,measureReal_le_one⟩

theorem probability_band (ω : ℝ) :
    (if ω≤referenceScore horizon-scoreError then (1:ℝ) else 0)-failure≤probability B hB ω ∧
      probability B hB ω≤(if ω≤referenceScore horizon+scoreError then (1:ℝ) else 0)+failure := by
  let := B.probability
  obtain ⟨good,hm,hp,hg⟩ := certified_native_band B hB ω
  have hf : 0≤failure := by unfold failure; positivity
  constructor
  · split_ifs with hbar
    · exact hp.trans (measureReal_mono (fun z hz ↦ (hg z hz).1 hbar))
    · linarith [(probability_bounds B hB ω).1]
  · split_ifs with hbar
    · linarith [(probability_bounds B hB ω).2]
    · have hs : good⊆(actEvent B hB (show 0<noise by norm_num [noise]) ω)ᶜ := by
        intro z hz ha
        exact hbar ((hg z hz).2 ha)
      have hc := measureReal_mono (μ:=B.μ) hs
      have he := probReal_add_probReal_compl (μ:=B.μ)
        (actEvent_measurable B hB (show 0<noise by norm_num [noise]) ω)
      change probability B hB ω+_ =1 at he
      linarith

end
end MindFormal.A595Carried.Active
