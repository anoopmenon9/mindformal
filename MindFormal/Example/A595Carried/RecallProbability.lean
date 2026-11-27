import MindFormal.Example.A595Carried.RecallPool
import MindFormal.Example.PageRoleNoise
import MindFormal.Tools.A595Carried.ShortExponential
import MindFormal.Tools.ContinuousLevelHit

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A595Carried.Recall
noncomputable section
open Set MeasureTheory ProbabilityTheory
open PageFamily
open scoped NNReal

variable {Ω : Type*} [MeasurableSpace Ω] (B : EquationGround Ω (Coord 3))
  (hB : CompletedEquationGround B) (high : Bool)

def recallEvent : Set Ω := {ω | ∃ t : ℝ≥0,t ≤ horizon ∧
  parameters.awareness ≤ mindActivity (((experiment B hB high).supportHistory ω).state t) 1}

theorem recall_measurable : MeasurableSet (recallEvent B hB high) := by
  let E := experiment B hB high
  let x := fun t ω ↦ mindActivity ((E.supportHistory ω).path t).val 1
  have ha : StronglyAdapted B.filtration x := by
    intro t
    exact ((measurable_pi_apply (.inr (.inl 1))).comp
      ((physicalBrownian_adapted_stopping E.own.data.toPhysicalNoiseData).1 t).subtype_val).stronglyMeasurable
  have hc (ω) : Continuous fun t ↦ x t ω := by
    exact (continuous_apply _).comp (E.supportHistory ω).path.continuous.subtype_val
  have hm := (isStoppingTime_levelHit ha hc parameters.awareness).measurable'
  have he : recallEvent B hB high={ω | levelHit x parameters.awareness ω ≤ horizon} := by
    ext ω
    simp only [recallEvent,Set.mem_ofPred_eq,levelHit_le_iff (hc ω)]
    simp [x,PhysicalGlobalData.state,PhysicalGlobalData.realPath,E]
  rw [he]
  exact measurableSet_le hm measurable_const

def bad : Set Ω := (experiment B hB high).ownExcursion billedRow
  (fun _ ↦ allowance) (fun _ ↦ 0) horizon

theorem noise_price : B.μ.real (bad B hB high) ≤ 1/1000000000 := by
  have h := entered_noise_price parameters B hB horizon (world B) (preparation high)
    (by norm_num [allowance] : 0 < allowance) (by norm_num [horizon])
  change B.μ.real (bad B hB high) ≤ _ at h
  have he : (50000000000 : ℝ) ≤ Real.exp 50000000000 := by
    linarith [Real.add_one_le_exp (50000000000 : ℝ)]
  have hi : Real.exp (-50000000000) ≤ (1/50000000000 : ℝ) := by
    rw [Real.exp_neg]
    simpa only [one_div] using one_div_le_one_div_of_le (by norm_num) he
  norm_num [parameters,allowance,horizon] at h
  exact h.trans ((mul_le_mul_of_nonneg_left hi (by norm_num)).trans (by norm_num))

theorem noise_window : ∀ᵐ ω ∂B.μ,ω ∉ bad B hB high → WindowNoise B hB high ω := by
  filter_upwards [physicalBrownian_good_ae (experiment B hB high).own.data.toPhysicalNoiseData]
    with ω hg hn t ht d
  have h := (experiment B hB high).driver_of_no_excursion billedRow (fun _ ↦ allowance)
    hg hn (by simpa using ht) d
  simpa only [((experiment B hB high).supportHistory ω).driver_zero,Pi.zero_apply,sub_zero] using h

theorem read_windows : ∀ᵐ ω ∂B.μ,ω ∉ bad B hB high →
    (high=true → ω ∈ recallEvent B hB high) ∧ (high=false → ω ∉ recallEvent B hB high) := by
  filter_upwards [noise_window B hB high,input_bounds B hB high] with ω hn hu hb
  have hn := hn hb
  have hn' {t : ℝ} (_ht : 0 ≤ t) : ∀ s ∈ Icc 0 t, t ≤ horizon →
      |((experiment B hB high).supportHistory ω).driver s.toNNReal (.inr (.inl 1))-
        ((experiment B hB high).supportHistory ω).driver (0 : ℝ).toNNReal (.inr (.inl 1))| ≤ allowance := by
    intro s hs htH
    simpa only [Real.toNNReal_zero,((experiment B hB high).supportHistory ω).driver_zero,
      Pi.zero_apply,sub_zero,billedRow] using hn s ⟨hs.1,hs.2.trans htH⟩ (.inr 1)
  constructor
  · intro hh
    subst high
    let D := (experiment B hB true).supportHistory ω
    have h := (D.activity_from_bounds 1 (a := 0) le_rfl horizon.coe_nonneg
      (lo := 1/10) (hi := 1) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [allowance])
      (fun s hs ↦ ⟨strong_target B hB ω hn hu s ⟨hs.1.le,hs.2⟩,
        (D.target_bounds 1 s).2.le.trans (by change (1-(1/10 : ℝ)) ≤ 1; norm_num)⟩)
      (fun s hs ↦ hn' horizon.coe_nonneg s hs le_rfl)).1
    have hz : mindActivity (D.state 0) 1=0 := by
      rw [initial_state]; norm_num [initial,mindActivity]
    have he := (short_exponential (t := (horizon : ℝ)) horizon.coe_nonneg
      (by norm_num [horizon])).1
    change referenceActivity 1 (1/10) (mindActivity (D.state 0) 1) (horizon-0)-2*allowance ≤ _ at h
    simp only [sub_zero] at h
    rw [hz] at h
    norm_num [referenceActivity] at h
    refine ⟨horizon,le_rfl,?_⟩
    change parameters.awareness ≤ mindActivity (D.state horizon) 1
    norm_num [parameters,allowance,horizon] at h he ⊢
    linarith
  · intro hh
    subst high
    rintro ⟨t,ht,hit⟩
    let D := (experiment B hB false).supportHistory ω
    have h := (D.activity_from_bounds 1 (a := 0) le_rfl t.coe_nonneg
      (lo := 0) (hi := 1/100000) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [allowance])
      (fun s hs ↦ ⟨(D.target_bounds 1 s).1,
        weak_target B hB ω hn hu s ⟨hs.1.le,hs.2.trans (by exact_mod_cast ht)⟩⟩)
      (fun s hs ↦ hn' t.coe_nonneg s hs (by exact_mod_cast ht))).2
    have hz : mindActivity (D.state 0) 1=0 := by
      rw [initial_state]; norm_num [initial,mindActivity]
    have ht' : (t : ℝ) ≤ 1/100000 := by exact_mod_cast ht
    have he := (short_exponential t.coe_nonneg (by linarith : (t : ℝ) ≤ 1/2)).2
    change referenceActivity 1 (1/100000) (mindActivity (D.state 0) 1) (t-0)+2*allowance ≥ _ at h
    simp only [sub_zero] at h
    rw [hz] at h
    norm_num [referenceActivity] at h
    change parameters.awareness ≤ mindActivity (D.state t) 1 at hit
    norm_num [parameters,allowance] at h hit
    nlinarith

theorem recall_probabilities :
    1-(7.5e-8 : ℝ) ≤ B.μ.real (recallEvent B hB true) ∧
      B.μ.real (recallEvent B hB false) ≤ (7.5e-8 : ℝ) := by
  let := B.probability
  have one (high : Bool) : ∃ good : Set Ω,MeasurableSet good ∧
      1-1/1000000000 ≤ B.μ.real good ∧
      ∀ ω ∈ good,(high=true → ω ∈ recallEvent B hB high) ∧
        (high=false → ω ∉ recallEvent B hB high) := by
    obtain ⟨good,hm,hp,hg⟩ := Page.certified_event B.μ (bad B hB high) univ
      (fun ω ↦ (high=true → ω ∈ recallEvent B hB high) ∧
        (high=false → ω ∉ recallEvent B hB high)) (ε := 0) (noise_price B hB high)
      (by simp) (by filter_upwards [read_windows B hB high] with ω h hb _; exact h hb)
    exact ⟨good,hm,by simpa using hp,hg⟩
  obtain ⟨good,_,hp,hg⟩ := one true
  have hh := measureReal_mono (μ := B.μ) (s₁ := good) (s₂ := recallEvent B hB true)
    (fun ω hω ↦ (hg ω hω).1 rfl)
  obtain ⟨quiet,_,hq,hquiet⟩ := one false
  have hlow := measureReal_mono (μ := B.μ) (s₁ := quiet) (s₂ := (recallEvent B hB false)ᶜ)
    (fun ω hω ↦ (hquiet ω hω).2 rfl)
  have hs := probReal_add_probReal_compl (μ := B.μ) (recall_measurable B hB false)
  constructor <;> linarith

end
end MindFormal.A595Carried.Recall
