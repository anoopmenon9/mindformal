import MindFormal.Example.A617Judgment.LinkRace
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A617Judgment.LinkStrength
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld ItoFiltration CountableContinuationRepair
open scoped NNReal BigOperators
attribute [local instance] Classical.propDecidable

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : Unit → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  {z strong : Bool} {r : Native z strong hB} (L : r.Regulator)

theorem response_event : ∃ good : Set Ω, MeasurableSet good ∧
    1 - 1 / 1000000 ≤ μ.real good ∧ ∀ ω ∈ good,
      (comparison L).Certified ω ∧
      ((actual L).records (1 / 2) ω () false).val.val 0 =
        ((1 / 2 : ℝ),Sum.inl (winner z strong)) := by
  obtain ⟨good,hm,hp,he⟩ := centered_event (template L)
  change 1 - (noise L).failure ≤ μ.real good at hp
  refine ⟨good,hm,by linarith [failure_bound L],?_⟩
  intro ω hω
  obtain ⟨h,R,hn,hc⟩ := he ω hω
  have hn' : ∀ c (t : ℝ≥0), t ≤ 1 / 2 → |R.path.driver t c| ≤ 1 / 1000000000 := hn
  have hs : R.path.state 0 = start z strong := by
    rw [R.state,Real.toNNReal_zero]
    exact h.stream
  have hb (t : ℝ) (ht : t ∈ Icc 0 (1 / 2 : ℝ)) := bank_ranges L R h hc ht
  have htarget (t : ℝ) (ht : t ∈ Icc 0 (1 / 2 : ℝ)) :
      (low strong : ℝ) ≤ R.path.target (winner z strong) t ∧
      R.path.target (loser z strong) t ≤ (high strong : ℝ) := by
    have ht' : t.toNNReal ≤ (1 / 2 : ℝ≥0) :=
      Real.toNNReal_le_iff_le_coe.mpr (by exact_mod_cast ht.2)
    have hbox : InCorridorBox 0 (101 / 100) (101 / 100) (1001 / 100) (1 / 100)
        (R.path.state t) := by
      rw [R.state]
      exact h.box t.toNNReal ht'
    have hu : ∀ i, (input z i : ℝ) ≤ R.path.input t i ∧
        R.path.input t i ≤ (input z i : ℝ) + ReadWitness.slow := by
      rw [R.input]
      exact (parameters L).input ω h.stream _ ht'
    have hf := target_bounds hbox (hb t ht).1 (hb t ht).2
      (cue_lower L R hs hn' ht) (R.path.input t) (R.path.pulse t) hu
      (R.path.pulse_mem t)
    have hd : R.path.data = (mind z strong).drift := R.data
    have hσ : (mind z strong).drift.activity.σ = 1 := by
      norm_num [mind,EquationInstance.drift,RationalMind.toInstance,data,ReadWitness.data]
    have hg : (mind z strong).drift.activity.g = (1 / 100 : ℝ) := by
      norm_num [mind,EquationInstance.drift,RationalMind.toInstance,data,ReadWitness.data]
    unfold SharpPath.target
    rw [hd,hσ,hg]
    exact hf
  have htNN : (1 / 2 : ℝ).toNNReal = (1 / 2 : ℝ≥0) := by
    norm_num [Real.toNNReal_div]
  have ha := activity_margins L R hs hn' htarget
  rw [R.state,htNN] at ha
  have hv := (hb (1 / 2) (by constructor <;> norm_num)).2
  rw [R.state,htNN] at hv
  exact ⟨h,native_answer L h ha hv⟩

def reply (i : Fin 4) : Set Ω :=
  {ω | (((actual L).records (1 / 2) ω () false).val.val 0).2 = Sum.inl i}

theorem measurable_reply (i : Fin 4) : MeasurableSet (reply L i) := by
  have hm := (measurable_pi_apply false).comp ((measurable_pi_apply ()).comp
    (((actual L).measurable_records (1 / 2)).mono (ℱ.le _) le_rfl))
  exact (((measurable_pi_apply 0).comp (measurable_subtype_coe.comp
    (measurable_subtype_coe.comp hm))).snd) (measurableSet_singleton (Sum.inl i))

theorem winner_probability : 1 - 1 / 1000000 ≤ μ.real (reply L (winner z strong)) := by
  obtain ⟨good,hm,hp,he⟩ := response_event L
  have hs : good ⊆ reply L (winner z strong) := by
    intro ω hω
    change (((actual L).records (1 / 2) ω () false).val.val 0).2 = _
    rw [(he ω hω).2]
  exact hp.trans (measureReal_mono hs)

theorem opposite_probability (i : Fin 4) (hi : i ≠ winner z strong) :
    μ.real (reply L i) ≤ 1 / 1000000 := by
  have hs : reply L (winner z strong) ⊆ (reply L i)ᶜ := by
    intro ω hw hiw
    exact hi (Sum.inl.inj (hiw.symm.trans hw))
  have hh := (winner_probability L).trans (measureReal_mono hs)
  rw [measureReal_compl (measurable_reply L i),probReal_univ] at hh
  linarith

theorem signed_probability
    {r₀ : Native z false hB} (L₀ : r₀.Regulator)
    {r₁ : Native z true hB} (L₁ : r₁.Regulator) :
    99 / 100 < μ.real (reply L₀ (old z)) - μ.real (reply L₁ (old z)) ∧
    99 / 100 < μ.real (reply L₁ (fresh z)) - μ.real (reply L₀ (fresh z)) := by
  have h₀ := winner_probability L₀
  have h₁ := winner_probability L₁
  have hne : old z ≠ fresh z := by cases z <;> decide
  have ho₀ := opposite_probability L₀ (fresh z) (by simpa [winner] using hne.symm)
  have ho₁ := opposite_probability L₁ (old z) (by simpa [winner] using hne)
  simp only [winner,Bool.false_eq_true,ite_false,ite_true] at h₀ h₁
  constructor <;> linarith

end
end MindFormal.A617Judgment.LinkStrength
