import MindFormal.Example.A617Judgment.SequentialAwareness
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A617Judgment.Sequential
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld ItoFiltration CountableContinuationRepair
open scoped NNReal BigOperators
attribute [local instance] Classical.propDecidable

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : Noise → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  {different boost : Bool} {r : Native different boost hB}

theorem certificate_event (L : r.Regulator) : ∃ good : Set Ω, MeasurableSet good ∧
    1 - 1 / 1000000 ≤ μ.real good ∧ ∀ ω ∈ good, Nonempty (PathCertificate L ω) := by
  obtain ⟨good,hm,hp,he⟩ := centered_event (template L)
  change 1 - (noise L).failure ≤ μ.real good at hp
  refine ⟨good,hm,by linarith [failure_bound L],?_⟩
  intro ω hω
  obtain ⟨h,R,hn,hc⟩ := he ω hω
  exact ⟨⟨h,R,hn,hc⟩⟩

def winner (different boost : Bool) : Fin 5 := if different && !boost then 0 else 1

theorem response_event (L : r.Regulator) (h : boost = false ∨ different = true) :
    ∃ good : Set Ω, MeasurableSet good ∧ 1 - 1 / 1000000 ≤ μ.real good ∧
      ∀ ω ∈ good, (comparison L).Certified ω ∧
        ((actual L).records (11 / 5) ω () false).val.val 0 =
          ((11 / 5 : ℝ),Sum.inl (winner different boost)) := by
  obtain ⟨good,hm,hp,he⟩ := certificate_event L
  refine ⟨good,hm,hp,?_⟩
  intro ω hω
  obtain ⟨C⟩ := he ω hω
  refine ⟨C.certified,?_⟩
  cases different <;> cases boost
  · simpa [winner] using C.same_answer
  · simp_all
  · simpa [winner] using C.different_answer
  · simpa [winner] using C.boosted_answer

def reply (L : r.Regulator) (i : Fin 5) : Set Ω :=
  {ω | (((actual L).records (11 / 5) ω () false).val.val 0).2 = Sum.inl i}

theorem measurable_reply (L : r.Regulator) (i : Fin 5) : MeasurableSet (reply L i) := by
  have hm := (measurable_pi_apply false).comp ((measurable_pi_apply ()).comp
    (((actual L).measurable_records (11 / 5)).mono (ℱ.le _) le_rfl))
  exact (((measurable_pi_apply 0).comp (measurable_subtype_coe.comp
    (measurable_subtype_coe.comp hm))).snd) (measurableSet_singleton (Sum.inl i))

theorem winner_probability (L : r.Regulator) (h : boost = false ∨ different = true) :
    1 - 1 / 1000000 ≤ μ.real (reply L (winner different boost)) := by
  obtain ⟨good,hm,hp,he⟩ := response_event L h
  have hs : good ⊆ reply L (winner different boost) := by
    intro ω hω
    change (((actual L).records (11 / 5) ω () false).val.val 0).2 = _
    rw [(he ω hω).2]
  exact hp.trans (measureReal_mono hs)

theorem opposite_probability (L : r.Regulator) (h : boost = false ∨ different = true)
    (i : Fin 5) (hi : i ≠ winner different boost) : μ.real (reply L i) ≤ 1 / 1000000 := by
  have hs : reply L (winner different boost) ⊆ (reply L i)ᶜ := by
    intro ω hw hiw
    exact hi (Sum.inl.inj (hiw.symm.trans hw))
  have hh := (winner_probability L h).trans (measureReal_mono hs)
  rw [measureReal_compl (measurable_reply L i),probReal_univ] at hh
  linarith

/-- Both input conditions have the same two actual IV marks while their
released binary discrimination probabilities differ by more than .99. -/
theorem shared_label_countercontrast
    {r₀ : Native false false hB} (L₀ : r₀.Regulator)
    {r₁ : Native true false hB} (L₁ : r₁.Regulator) :
    (∃ good : Set Ω, MeasurableSet good ∧ 1 - 2 / 1000000 ≤ μ.real good ∧
      ∀ ω ∈ good,
        (((actual L₀).records (11 / 5) ω () true).val.val 0 = (0,Sum.inl 4) ∧
         ((actual L₀).records (11 / 5) ω () true).val.val 1 = (11 / 10,Sum.inl 4)) ∧
        (((actual L₁).records (11 / 5) ω () true).val.val 0 = (0,Sum.inl 4) ∧
         ((actual L₁).records (11 / 5) ω () true).val.val 1 = (11 / 10,Sum.inl 4)) ∧
        (∀ t ∈ Icc (11 / 10) (11 / 5 : ℝ),
          31 / 2500 ≤ mindActivity ((actual L₁).path () t.toNNReal ω) 2)) ∧
    99 / 100 < μ.real (reply L₁ 0) - μ.real (reply L₀ 0) := by
  constructor
  · obtain ⟨G₀,hm₀,hp₀,he₀⟩ := certificate_event L₀
    obtain ⟨G₁,hm₁,hp₁,he₁⟩ := certificate_event L₁
    refine ⟨G₀ ∩ G₁,hm₀.inter hm₁,?_,?_⟩
    · have hb := measureReal_union_le (μ:=μ) G₀ᶜ G₁ᶜ
      have he : (G₀ ∩ G₁)ᶜ = G₀ᶜ ∪ G₁ᶜ := compl_inter G₀ G₁
      rw [← he,measureReal_compl (hm₀.inter hm₁),measureReal_compl hm₀,
        measureReal_compl hm₁,probReal_univ] at hb
      linarith
    · intro ω hω
      obtain ⟨C₀⟩ := he₀ ω hω.1
      obtain ⟨C₁⟩ := he₁ ω hω.2
      refine ⟨C₀.awareness_records,C₁.awareness_records,?_⟩
      intro t ht
      have hh := C₁.retained_slot2 ht
      rw [C₁.realization.state] at hh
      exact hh
  · have h₀ := opposite_probability L₀ (Or.inl rfl) 0 (by decide)
    have h₁ := winner_probability L₁ (Or.inl rfl)
    norm_num [winner] at h₁
    linarith

/-- The separate feature channel crosses 1/3 while the fine stimulus
channels and comparison bank stay fixed. DIFFERENT probability strictly
falls, a native probability countercontrast, not an equal-label argument. -/
theorem feature_countercontrast
    {r₀ : Native true false hB} (L₀ : r₀.Regulator)
    {r₁ : Native true true hB} (L₁ : r₁.Regulator) :
    (∃ good : Set Ω, MeasurableSet good ∧ 1 - 2 / 1000000 ≤ μ.real good ∧
      ∀ ω ∈ good,
        |mindActivity ((actual L₀).path () 1 ω) 4 -
          mindActivity ((actual L₀).path () (21 / 10) ω) 4| < 1 / 3 ∧
        1 / 3 < |mindActivity ((actual L₁).path () 1 ω) 4 -
          mindActivity ((actual L₁).path () (21 / 10) ω) 4|) ∧
    99 / 100 < μ.real (reply L₀ 0) - μ.real (reply L₁ 0) := by
  constructor
  · obtain ⟨G₀,hm₀,hp₀,he₀⟩ := certificate_event L₀
    obtain ⟨G₁,hm₁,hp₁,he₁⟩ := certificate_event L₁
    refine ⟨G₀ ∩ G₁,hm₀.inter hm₁,?_,?_⟩
    · have hb := measureReal_union_le (μ:=μ) G₀ᶜ G₁ᶜ
      have he : (G₀ ∩ G₁)ᶜ = G₀ᶜ ∪ G₁ᶜ := compl_inter G₀ G₁
      rw [← he,measureReal_compl (hm₀.inter hm₁),measureReal_compl hm₀,
        measureReal_compl hm₁,probReal_univ] at hb
      linarith
    · intro ω hω
      obtain ⟨C₀⟩ := he₀ ω hω.1
      obtain ⟨C₁⟩ := he₁ ω hω.2
      have h₀ := C₀.baseline_feature_distance
      have h₁ := C₁.boosted_feature_distance
      rw [C₀.realization.state,C₀.realization.state] at h₀
      rw [C₁.realization.state,C₁.realization.state] at h₁
      norm_num [Real.toNNReal_div] at h₀ h₁
      exact ⟨h₀,h₁⟩
  · have h₀ := winner_probability L₀ (Or.inl rfl)
    have h₁ := opposite_probability L₁ (Or.inr rfl) 0 (by decide)
    norm_num [winner] at h₀
    linarith

end
end MindFormal.A617Judgment.Sequential
