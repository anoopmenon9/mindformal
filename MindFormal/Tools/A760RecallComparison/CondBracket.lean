import Mathlib
set_option linter.style.header false

/-! Conditional probabilities of events given a sub-σ-algebra, and the bracket they satisfy when
a lower event forces a read and the read forces an upper event on a common enclosure. The bracket
is a conditional statement: it charges the enclosure's conditional failure, never conditions on the
enclosure, and integrates to the unconditional bracket. -/

namespace MindFormal.A760RecallComparison
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter

variable {Ω : Type*} {m mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]

/-- The conditional probability of the event `s` given the information `m`. -/
def condProb {mΩ : MeasurableSpace Ω} (m : MeasurableSpace Ω) (μ : @Measure Ω mΩ) (s : Set Ω) :
    Ω → ℝ :=
  μ[s.indicator (fun _ ↦ (1 : ℝ)) | m]

theorem integrable_ind {s : Set Ω} (hs : MeasurableSet s) :
    Integrable (s.indicator (fun _ ↦ (1 : ℝ))) μ :=
  (integrable_const 1).indicator hs

omit [IsFiniteMeasure μ] in
theorem condProb_nonneg (s : Set Ω) : 0 ≤ᵐ[μ] condProb m μ s :=
  condExp_nonneg (ae_of_all _ fun _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)

theorem condProb_le_one (hm : m ≤ mΩ) {s : Set Ω} (hs : MeasurableSet s) :
    condProb m μ s ≤ᵐ[μ] fun _ ↦ 1 := by
  have h := condExp_mono (m := m) (integrable_ind (μ := μ) hs) (integrable_const (1 : ℝ))
    (ae_of_all _ fun ω ↦ Set.indicator_le_self' (fun _ _ ↦ zero_le_one) ω)
  rwa [condExp_const hm] at h

theorem condProb_le_add {s t u : Set Ω} (hs : MeasurableSet s) (ht : MeasurableSet t)
    (hu : MeasurableSet u) (h : ∀ᵐ ω ∂μ, ω ∈ s → ω ∈ t ∨ ω ∈ u) :
    condProb m μ s ≤ᵐ[μ] condProb m μ t + condProb m μ u := by
  have hle : s.indicator (fun _ ↦ (1 : ℝ)) ≤ᵐ[μ]
      t.indicator (fun _ ↦ (1 : ℝ)) + u.indicator (fun _ ↦ (1 : ℝ)) := by
    filter_upwards [h] with ω hω
    by_cases hsω : ω ∈ s
    · rcases hω hsω with htω | huω
      · simp only [Pi.add_apply, indicator_of_mem hsω, indicator_of_mem htω]
        linarith [Set.indicator_nonneg (fun _ _ ↦ zero_le_one) ω (s := u)
          (f := fun _ ↦ (1 : ℝ))]
      · simp only [Pi.add_apply, indicator_of_mem hsω, indicator_of_mem huω]
        linarith [Set.indicator_nonneg (fun _ _ ↦ zero_le_one) ω (s := t)
          (f := fun _ ↦ (1 : ℝ))]
    · simp only [Pi.add_apply, indicator_of_notMem hsω]
      exact add_nonneg (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) ω)
        (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) ω)
  have hm := condExp_mono (m := m) (integrable_ind (μ := μ) hs)
    ((integrable_ind ht).add (integrable_ind hu)) hle
  filter_upwards [hm, condExp_add (integrable_ind (μ := μ) ht) (integrable_ind hu) m]
    with ω h1 h2
  rw [h2] at h1
  exact h1

theorem condProb_mono {s t : Set Ω} (hs : MeasurableSet s) (ht : MeasurableSet t)
    (h : ∀ᵐ ω ∂μ, ω ∈ s → ω ∈ t) : condProb m μ s ≤ᵐ[μ] condProb m μ t := by
  apply condExp_mono (integrable_ind hs) (integrable_ind ht)
  filter_upwards [h] with ω hω
  by_cases hsω : ω ∈ s
  · simp only [indicator_of_mem hsω, indicator_of_mem (hω hsω), le_refl]
  · simp only [indicator_of_notMem hsω]
    exact Set.indicator_nonneg (fun _ _ ↦ zero_le_one) ω

/-- The conditional bracket. The lower event, on the enclosure, forces the read; the read, on the
enclosure, forces the upper event. Then the read's conditional probability is at least the lower
event's minus the enclosure's conditional failure, at least zero, at most the upper event's plus
that failure, and at most one. -/
theorem condProb_bracket (hm : m ≤ mΩ) {P L U G : Set Ω} (hP : MeasurableSet P)
    (hL : MeasurableSet L) (hU : MeasurableSet U) (hG : MeasurableSet G)
    (hLP : ∀ᵐ ω ∂μ, ω ∈ L → ω ∈ G → ω ∈ P) (hPU : ∀ᵐ ω ∂μ, ω ∈ P → ω ∈ G → ω ∈ U)
    {ε : Ω → ℝ} (hε : condProb m μ Gᶜ ≤ᵐ[μ] ε) :
    ∀ᵐ ω ∂μ, max 0 (condProb m μ L ω - ε ω) ≤ condProb m μ P ω ∧
      condProb m μ P ω ≤ min 1 (condProb m μ U ω + ε ω) := by
  have h1 := condProb_le_add (m := m) hL hP hG.compl (by
    filter_upwards [hLP] with ω h hl
    by_cases hg : ω ∈ G
    · exact Or.inl (h hl hg)
    · exact Or.inr hg)
  have h2 := condProb_le_add (m := m) hP hU hG.compl (by
    filter_upwards [hPU] with ω h hp
    by_cases hg : ω ∈ G
    · exact Or.inl (h hp hg)
    · exact Or.inr hg)
  filter_upwards [h1, h2, hε, condProb_nonneg (m := m) (μ := μ) P, condProb_le_one (μ := μ) hm hP]
    with ω h1 h2 he h0 h1'
  simp only [Pi.add_apply] at h1 h2
  exact ⟨max_le h0 (by linarith), le_min h1' (by linarith)⟩

/-- Averaging a conditional probability recovers the probability. -/
theorem integral_condProb (hm : m ≤ mΩ) {s : Set Ω} (hs : MeasurableSet s) :
    ∫ ω, condProb m μ s ω ∂μ = μ.real s := by
  rw [condProb, integral_condExp hm]
  exact integral_indicator_one hs

/-- A conditional tail bound from its restriction to the information's events. -/
theorem condProb_le_of_restrict (hm : m ≤ mΩ) {s : Set Ω} (hs : MeasurableSet s) {c : ℝ}
    (h : ∀ A, MeasurableSet[m] A → μ.real (A ∩ s) ≤ c * μ.real A) :
    condProb m μ s ≤ᵐ[μ] fun _ ↦ c := by
  have hf : StronglyMeasurable[m] (condProb m μ s) := stronglyMeasurable_condExp
  have hg : StronglyMeasurable[m] (fun _ : Ω ↦ c) := stronglyMeasurable_const
  apply ae_of_ae_trim hm
  apply ae_le_of_forall_setIntegral_le
  · exact (integrable_condExp.trim hm hf)
  · exact integrable_const c
  · intro A hA _
    rw [← setIntegral_trim hm hf hA, ← setIntegral_trim hm hg hA, condProb,
      setIntegral_condExp hm (integrable_ind hs) hA, setIntegral_indicator hs,
      setIntegral_const, smul_eq_mul, mul_one, setIntegral_const, smul_eq_mul, mul_comm]
    exact h A hA

/-- The almost-sure conditional bound passes to the probability of the event. -/
theorem real_le_of_condProb_le (hm : m ≤ mΩ) {s : Set Ω} (hs : MeasurableSet s) {f : Ω → ℝ}
    (hf : Integrable f μ) (h : condProb m μ s ≤ᵐ[μ] f) : μ.real s ≤ ∫ ω, f ω ∂μ := by
  rw [← integral_condProb hm hs]
  exact integral_mono_ae integrable_condExp hf h

theorem le_real_of_le_condProb (hm : m ≤ mΩ) {s : Set Ω} (hs : MeasurableSet s) {f : Ω → ℝ}
    (hf : Integrable f μ) (h : f ≤ᵐ[μ] condProb m μ s) : ∫ ω, f ω ∂μ ≤ μ.real s := by
  rw [← integral_condProb hm hs]
  exact integral_mono_ae hf integrable_condExp h

/-- The conditional probability of the complement. -/
theorem condProb_compl (hm : m ≤ mΩ) {s : Set Ω} (hs : MeasurableSet s) :
    condProb m μ sᶜ =ᵐ[μ] fun ω ↦ 1 - condProb m μ s ω := by
  have he : sᶜ.indicator (fun _ ↦ (1 : ℝ)) = (fun _ ↦ (1 : ℝ)) - s.indicator (fun _ ↦ 1) := by
    funext ω
    by_cases h : ω ∈ s
    · simp [h]
    · simp [h]
  rw [condProb, he]
  filter_upwards [condExp_sub (integrable_const (1 : ℝ)) (integrable_ind (μ := μ) hs) m]
    with ω hω
  rw [hω, Pi.sub_apply, condExp_const hm]
  rfl

end
end MindFormal.A760RecallComparison
