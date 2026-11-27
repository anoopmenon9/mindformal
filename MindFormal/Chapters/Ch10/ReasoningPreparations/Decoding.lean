import MindFormal.Chapters.Ch10.ReasoningPreparations.Prefix
set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false
namespace MindFormal.Logic.Reasoning
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators
variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]

/-- A card is selected only before the first native done. Repeats do not
alter this predicate. It reads the existing supportRecord directly. -/
def selected (E : StateExperiment Ω N n T Λ J) (H : ℝ≥0)
    (done card : Fin N) : Set Ω :=
  {ω | ∃ k, (E.supportRecord H false k ω).2=Sum.inl card ∧
    ∀ j<k, (E.supportRecord H false j ω).2≠Sum.inl done}

def completedOmission (E : StateExperiment Ω N n T Λ J) (H : ℝ≥0)
    (done card : Fin N) : Set Ω :=
  {ω | (∃ k, (E.supportRecord H false k ω).2=Sum.inl done) ∧ ω ∉ selected E H done card}

def exactPair (E : StateExperiment Ω N n T Λ J) (H : ℝ≥0)
    (done d seven : Fin N) : Set Ω :=
  {ω | (∃ k, (E.supportRecord H false k ω).2=Sum.inl done) ∧
    ω ∈ selected E H done d ∧ ω ∈ selected E H done seven ∧
    ∀ card, card≠done → ω ∈ selected E H done card → card=d ∨ card=seven}

theorem label_measurable (E : StateExperiment Ω N n T Λ J) (H : ℝ≥0)
    (k : ℕ) (i : Fin N) :
    MeasurableSet {ω | (E.supportRecord H false k ω).2=Sum.inl i} :=
  (measurableSet_singleton (Sum.inl i)).preimage (E.support_record_measurable H false k).snd

theorem selected_measurable (E : StateExperiment Ω N n T Λ J) (H : ℝ≥0)
    (done card : Fin N) : MeasurableSet (selected E H done card) := by
  unfold selected
  simp only [ofPred_exists,ofPred_and,ofPred_forall]
  exact
    (MeasurableSet.iUnion fun k ↦ (label_measurable E H k card).inter
    (MeasurableSet.iInter fun (j : ℕ) ↦ MeasurableSet.iInter fun (_ : j<k) ↦
      (label_measurable E H j done).compl))

/-- A complete prefix ending in done excludes every later occurrence from
the selected set. This is why a first-card event alone is insufficient. -/
theorem record_decodes (E : StateExperiment Ω N n T Λ J) (H : ℝ≥0)
    (K : ℕ) (lo hi : ℕ → ℝ) (label : ℕ → Fin N) (done card : Fin N)
    (last : label K=done) (absent : ∀ k≤K, label k≠card)
    {ω : Ω} (record : ∀ k≤K, inWindow E H lo hi label ω k) :
    ω ∈ completedOmission E H done card := by
  obtain ⟨s,_,hs⟩ := record K le_rfl
  have hdone : (E.supportRecord H false K ω).2=Sum.inl done := by rw [hs,last]
  refine ⟨⟨K,hdone⟩,?_⟩
  rintro ⟨k,hcard,hbefore⟩
  by_cases hk:k≤K
  · obtain ⟨t,_,ht⟩ := record k hk
    rw [ht] at hcard
    exact absent k hk (Sum.inl.inj hcard)
  · exact hbefore K (by omega) hdone

/-- GI1.4's decoded probability bill, including actual completion. This
deterministic reporting step is composed with pending_record_event publicly. -/
theorem omission_bounds (E : StateExperiment Ω N n T Λ J) (H : ℝ≥0)
    (K : ℕ) (lo hi : ℕ → ℝ) (label : ℕ → Fin N) (done d seven : Fin N)
    (last : label K=done) (absent : ∀ k≤K, label k≠seven)
    (good : Set Ω) (hm : MeasurableSet good) {failure : ℝ}
    (hmass : 1-failure ≤ E.ground.μ.real good)
    (record : ∀ ω ∈ good, ∀ k≤K, inWindow E H lo hi label ω k) :
    1-failure ≤ E.ground.μ.real (completedOmission E H done seven) ∧
    E.ground.μ.real (selected E H done seven) ≤ failure ∧
    E.ground.μ.real (exactPair E H done d seven) ≤ failure ∧
    1-2*failure ≤ E.ground.μ.real (completedOmission E H done seven)-
      E.ground.μ.real (selected E H done seven) ∧
    (failure<1/2 → E.ground.μ.real (exactPair E H done d seven)<
      E.ground.μ.real (completedOmission E H done seven)) := by
  let := E.ground.probability
  have hsub : good ⊆ completedOmission E H done seven :=
    fun ω hω ↦ record_decodes E H K lo hi label done seven last absent (record ω hω)
  have hb : E.ground.μ.real goodᶜ ≤ failure := by
    have hh := probReal_add_probReal_compl (μ:=E.ground.μ) hm
    linarith
  have hlo := hmass.trans (measureReal_mono hsub)
  have hs : E.ground.μ.real (selected E H done seven) ≤ failure :=
    (measureReal_mono (fun ω hω hg ↦ (hsub hg).2 hω)).trans hb
  have hp : E.ground.μ.real (exactPair E H done d seven) ≤ failure :=
    (measureReal_mono (fun _ h ↦ h.2.2.1)).trans hs
  exact ⟨hlo,hs,hp,by linarith,fun hf ↦ by linarith⟩

end
end MindFormal.Logic.Reasoning
