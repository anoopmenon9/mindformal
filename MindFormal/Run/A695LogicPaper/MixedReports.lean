import MindFormal.Run.A695LogicPaper.ReportPreparation

set_option linter.style.header false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695LogicPaper
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld A678NativeEncounter
open scoped NNReal

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Finite J]
  {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)

/-- The printed preparation distribution may change the complete reference
word and its reason. Its native success is still a conclusion. -/
structure MixedReportPreparation (H : ℝ≥0) (a : A) where
  reference : CheckedReference (N := N) (n := n) (V := V) (Λ := Λ) hB H
  floor : A674GeneralNoise.FloorOnly E
  stop : Ω → WithTop ℝ≥0
  stopping : IsStoppingTime ℱ stop
  d0 : ℝ
  b : ℝ
  L : ℝ
  Δ : ℝ
  radius : ℝ
  ε : ℝ
  d0_nonneg : 0 ≤ d0
  b_pos : 0 < b
  L_nonneg : 0 ≤ L
  Δ_nonneg : 0 ≤ Δ
  cap : GroupCoordinate (N := N) (n := n) (V := V) (Λ := Λ) → ℝ
  cap_nonneg : ∀ c,0 ≤ cap c
  enclosure : Set Ω
  measurable : MeasurableSet enclosure
  mass : 1-ε ≤ μ.real enclosure
  budget : ∀ ω ∈ enclosure,TransferBudget E reference stop ω d0 b L Δ radius cap
  close : 2*(d0+b+Δ)*Real.exp (2*L*H) < radius
  count : ℕ
  positive : 0 < count
  word : Ω → Fin count → Fin (N a)
  meaning : (Fin count → Fin (N a)) → ReportKind
  kind : Ω → ReportKind
  interpreted : ∀ ω,meaning (word ω)=kind ω
  margins : ∀ ω ∈ enclosure,
    EventMargins E reference ω a false count (2*(d0+b+Δ)*Real.exp (2*L*H))
  labels : ∀ ω (hω : ω ∈ enclosure) (k : Fin count),(margins ω hω).label k=word ω k

namespace MixedReportPreparation
variable {E} {H : ℝ≥0} {a : A} (P : MixedReportPreparation E H a)

def price : ℝ := min 1 (P.ε+∑ c,CountableScopeRepair.rowPrice P.b (P.cap c))

def classified (predicate : ReportKind → Bool) : Set Ω :=
  {ω | ∃ word,ω ∈ completedWord E H a word ∧ predicate (P.meaning word)=true}

def ideal (predicate : ReportKind → Bool) : Set Ω := {ω | predicate (P.kind ω)=true}

/-- Every slot, including a later justification and its actual inherited
release, is read on the same original-noise good event. -/
theorem realization : ∃ good : Set Ω,MeasurableSet good ∧
    1-P.price ≤ μ.real good ∧ ∀ ω ∈ good,ω ∈ completedWord E H a (P.word ω) := by
  obtain ⟨good,hm,henc,hp,htube⟩ := complete_transfer E P.reference P.floor P.stop
    P.stopping P.d0_nonneg P.b_pos P.L_nonneg P.Δ_nonneg P.cap P.cap_nonneg
    P.enclosure P.measurable P.mass P.budget P.close
  refine ⟨good,hm,hp,?_⟩
  intro ω hω k
  have records := (P.margins ω (henc hω)).native_labels E P.reference
    (fun t ↦ (htube ω hω t).1)
  obtain ⟨t,_,hr,_⟩ := records k k.isLt
  rw [hr]
  exact congrArg Sum.inl (P.labels ω (henc hω) k)

omit [Finite J] in
theorem classified_on_word (ω : Ω) (hw : ω ∈ completedWord E H a (P.word ω))
    (predicate : ReportKind → Bool) :
    ω ∈ P.classified predicate ↔ ω ∈ P.ideal predicate := by
  constructor
  · rintro ⟨other,ho,hp⟩
    have he : other=P.word ω := by
      funext k
      exact Sum.inl.inj ((ho k).symm.trans (hw k))
    change predicate (P.kind ω)=true
    rw [← P.interpreted ω]
    simpa only [he] using hp
  · intro hp
    exact ⟨P.word ω,hw,by rw [P.interpreted]; exact hp⟩

/-- The conclusion and justification instruments each receive the full
native error bill. No independence between words or arms is used. -/
theorem probability (predicate : ReportKind → Bool) :
    μ.real (P.ideal predicate)-P.price ≤ μ.real (P.classified predicate) ∧
    μ.real (P.classified predicate) ≤ μ.real (P.ideal predicate)+P.price := by
  obtain ⟨good,hm,hp,hw⟩ := P.realization
  have hbad : μ.real goodᶜ ≤ P.price := by
    have hh := probReal_add_probReal_compl (μ := μ) hm
    linarith
  have hAI : P.classified predicate ⊆ P.ideal predicate∪goodᶜ := by
    intro ω hω
    by_cases hg : ω ∈ good
    · exact Or.inl ((P.classified_on_word ω (hw ω hg) predicate).mp hω)
    · exact Or.inr hg
  have hIA : P.ideal predicate ⊆ P.classified predicate∪goodᶜ := by
    intro ω hω
    by_cases hg : ω ∈ good
    · exact Or.inl ((P.classified_on_word ω (hw ω hg) predicate).mpr hω)
    · exact Or.inr hg
  have h₁ := (measureReal_mono (μ := μ) hAI).trans (measureReal_union_le _ _)
  have h₂ := (measureReal_mono (μ := μ) hIA).trans (measureReal_union_le _ _)
  exact ⟨by linarith,by linarith⟩

end MixedReportPreparation
end
end MindFormal.A695LogicPaper
