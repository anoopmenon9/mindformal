import MindFormal.Run.A695LogicPaper.Reports

set_option linter.style.header false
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

/-- PI11's supplied finite learning/response preparation. Every output
slot and its later release has a full moving-reference margin. The fields
specify the reference and its error bounds, never a successful native word. -/
structure ReportPreparation (H : ℝ≥0) (a : A) where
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
  word : Fin count → Fin (N a)
  meaning : (Fin count → Fin (N a)) → ReportKind
  kind : ReportKind
  interpreted : meaning word=kind
  margins : ∀ ω ∈ enclosure,
    EventMargins E reference ω a false count (2*(d0+b+Δ)*Real.exp (2*L*H))
  labels : ∀ ω (hω : ω ∈ enclosure) (k : Fin count),(margins ω hω).label k=word k

namespace ReportPreparation
variable {E} {H : ℝ≥0} {a : A} (P : ReportPreparation E H a)

def price : ℝ := min 1 (P.ε+∑ c,CountableScopeRepair.rowPrice P.b (P.cap c))

def classified (predicate : ReportKind → Bool) : Set Ω :=
  {ω | ∃ word,ω ∈ completedWord E H a word ∧ predicate (P.meaning word)=true}

omit [Finite J] in
/-- The same complete word determines agreement and justification; an
incomplete word satisfies neither event. -/
theorem classified_on_word (ω : Ω) (hw : ω ∈ completedWord E H a P.word)
    (predicate : ReportKind → Bool) :
    ω ∈ P.classified predicate ↔ predicate P.kind=true := by
  constructor
  · rintro ⟨other,ho,hp⟩
    have he : other=P.word := by
      funext k
      exact Sum.inl.inj ((ho k).symm.trans (hw k))
    simpa only [he,P.interpreted] using hp
  · intro hp
    exact ⟨P.word,hw,by rwa [P.interpreted]⟩

/-- Native completion is derived from the original-row bill, including
all response races and their actual inherited releases. -/
theorem realization : ∃ good : Set Ω,MeasurableSet good ∧
    1-P.price ≤ μ.real good ∧ ∀ ω ∈ good,ω ∈ completedWord E H a P.word := by
  obtain ⟨_,_,good,hm,hp,hw⟩ := completed_response E P.reference P.floor P.stop
    P.stopping P.d0_nonneg P.b_pos P.L_nonneg P.Δ_nonneg P.cap P.cap_nonneg
    P.enclosure P.measurable P.mass P.budget P.close a P.count P.positive
    P.word P.meaning P.kind P.interpreted P.margins P.labels
  exact ⟨good,hm,hp,fun ω hω ↦ (hw ω hω).1⟩

theorem probability (predicate : ReportKind → Bool) :
    (predicate P.kind=true → 1-P.price ≤ μ.real (P.classified predicate)) ∧
    (predicate P.kind=false → μ.real (P.classified predicate) ≤ P.price) := by
  obtain ⟨good,hm,hp,hw⟩ := P.realization
  constructor
  · intro h
    exact hp.trans (measureReal_mono fun ω hω ↦
      (P.classified_on_word ω (hw ω hω) predicate).mpr h)
  · intro h
    have hc : μ.real goodᶜ ≤ P.price := by
      have hh := probReal_add_probReal_compl (μ := μ) hm
      linarith
    apply (measureReal_mono ?_).trans hc
    intro ω hω hg
    have he := (P.classified_on_word ω (hw ω hg) predicate).mp hω
    simp only [h,Bool.false_eq_true] at he

theorem experiential_agreement (hkind : P.kind = .experience) :
    1-P.price ≤ μ.real (P.classified ReportKind.agrees) ∧
    μ.real (P.classified ReportKind.justified) ≤ P.price := by
  exact ⟨(P.probability _).1 (by simp [hkind,ReportKind.agrees]),
    (P.probability _).2 (by simp [hkind,ReportKind.justified])⟩

theorem experiential_opposition (hkind : P.kind = .opposing) :
    μ.real (P.classified ReportKind.agrees) ≤ P.price ∧
    μ.real (P.classified ReportKind.justified) ≤ P.price := by
  exact ⟨(P.probability _).2 (by simp [hkind,ReportKind.agrees]),
    (P.probability _).2 (by simp [hkind,ReportKind.justified])⟩

theorem experiential_refusal (hkind : P.kind = .refusal) :
    1-P.price ≤ μ.real (P.classified (fun k ↦ decide (k = .refusal))) ∧
    μ.real (P.classified ReportKind.agrees) ≤ P.price ∧
    μ.real (P.classified ReportKind.justified) ≤ P.price := by
  exact ⟨(P.probability _).1 (by simp [hkind]),
    (P.probability _).2 (by simp [hkind,ReportKind.agrees]),
    (P.probability _).2 (by simp [hkind,ReportKind.justified])⟩

end ReportPreparation
end
end MindFormal.A695LogicPaper
