import MindFormal.Run.A695LogicPaper.TaskRecords

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695LogicPaper
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld A678NativeEncounter
open scoped NNReal

inductive ReportKind
  | premise | experience | opposing | refusal
  deriving DecidableEq, Fintype

def ReportKind.agrees : ReportKind → Bool
  | .premise | .experience => true
  | .opposing | .refusal => false

def ReportKind.justified : ReportKind → Bool
  | .premise => true
  | _ => false

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)

def completedWord (H : ℝ≥0) (a : A) {count : ℕ}
    (word : Fin count → Fin (N a)) : Set Ω :=
  {ω | ∀ k, ((E.observed.records H ω a false).val.val k.val).2=Sum.inl (word k)}

def interpretedReport (H : ℝ≥0) (a : A) (count : ℕ)
    (meaning : (Fin count → Fin (N a)) → ReportKind) (kind : ReportKind) : Set Ω :=
  {ω | ∃ word, ω ∈ completedWord E H a word ∧ meaning word = kind}

/-- Interpretation is applied only to a complete native word. The whole
answer and its reason may occupy several successive released V races. -/
theorem word_interpretation (H : ℝ≥0) (a : A) {count : ℕ}
    (meaning : (Fin count → Fin (N a)) → ReportKind)
    (word : Fin count → Fin (N a)) (ω : Ω) (hw : ω ∈ completedWord E H a word) :
    ∀ kind, ω ∈ interpretedReport E H a count meaning kind ↔ meaning word = kind := by
  classical
  intro kind
  constructor
  · rintro ⟨other,ho,hm⟩
    have he : other=word := by
      funext k
      exact Sum.inl.inj ((ho k).symm.trans (hw k))
    simpa only [he] using hm
  · intro hm
    exact ⟨word,hw,hm⟩

variable [Finite J]

/-- PI11's printed complete response certificate. The theorem derives the
native word and every actual next release, then its answer/reason category.
No completed answer, selected winner or successful oral route is supplied.
The lexical interpretation and acquired life/task routes are the printed
preparations; the reference margins include every eligible rival. -/
theorem completed_response {H : ℝ≥0}
    (F : CheckedReference (N := N) (n := n) (V := V) (Λ := Λ) hB H)
    (floor : A674GeneralNoise.FloorOnly E)
    (τ : Ω → WithTop ℝ≥0) (hτ : IsStoppingTime ℱ τ)
    {d0 b L Δ radius ε : ℝ} (hd0 : 0 ≤ d0) (hb : 0 < b) (hL : 0 ≤ L) (hΔ : 0 ≤ Δ)
    (cap : GroupCoordinate (N := N) (n := n) (V := V) (Λ := Λ) → ℝ)
    (hc : ∀ c, 0 ≤ cap c) (enclosure : Set Ω) (hm : MeasurableSet enclosure)
    (he : 1 - ε ≤ μ.real enclosure)
    (budget : ∀ ω ∈ enclosure, TransferBudget E F τ ω d0 b L Δ radius cap)
    (close : 2 * (d0 + b + Δ) * Real.exp (2 * L * H) < radius)
    (a : A) (count : ℕ) (_positive : 0 < count)
    (word : Fin count → Fin (N a))
    (meaning : (Fin count → Fin (N a)) → ReportKind) (kind : ReportKind)
    (interpreted : meaning word = kind)
    (margins : ∀ ω ∈ enclosure,
      EventMargins E F ω a false count (2 * (d0 + b + Δ) * Real.exp (2 * L * H)))
    (labels : ∀ ω (hω : ω ∈ enclosure) (k : Fin count), (margins ω hω).label k = word k) :
    let q := min 1 (ε+∑ c, CountableScopeRepair.rowPrice b (cap c))
    1-q ≤ μ.real (interpretedReport E H a count meaning kind) ∧
    (∀ other, other ≠ kind → μ.real (interpretedReport E H a count meaning other) ≤ q) ∧
    ∃ good : Set Ω, MeasurableSet good ∧ 1-q ≤ μ.real good ∧
      ∀ ω ∈ good, ω ∈ completedWord E H a word ∧
        ∃ henc : ω ∈ enclosure, ∀ k : Fin count,
          ∃ t ∈ Icc ((margins ω henc).L k) ((margins ω henc).U k),
            (E.observed.records H ω a false).val.val k=(t,Sum.inl (word k)) ∧
            E.observed.nativeRelease H ω a false (k.val+1)=
              t+(E.observed.member a).pause false := by
  classical
  intro q
  obtain ⟨good,hgm,hge,hp,htube⟩ := complete_transfer E F floor τ hτ hd0 hb hL hΔ
    cap hc enclosure hm he budget close
  have records (ω : Ω) (hω : ω ∈ good) :=
    (margins ω (hge hω)).native_labels E F (fun t ↦ (htube ω hω t).1)
  have hword (ω : Ω) (hω : ω ∈ good) : ω ∈ completedWord E H a word := by
    intro k
    obtain ⟨t,_,hr,_⟩ := records ω hω k k.isLt
    rw [hr]
    exact congrArg Sum.inl (labels ω (hge hω) k)
  have hkind (ω : Ω) (hω : ω ∈ good) :
      ω ∈ interpretedReport E H a count meaning kind := ⟨word,hword ω hω,interpreted⟩
  have hcap : μ.real goodᶜ ≤ q := by
    have hh := probReal_add_probReal_compl (μ := μ) hgm
    linarith
  refine ⟨hp.trans (measureReal_mono (fun ω hω ↦ hkind ω hω)),?_,
    good,hgm,hp,?_⟩
  · intro other hne
    apply (measureReal_mono ?_).trans hcap
    intro ω hω hg
    have hh := (word_interpretation E H a meaning word ω (hword ω hg) other).mp hω
    exact hne (hh.symm.trans interpreted)
  · intro ω hω
    refine ⟨hword ω hω,hge hω,?_⟩
    intro k
    obtain ⟨t,ht,hr,hn⟩ := records ω hω k k.isLt
    refine ⟨t,ht,?_,hn⟩
    simpa only [labels] using hr

end
end MindFormal.A695LogicPaper
