import MindFormal.Run.GivenHistoryRecords.Laws
import MindTag
set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false
namespace MindFormal.GivenHistoryRecords
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld
open scoped NNReal
variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Countable J]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]

/-- 08.6.1, L576/L585. P: any candidate class of complete physical native
histories, each on its own original countable-source ground; each candidate
uses one fixed mind across the protocol family. H: each protocol's own
horizon and a common candidate-independent measurable record kernel, retaining
both clocks, labels, times and deferrals. C: identification of the selected
read from the entire family law iff it is constant on the permitted law
fibres, equivalently every identified set is a subsingleton. Nonempty Read
only supplies the recovery value outside the permitted image. Identification
is relative to this class/instrument/calibration; no absolute calibration or
new solver, finite original source, equal-law premise, or step. -/
theorem result_08_6_1_L576 {P : Type*} {Y : P → Type*}
    [∀ p, MeasurableSpace (Y p)] {Read : Type*} [Nonempty Read]
    (a : A) (C : Set (P → Candidate (Ω := Ω) (A := A) (J := J)
      (N := N) (n := n) (V := V) (Λ := Λ))) (H : P → ℝ≥0)
    (κ : ∀ p, Kernel (Bool → ℕ → ActionSlot (Fin (N a))) (Y p))
    (read : (P → Candidate (Ω := Ω) (A := A) (J := J)
      (N := N) (n := n) (V := V) (Λ := Λ)) → Read) :
    ((∃ recover : (∀ p, Measure (Y p)) → Read,
      ∀ e ∈ C, sameMind a e → recover (familyLaw a H κ e) = read e) ↔
      ∀ e ∈ C, sameMind a e → ∀ e' ∈ C, sameMind a e' →
        familyLaw a H κ e = familyLaw a H κ e' → read e = read e') ∧
    ((∃ recover : (∀ p, Measure (Y p)) → Read,
      ∀ e ∈ C, sameMind a e → recover (familyLaw a H κ e) = read e) ↔
      ∀ law, (identifiedSet a C H κ law read).Subsingleton) := by
  refine ⟨?_,identification a C H κ read⟩
  constructor
  · rintro ⟨recover,hr⟩ e he hm e' he' hm' h
    rw [← hr e he hm,← hr e' he' hm',h]
  · intro hf
    obtain ⟨recover,hr⟩ := (identifies_iff_fibers
      (fun e : {e // e ∈ C ∧ sameMind a e} ↦ familyLaw a H κ e.val)
      (fun e ↦ read e.val)).mpr (fun e e' h ↦
        hf e.val e.property.1 e.property.2 e'.val e'.property.1 e'.property.2 h)
    exact ⟨recover,fun e he hm ↦ hr ⟨e,he,hm⟩⟩

/-- 08.25.1, L576/L585. P: complete original histories and one fixed mind
per candidate across all protocols. The actual maximal record contains input,
activity, all D4 traces, focus and both native clocks. H: any candidate class,
protocol horizons and common measurable maximal-record observation kernels.
C: the same whole-family recovery/fibre/identified-set criterion, measurable
actual maximal records, and the separate measurable-factorization statement
for any measurable observation and measurable recovery. Nonempty Read handles
values outside the law image. No finite-original-source assumption, step,
absolute calibration or substituted observation. -/
@[clause "08.25" 1]
theorem result_08_25_1_L576 {P : Type*} {Y : P → Type*}
    [∀ p, MeasurableSpace (Y p)] {Read : Type*} [Nonempty Read]
    (a : A) (C : Set (P → Candidate (Ω := Ω) (A := A) (J := J)
      (N := N) (n := n) (V := V) (Λ := Λ))) (H : P → ℝ≥0)
    (κ : ∀ p, Kernel (MaximalRecord (N a) (Λ a) (H p)) (Y p))
    (read : Permitted a C → Read) :
    (((∃ recover : (∀ p, Measure (Y p)) → Read,
      ∀ e : Permitted a C, recover (maximalFamilyLaw a H κ e.val) = read e) ↔
      ∀ e e' : Permitted a C,
        (∀ p, κ p ∘ₘ maximalLaw (e.val p) a (H p) =
          κ p ∘ₘ maximalLaw (e'.val p) a (H p)) → read e = read e') ∧
    ((∃ recover : (∀ p, Measure (Y p)) → Read,
      ∀ e : Permitted a C, recover (maximalFamilyLaw a H κ e.val) = read e) ↔
      ∀ law, (maximalIdentified a C H κ law read).Subsingleton)) ∧
    (∀ E : Candidate (Ω := Ω) (A := A) (J := J) (N := N)
      (n := n) (V := V) (Λ := Λ), ∀ T, Measurable (maximalRecord E a T)) ∧
    (∀ {Z O R : Type*} [MeasurableSpace Z] [MeasurableSpace O] [MeasurableSpace R]
      (observe : Z → O) (recover : O → R) (r : Z → R),
      Measurable observe → Measurable recover →
      (∀ z, recover (observe z) = r z) → Measurable r) := by
  refine ⟨maximalSubtypeCriterion a C H κ read,fun E T ↦ measurable_maximalRecord E a T,?_⟩
  intro Z O R _ _ _ observe recover r ho hr hf
  have he : r = recover ∘ observe := funext fun z ↦ (hf z).symm
  rw [he]
  exact hr.comp ho

/-- 08.28.1, L576/L585. P/H: RP1.3's arbitrary permitted family of complete
original histories with one mind per candidate, both native clocks and common
candidate-independent observation kernels at the protocol horizons. C: every
read's identified-set membership is exactly an admissible same-mind family
with that whole family law, and the full law identifies the read iff every
identified set is a subsingleton. All recorded choices, deferrals and times
remain in the instrument. No scalar held branch, finite-source replacement,
new solver or supplied step. -/
@[clause "08.28" 1]
theorem result_08_28_1_L576 {P : Type*} {Y : P → Type*}
    [∀ p, MeasurableSpace (Y p)] {Read : Type*} [Nonempty Read]
    (a : A) (C : Set (P → Candidate (Ω := Ω) (A := A) (J := J)
      (N := N) (n := n) (V := V) (Λ := Λ))) (H : P → ℝ≥0)
    (κ : ∀ p, Kernel (Bool → ℕ → ActionSlot (Fin (N a))) (Y p))
    (read : (P → Candidate (Ω := Ω) (A := A) (J := J)
      (N := N) (n := n) (V := V) (Λ := Λ)) → Read) :
    (∀ law r, r ∈ identifiedSet a C H κ law read ↔
      ∃ e ∈ C, sameMind a e ∧ familyLaw a H κ e = law ∧ read e = r) ∧
    ((∃ recover : (∀ p, Measure (Y p)) → Read,
      ∀ e ∈ C, sameMind a e → recover (familyLaw a H κ e) = read e) ↔
      ∀ law, (identifiedSet a C H κ law read).Subsingleton) := by
  refine ⟨?_,identification a C H κ read⟩
  intro law r
  constructor
  · rintro ⟨e,⟨he,hm,hl⟩,hr⟩
    exact ⟨e,he,hm,hl,hr⟩
  · rintro ⟨e,he,hm,hl,hr⟩
    exact ⟨e,⟨he,hm,hl⟩,hr⟩
end
end MindFormal.GivenHistoryRecords
