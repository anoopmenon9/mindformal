import MindFormal.Run.GivenCompleteHistory.Read
import MindFormal.Tools.SequentialEvents
import Mathlib.Probability.Kernel.Composition.MeasureComp
set_option linter.style.header false

/-! Packaging existing complete histories with their original grounds permits
different candidates and protocols to have different joint laws. This adds
no solver, record axiom, finite-source restriction or counterfactual world. -/
namespace MindFormal.GivenHistoryRecords
noncomputable section
open MeasureTheory ProbabilityTheory Set GroupsWorld
open scoped NNReal

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Countable J]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]

structure GroundedHistory (Ω A J : Type*) [mΩ : MeasurableSpace Ω]
    [Fintype A] [Countable J] (N n : A → ℕ) (V Λ : A → Type*)
    [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)] where
  measure : Measure Ω
  probability : IsProbabilityMeasure measure
  filtration : Filtration ℝ≥0 mΩ
  source : J → ℝ≥0 → Ω → ℝ
  brownian : BrownianFiltration measure filtration source
  history : letI := probability
    GroupsWorld.CompleteExperiment (A := A) (N := N) (n := n)
      (V := V) (Λ := Λ) brownian

abbrev Candidate := GroundedHistory Ω A J N n V Λ

instance (E : Candidate (Ω := Ω) (A := A) (J := J) (N := N)
    (n := n) (V := V) (Λ := Λ)) : IsProbabilityMeasure E.measure := E.probability

def clockRecord (E : Candidate (Ω := Ω) (A := A) (J := J) (N := N)
    (n := n) (V := V) (Λ := Λ)) (a : A) (H : ℝ≥0) (ω : Ω) :=
  fun c k ↦ (E.history.observed.records H ω a c).val.val k

def clockLaw (E : Candidate (Ω := Ω) (A := A) (J := J) (N := N)
    (n := n) (V := V) (Λ := Λ)) (a : A) (H : ℝ≥0) :=
  E.measure.map (clockRecord E a H)

theorem measurable_clockRecord (E : Candidate (Ω := Ω) (A := A) (J := J)
    (N := N) (n := n) (V := V) (Λ := Λ)) (a : A) (H : ℝ≥0) :
    Measurable (clockRecord E a H) := by
  apply Measurable.of_eval
  intro c
  apply Measurable.of_eval
  intro k
  have hf : Measurable fun h : GroupClockHistories A N ↦ (h a c).val.val k :=
    (measurable_pi_apply k).comp (measurable_subtype_coe.comp
      (measurable_subtype_coe.comp ((measurable_pi_apply c).comp
        (measurable_pi_apply a))))
  exact hf.comp ((E.history.observed.measurable_records H).mono
    (E.filtration.le H) le_rfl)

abbrev MaximalRecord (N : ℕ) (Λ : Type*) (H : ℝ≥0) :=
  (HorizonTime (H : ℝ) → Fin N → ℝ) ×
  (HorizonTime (H : ℝ) → Fin N → ℝ) ×
  (HorizonTime (H : ℝ) → Fin N → Λ → ℝ) ×
  (HorizonTime (H : ℝ) → Fin N → ℝ) ×
  (Bool → ℕ → ActionSlot (Fin N))

def maximalRecord (E : Candidate (Ω := Ω) (A := A) (J := J) (N := N)
    (n := n) (V := V) (Λ := Λ)) (a : A) (H : ℝ≥0) (ω : Ω) :
    MaximalRecord (N a) (Λ a) H :=
  ((fun t ↦ E.history.observed.input t.val.toNNReal ω a),
   (fun t ↦ mindActivity (E.history.observed.path a t.val.toNNReal ω)),
   (fun t ↦ mindTrace (E.history.observed.path a t.val.toNNReal ω)),
   (fun t ↦ E.history.observed.rawMode t.val.toNNReal ω a),
   clockRecord E a H ω)

theorem measurable_maximalRecord (E : Candidate (Ω := Ω) (A := A) (J := J)
    (N := N) (n := n) (V := V) (Λ := Λ)) (a : A) (H : ℝ≥0) :
    Measurable (maximalRecord E a H) := by
  have hi : Measurable fun ω ↦ fun t : HorizonTime (H : ℝ) ↦
      E.history.observed.input t.val.toNNReal ω a := by
    apply Measurable.of_eval
    intro t
    exact (measurable_pi_apply a).comp
      ((measurable_progressive_joint E.history.observed.input_progressive).comp
        (measurable_const.prodMk measurable_id))
  have hx : ∀ t, Measurable (E.history.observed.path a t) := fun t ↦
    ((E.history.observed.adapted a t).mono (E.filtration.le t)).measurable
  have ha : Measurable fun ω ↦ fun t : HorizonTime (H : ℝ) ↦
      mindActivity (E.history.observed.path a t.val.toNNReal ω) := by
    apply Measurable.of_eval
    intro t
    apply Measurable.of_eval
    intro i
    exact (measurable_pi_apply _).comp (hx _)
  have ht : Measurable fun ω ↦ fun t : HorizonTime (H : ℝ) ↦
      mindTrace (E.history.observed.path a t.val.toNNReal ω) := by
    apply Measurable.of_eval
    intro t
    apply Measurable.of_eval
    intro i
    apply Measurable.of_eval
    intro l
    exact (measurable_pi_apply _).comp (hx _)
  have hf : Measurable fun ω ↦ fun t : HorizonTime (H : ℝ) ↦
      E.history.observed.rawMode t.val.toNNReal ω a := by
    apply Measurable.of_eval
    intro t
    exact (measurable_pi_apply a).comp
      ((measurable_progressive_joint E.history.observed.rawMode_progressive).comp
        (measurable_const.prodMk measurable_id))
  exact hi.prodMk (ha.prodMk (ht.prodMk (hf.prodMk (measurable_clockRecord E a H))))

def maximalLaw (E : Candidate (Ω := Ω) (A := A) (J := J) (N := N)
    (n := n) (V := V) (Λ := Λ)) (a : A) (H : ℝ≥0) :=
  E.measure.map (maximalRecord E a H)

variable {P : Type*} {Y : P → Type*} [∀ p, MeasurableSpace (Y p)]

def sameMind (a : A) (e : P → Candidate (Ω := Ω) (A := A) (J := J)
    (N := N) (n := n) (V := V) (Λ := Λ)) : Prop :=
  ∀ p q, (e p).history.observed.member a = (e q).history.observed.member a

def familyLaw (a : A) (H : P → ℝ≥0)
    (κ : ∀ p, Kernel (Bool → ℕ → ActionSlot (Fin (N a))) (Y p))
    (e : P → Candidate (Ω := Ω) (A := A) (J := J)
      (N := N) (n := n) (V := V) (Λ := Λ)) : ∀ p, Measure (Y p) :=
  fun p ↦ κ p ∘ₘ clockLaw (e p) a (H p)

def identifiedSet {Read : Type*} (a : A)
    (C : Set (P → Candidate (Ω := Ω) (A := A) (J := J)
      (N := N) (n := n) (V := V) (Λ := Λ))) (H : P → ℝ≥0)
    (κ : ∀ p, Kernel (Bool → ℕ → ActionSlot (Fin (N a))) (Y p))
    (law : ∀ p, Measure (Y p))
    (read : (P → Candidate (Ω := Ω) (A := A) (J := J)
      (N := N) (n := n) (V := V) (Λ := Λ)) → Read) : Set Read :=
  read '' {e | e ∈ C ∧ sameMind a e ∧ familyLaw a H κ e = law}

theorem identification {Read : Type*} [Nonempty Read] (a : A)
    (C : Set (P → Candidate (Ω := Ω) (A := A) (J := J)
      (N := N) (n := n) (V := V) (Λ := Λ))) (H : P → ℝ≥0)
    (κ : ∀ p, Kernel (Bool → ℕ → ActionSlot (Fin (N a))) (Y p))
    (read : (P → Candidate (Ω := Ω) (A := A) (J := J)
      (N := N) (n := n) (V := V) (Λ := Λ)) → Read) :
    (∃ recover : (∀ p, Measure (Y p)) → Read,
      ∀ e ∈ C, sameMind a e → recover (familyLaw a H κ e) = read e) ↔
      ∀ law, (identifiedSet a C H κ law read).Subsingleton := by
  constructor
  · rintro ⟨recover,hr⟩ law r ⟨e,⟨he,hm,hl⟩,her⟩ r' ⟨e',⟨he',hm',hl'⟩,her'⟩
    rw [← her,← her',← hr e he hm,← hr e' he' hm',hl,hl']
  · intro h
    let candidates := {e // e ∈ C ∧ sameMind a e}
    obtain ⟨recover,hr⟩ := (identifies_iff_fibers
      (fun e : candidates ↦ familyLaw a H κ e.val)
      (fun e : candidates ↦ read e.val)).mpr (by
        intro e e' heq
        exact h (familyLaw a H κ e.val)
          ⟨e.val,⟨e.property.1,e.property.2,rfl⟩,rfl⟩
          ⟨e'.val,⟨e'.property.1,e'.property.2,heq.symm⟩,rfl⟩)
    exact ⟨recover,fun e he hm ↦ hr ⟨e,he,hm⟩⟩

def maximalFamilyLaw (a : A) (H : P → ℝ≥0)
    (κ : ∀ p, Kernel (MaximalRecord (N a) (Λ a) (H p)) (Y p))
    (e : P → Candidate (Ω := Ω) (A := A) (J := J)
      (N := N) (n := n) (V := V) (Λ := Λ)) : ∀ p, Measure (Y p) :=
  fun p ↦ κ p ∘ₘ maximalLaw (e p) a (H p)

def maximalIdentifiedSet {Read : Type*} (a : A)
    (C : Set (P → Candidate (Ω := Ω) (A := A) (J := J)
      (N := N) (n := n) (V := V) (Λ := Λ))) (H : P → ℝ≥0)
    (κ : ∀ p, Kernel (MaximalRecord (N a) (Λ a) (H p)) (Y p))
    (law : ∀ p, Measure (Y p))
    (read : (P → Candidate (Ω := Ω) (A := A) (J := J)
      (N := N) (n := n) (V := V) (Λ := Λ)) → Read) : Set Read :=
  read '' {e | e ∈ C ∧ sameMind a e ∧ maximalFamilyLaw a H κ e = law}

theorem maximalIdentification {Read : Type*} [Nonempty Read] (a : A)
    (C : Set (P → Candidate (Ω := Ω) (A := A) (J := J)
      (N := N) (n := n) (V := V) (Λ := Λ))) (H : P → ℝ≥0)
    (κ : ∀ p, Kernel (MaximalRecord (N a) (Λ a) (H p)) (Y p))
    (read : (P → Candidate (Ω := Ω) (A := A) (J := J)
      (N := N) (n := n) (V := V) (Λ := Λ)) → Read) :
    (∃ recover : (∀ p, Measure (Y p)) → Read,
      ∀ e ∈ C, sameMind a e → recover (maximalFamilyLaw a H κ e) = read e) ↔
      ∀ law, (maximalIdentifiedSet a C H κ law read).Subsingleton := by
  constructor
  · rintro ⟨recover,hr⟩ law r ⟨e,⟨he,hm,hl⟩,her⟩ r' ⟨e',⟨he',hm',hl'⟩,her'⟩
    rw [← her,← her',← hr e he hm,← hr e' he' hm',hl,hl']
  · intro h
    let candidates := {e // e ∈ C ∧ sameMind a e}
    obtain ⟨recover,hr⟩ := (identifies_iff_fibers
      (fun e : candidates ↦ maximalFamilyLaw a H κ e.val)
      (fun e : candidates ↦ read e.val)).mpr (by
        intro e e' heq
        exact h (maximalFamilyLaw a H κ e.val)
          ⟨e.val,⟨e.property.1,e.property.2,rfl⟩,rfl⟩
          ⟨e'.val,⟨e'.property.1,e'.property.2,heq.symm⟩,rfl⟩)
    exact ⟨recover,fun e he hm ↦ hr ⟨e,he,hm⟩⟩


abbrev Permitted (a : A)
    (C : Set (P → Candidate (Ω := Ω) (A := A) (J := J)
      (N := N) (n := n) (V := V) (Λ := Λ))) :=
  {e // e ∈ C ∧ sameMind a e}

def maximalIdentified (a : A)
    (C : Set (P → Candidate (Ω := Ω) (A := A) (J := J)
      (N := N) (n := n) (V := V) (Λ := Λ))) (H : P → ℝ≥0)
    (κ : ∀ p, Kernel (MaximalRecord (N a) (Λ a) (H p)) (Y p))
    (law : ∀ p, Measure (Y p)) {Read : Type*} (read : Permitted a C → Read) : Set Read :=
  read '' {e | maximalFamilyLaw a H κ e.val = law}

theorem maximalSubtypeCriterion {Read : Type*} [Nonempty Read] (a : A)
    (C : Set (P → Candidate (Ω := Ω) (A := A) (J := J)
      (N := N) (n := n) (V := V) (Λ := Λ))) (H : P → ℝ≥0)
    (κ : ∀ p, Kernel (MaximalRecord (N a) (Λ a) (H p)) (Y p))
    (read : Permitted a C → Read) :
    ((∃ recover : (∀ p, Measure (Y p)) → Read,
      ∀ e : Permitted a C, recover (maximalFamilyLaw a H κ e.val) = read e) ↔
      ∀ e e' : Permitted a C,
        (∀ p, κ p ∘ₘ maximalLaw (e.val p) a (H p) =
          κ p ∘ₘ maximalLaw (e'.val p) a (H p)) → read e = read e') ∧
    ((∃ recover : (∀ p, Measure (Y p)) → Read,
      ∀ e : Permitted a C, recover (maximalFamilyLaw a H κ e.val) = read e) ↔
      ∀ law, (maximalIdentified a C H κ law read).Subsingleton) := by
  constructor
  · rw [identifies_iff_fibers]
    simp only [maximalFamilyLaw,funext_iff]
  · rw [identifies_iff_fibers]
    constructor
    · intro h law r ⟨e,he,hr⟩ r' ⟨e',he',hr'⟩
      exact hr.symm.trans ((h e e' (he.trans he'.symm)).trans hr')
    · intro h e e' he
      exact h (maximalFamilyLaw a H κ e.val) ⟨e,rfl,rfl⟩ ⟨e',he.symm,rfl⟩

end
end MindFormal.GivenHistoryRecords
