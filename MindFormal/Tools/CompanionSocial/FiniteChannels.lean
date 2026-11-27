import Mathlib

set_option linter.style.header false

namespace MindFormal.CompanionSocial
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal
attribute [local instance] Classical.propDecidable

variable {Ω R S Z : Type*} [MeasurableSpace Ω]

def supportPair (μ : Measure Ω) (X : Ω → R) (Y : Ω → S) (r : R) (s : S) : Prop :=
  μ {ω | X ω = r ∧ Y ω = s} ≠ 0

/-- The support graph is bipartite; only ACTUAL positive-probability
channel pairs generate edges. In particular null cells create no edges. -/
def SupportStep (μ : Measure Ω) (X : Ω → R) (Y : Ω → S) : R ⊕ S → R ⊕ S → Prop
  | .inl r, .inr s => supportPair μ X Y r s
  | .inr s, .inl r => supportPair μ X Y r s
  | _, _ => False

def SupportComponent (μ : Measure Ω) (X : Ω → R) (Y : Ω → S) :=
  Relation.ReflTransGen (SupportStep μ X Y)

theorem common_on_pair {V : Type*} (μ : Measure Ω) (X : Ω → R) (Y : Ω → S)
    (f : R → V) (g : S → V) (same : (fun ω ↦ f (X ω)) =ᵐ[μ] fun ω ↦ g (Y ω))
    {r : R} {s : S} (positive : supportPair μ X Y r s) : f r = g s := by
  by_contra hn
  apply positive
  have hz : μ {ω | f (X ω) ≠ g (Y ω)} = 0 := ae_iff.mp same
  apply measure_mono_null _ hz
  intro ω hω
  exact fun he ↦ hn (by simpa only [hω.1, hω.2] using he)

theorem common_of_pairs [Countable R] [Countable S] {V : Type*}
    (μ : Measure Ω) (X : Ω → R) (Y : Ω → S) (f : R → V) (g : S → V)
    (equal : ∀ r s, supportPair μ X Y r s → f r = g s) :
    (fun ω ↦ f (X ω)) =ᵐ[μ] fun ω ↦ g (Y ω) := by
  have hp : ∀ p : R × S, ∀ᵐ ω ∂μ,
      X ω = p.1 → Y ω = p.2 → f (X ω) = g (Y ω) := by
    intro p
    by_cases h : supportPair μ X Y p.1 p.2
    · exact Filter.Eventually.of_forall fun ω hx hy ↦ by rw [hx, hy]; exact equal _ _ h
    · have hz : μ {ω | X ω = p.1 ∧ Y ω = p.2} = 0 := not_ne_iff.mp h
      have hn : ∀ᵐ ω ∂μ, ¬(X ω = p.1 ∧ Y ω = p.2) := by
        apply ae_iff.mpr
        simpa only [not_not] using hz
      filter_upwards [hn] with ω hω hx hy
      exact (hω ⟨hx, hy⟩).elim
  filter_upwards [ae_all_iff.mpr hp] with ω hω
  exact hω (X ω, Y ω) rfl rfl

/-- Exact common functions are precisely functions constant on the
connected support components; this is the finite/countable channel calculus. -/
theorem common_iff_components [Countable R] [Countable S] {V : Type*}
    (μ : Measure Ω) (X : Ω → R) (Y : Ω → S) (f : R → V) (g : S → V) :
    ((fun ω ↦ f (X ω)) =ᵐ[μ] fun ω ↦ g (Y ω)) ↔
      ∀ u v, SupportComponent μ X Y u v → Sum.elim f g u = Sum.elim f g v := by
  constructor
  · intro same
    have edge : ∀ u v, SupportStep μ X Y u v → Sum.elim f g u = Sum.elim f g v := by
      intro u v h
      cases u with
      | inl r =>
        cases v with
        | inl r' => exact h.elim
        | inr s => exact common_on_pair μ X Y f g same h
      | inr s =>
        cases v with
        | inl r => exact (common_on_pair μ X Y f g same h).symm
        | inr s' => exact h.elim
    intro u v path
    induction path with
    | refl => rfl
    | tail _ h ih => exact ih.trans (edge _ _ h)
  · intro components
    apply common_of_pairs μ X Y f g
    intro r s hp
    exact components (.inl r) (.inr s) (Relation.ReflTransGen.single hp)

/-- Conditional probabilities are certified on EVERY measurable source
event, including their joint factorization. Thus independence is given Z,
not an unconditional overlap surrogate. No standard-Borel assumption on Ω
and no continuous-path instrument are introduced. -/
structure ConditionalPrivateChannel [MeasurableSpace R] [MeasurableSpace S]
    [MeasurableSpace Z] (μ : Measure Ω) (source : Ω → Z)
    (X : Ω → R) (Y : Ω → S) where
  source_measurable : Measurable source
  left_measurable : Measurable X
  right_measurable : Measurable Y
  leftProbability : Z → R → ℝ≥0∞
  rightProbability : Z → S → ℝ≥0∞
  leftProbability_measurable : ∀ r, Measurable (fun z ↦ leftProbability z r)
  rightProbability_measurable : ∀ s, Measurable (fun z ↦ rightProbability z s)
  left_conditional : ∀ A, MeasurableSet A → ∀ r,
    μ {ω | source ω ∈ A ∧ X ω = r} = ∫⁻ z in A, leftProbability z r ∂μ.map source
  right_conditional : ∀ A, MeasurableSet A → ∀ s,
    μ {ω | source ω ∈ A ∧ Y ω = s} = ∫⁻ z in A, rightProbability z s ∂μ.map source
  independent : ∀ A, MeasurableSet A → ∀ r s,
    μ {ω | source ω ∈ A ∧ X ω = r ∧ Y ω = s} =
      ∫⁻ z in A, leftProbability z r * rightProbability z s ∂μ.map source

theorem conditional_full_support [MeasurableSpace R] [MeasurableSpace S]
    [MeasurableSpace Z] [Countable R] [Countable S]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (source : Ω → Z) (X : Ω → R) (Y : Ω → S)
    (C : ConditionalPrivateChannel μ source X Y)
    (leftPositive : ∀ r, ∀ᵐ z ∂μ.map source, C.leftProbability z r ≠ 0)
    (rightPositive : ∀ s, ∀ᵐ z ∂μ.map source, C.rightProbability z s ≠ 0) :
    ∀ r s, supportPair μ X Y r s := by
  have hall : ∀ᵐ z ∂μ.map source,
      (∀ r, C.leftProbability z r ≠ 0) ∧ (∀ s, C.rightProbability z s ≠ 0) :=
    (ae_all_iff.mpr leftPositive).and (ae_all_iff.mpr rightPositive)
  intro r s hz
  have hi : (∫⁻ z, C.leftProbability z r * C.rightProbability z s ∂μ.map source) = 0 := by
    have h := C.independent univ MeasurableSet.univ r s
    simpa only [mem_univ, true_and, Measure.restrict_univ, hz] using h.symm
  have hzero := (lintegral_eq_zero_iff
    ((C.leftProbability_measurable r).mul (C.rightProbability_measurable s))).mp hi
  obtain ⟨z, h, hn⟩ := (hzero.and hall).exists
  exact (mul_ne_zero (hn.1 r) (hn.2 s)) h

/-- A completed-private measurable variable is represented almost surely
by a function of each countable record. Full support makes it constant.
The codomain need not be finite, so real common variables are included. -/
theorem full_support_common_constant {V : Type*}
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : Ω → R) (Y : Ω → S)
    (positive : ∀ r s, supportPair μ X Y r s)
    (f : R → V) (g : S → V) (U : Ω → V)
    (left : (fun ω ↦ f (X ω)) =ᵐ[μ] U) (right : (fun ω ↦ g (Y ω)) =ᵐ[μ] U) :
    ∃ v, (∀ r, f r = v) ∧ (∀ s, g s = v) ∧ U =ᵐ[μ] fun _ ↦ v := by
  have eqpair : ∀ r s, f r = g s := fun r s ↦
    common_on_pair μ X Y f g (left.trans right.symm) (positive r s)
  obtain ⟨ω, _⟩ := (Filter.Eventually.of_forall (fun _ : Ω ↦ True.intro) : ∀ᵐ _ ∂μ, True).exists
  have hf : ∀ r, f r = f (X ω) := fun r ↦ (eqpair r (Y ω)).trans (eqpair (X ω) (Y ω)).symm
  have hg : ∀ s, g s = f (X ω) := fun s ↦ (eqpair (X ω) s).symm
  refine ⟨f (X ω), hf, hg, ?_⟩
  exact left.symm.trans (Filter.Eventually.of_forall fun z ↦ hf (X z))

/-- A common event of the COMPLETED private fields has representatives
in each private record modulo null differences; its probability is zero
or one. No pointwise equality of the representatives is assumed. -/
theorem full_support_common_event
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : Ω → R) (Y : Ω → S)
    (positive : ∀ r s, supportPair μ X Y r s)
    (E : Set Ω) (A : Set R) (B : Set S)
    (left : ∀ᵐ ω ∂μ, X ω ∈ A ↔ ω ∈ E)
    (right : ∀ᵐ ω ∂μ, Y ω ∈ B ↔ ω ∈ E) : μ E = 0 ∨ μ E = 1 := by
  let f : R → Bool := fun r ↦ decide (r ∈ A)
  let g : S → Bool := fun s ↦ decide (s ∈ B)
  let U : Ω → Bool := fun ω ↦ decide (ω ∈ E)
  have hl : (fun ω ↦ f (X ω)) =ᵐ[μ] U :=
    left.mono fun ω h ↦ by simpa only [f, U, decide_eq_decide] using h
  have hr : (fun ω ↦ g (Y ω)) =ᵐ[μ] U :=
    right.mono fun ω h ↦ by simpa only [g, U, decide_eq_decide] using h
  obtain ⟨v, _, _, hv⟩ := full_support_common_constant μ X Y positive f g U hl hr
  cases v with
  | false =>
    left
    have hn : ∀ᵐ ω ∂μ, ω ∉ E := hv.mono fun ω h ↦ by simpa [U] using h
    have he : {ω | ¬ω ∉ E} = E := by ext ω; simp only [mem_ofPred_eq, not_not]
    rw [← he]
    exact ae_iff.mp hn
  | true =>
    right
    calc
      μ E = μ univ := measure_congr (hv.mono fun ω h ↦ by simpa [U] using h)
      _ = 1 := measure_univ

end
end MindFormal.CompanionSocial
