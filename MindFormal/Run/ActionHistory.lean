import MindFormal.Equations.Foundations
set_option linter.style.header false

/-!
02.12: finite typed action histories and strict-past causal worlds. A history
has finitely many occupied slots carrying a real time and a content label.
The empty marker uses a separate sum type, including when there are no labels.
The product/subtype sigma algebra is the usual one for finite timed records.
Chronological native histories form a further predicate; no native run is
assumed or constructed by giving the world its input type.
-/

namespace MindFormal
noncomputable section
open Set MeasureTheory
open scoped NNReal

/-- 02.12: one typed timed-action slot, with a separate empty label. -/
abbrev ActionSlot (C : Type*) := ℝ × (C ⊕ Unit)

/-- 02.12: the canonical empty slot. -/
def emptyActionSlot (C : Type*) : ActionSlot C := (0, Sum.inr ())

/-- 02.12: finite action histories, represented by eventually empty slots.
This type does not assert that the records came from a solution. -/
abbrev FiniteActionHistory (C : Type*) :=
  {h : ℕ → ActionSlot C // ∃ n, ∀ k, n ≤ k → h k = emptyActionSlot C}

/-- 02.12: strict-past restriction erases every action at or after t. -/
def actionPast {C : Type*} (t : ℝ) (h : FiniteActionHistory C) : FiniteActionHistory C :=
  ⟨fun k ↦ if (h.val k).1 < t then h.val k else emptyActionSlot C, by
    obtain ⟨n, hn⟩ := h.property
    refine ⟨n, fun k hk ↦ ?_⟩
    dsimp only
    rw [hn k hk]
    split <;> rfl⟩

/-- 02.12: chronological, nonnegative timed contents with no empty slot
before an occupied one, and canonical empty slots. Finite support is already
part of the history; empty slots carry no hidden time information. -/
def ChronologicalHistory {C : Type*} (h : FiniteActionHistory C) : Prop :=
  (∀ n c, (h.val n).2 = Sum.inl c → 0 ≤ (h.val n).1) ∧
  (∀ n m c d, n < m → (h.val n).2 = Sum.inl c → (h.val m).2 = Sum.inl d →
    (h.val n).1 < (h.val m).1) ∧
  (∀ n m d, n < m → (h.val m).2 = Sum.inl d → ∃ c, (h.val n).2 = Sum.inl c) ∧
  (∀ n, (h.val n).2 = Sum.inr () → h.val n = emptyActionSlot C)

/-- 02.12: nested strict-past restrictions equal restriction at the earlier
time, for any finite typed history. This proves the algebraic causal prefix
rule, including exact switch times; no chronological or stochastic premise is needed. -/
theorem actionPast_comp {C : Type*} (s t : ℝ) (h : FiniteActionHistory C) :
    actionPast s (actionPast t h) = actionPast (min s t) h := by
  apply Subtype.ext
  funext k
  simp only [actionPast, lt_min_iff]
  split_ifs <;> simp_all [emptyActionSlot]

/-- 02.12: enter an action in a specified slot; callers can require that
slot to be empty and the resulting times to be chronological. -/
def recordAction {C : Type*} (h : FiniteActionHistory C) (n : ℕ) (t : ℝ) (c : C) :
    FiniteActionHistory C :=
  ⟨Function.update h.val n (t, Sum.inl c), by
    obtain ⟨m, hm⟩ := h.property
    refine ⟨max m (n+1), fun k hk ↦ ?_⟩
    rw [Function.update_of_ne (by omega : k ≠ n)]
    exact hm k (by omega)⟩

/-- 02.12: recording an action at t in a previously empty slot changes no
strict-past history at any s<=t, including the simultaneous read s=t. This
derives the absence of an instantaneous world/action algebraic loop from the
strict inequality, rather than assuming a causal fixed-point equation. -/
theorem actionPast_recordAction {C : Type*} (h : FiniteActionHistory C)
    (n : ℕ) (t s : ℝ) (c : C) (hn : h.val n = emptyActionSlot C) (hst : s ≤ t) :
    actionPast s (recordAction h n t c) = actionPast s h := by
  apply Subtype.ext
  funext k
  by_cases hk : k = n
  · subst k
    simp [actionPast, recordAction, hn, not_lt.mpr hst, emptyActionSlot]
  · simp [actionPast, recordAction, Function.update_of_ne hk]

/-- 02.12: a strict-past input functional. Its only history argument is the
restriction strictly before the read time, preventing a simultaneous act from
entering its own input algebraically. -/
def strictPastInput {C Ω E : Type*}
    (world : ℝ → FiniteActionHistory C → Ω → E)
    (t : ℝ) (h : FiniteActionHistory C) (z : Ω) : E := world t (actionPast t h) z

/-- 02.12: any two histories with equal strict past at t produce exactly the
same world input at t, with the same world and randomness. This is structural
causality of strict-past evaluation, not uniqueness of a coupled evolution. -/
theorem strictPastInput_causal {C Ω E : Type*}
    (world : ℝ → FiniteActionHistory C → Ω → E) (t : ℝ)
    (h k : FiniteActionHistory C) (z : Ω) (he : actionPast t h = actionPast t k) :
    strictPastInput world t h z = strictPastInput world t k z := by
  simp only [strictPastInput, he]

/-- 02.12: the paper's world hypothesis on chronological finite histories,
with time in R>=0. The boundedness quantifier is one AE event
before ALL such histories and finite horizons. Bounds may depend on history,
realization and horizon. No regularity is required on invalid history codes;
physical input sign is separate from this regularity hypothesis. -/
structure CausalWorldHyp {C Ω E : Type*} [MeasurableSpace C] [MeasurableSpace Ω]
    [NormedAddCommGroup E] [MeasurableSpace E]
    (μ : Measure Ω) (filtration : Filtration ℝ≥0 ‹MeasurableSpace Ω›)
    (world : ℝ → FiniteActionHistory C → Ω → E) : Prop where
  joint : Measurable (fun p : (ℝ≥0 × {h : FiniteActionHistory C // ChronologicalHistory h}) × Ω ↦
    strictPastInput world p.1.1 p.1.2.val p.2)
  history_progressive : ∀ T : ℝ≥0,
    Measurable[(inferInstance : MeasurableSpace
      (Set.Iic T × {h : FiniteActionHistory C // ChronologicalHistory h})).prod
      (filtration T)] (fun p : (Set.Iic T ×
        {h : FiniteActionHistory C // ChronologicalHistory h}) × Ω ↦
        strictPastInput world (p.1.1 : ℝ≥0) p.1.2.val p.2)
  common_bound : ∀ᵐ z ∂μ, ∀ h : FiniteActionHistory C, ChronologicalHistory h →
    ∀ H : ℝ, 0 ≤ H →
    ∃ U : ℝ, 0 ≤ U ∧ ∀ t ∈ Icc 0 H, ‖strictPastInput world t h z‖ ≤ U

/-- 02.12: a world satisfying the joint hypothesis gives a Borel measurable
time stream for every fixed chronological finite history and realization,
extended constantly at time zero to negative times.
Together with the common-event local bound this supplies the fixed-history
ODE's input regularity; nonnegative input remains the physical world condition. -/
theorem causalWorld_fixed_history_measurable {C Ω E : Type*}
    [MeasurableSpace C] [MeasurableSpace Ω] [NormedAddCommGroup E] [MeasurableSpace E]
    (μ : Measure Ω) (filtration : Filtration ℝ≥0 ‹MeasurableSpace Ω›)
    (world : ℝ → FiniteActionHistory C → Ω → E) (hw : CausalWorldHyp μ filtration world)
    (h : FiniteActionHistory C) (hh : ChronologicalHistory h) (z : Ω) :
    Measurable (fun t : ℝ ↦ strictPastInput world (max t 0) h z) := by
  have ht : Measurable (fun t : ℝ ↦ (⟨max t 0, le_max_right _ _⟩ : ℝ≥0)) :=
    (measurable_id.max measurable_const).subtype_mk
  exact hw.joint.comp ((ht.prodMk (measurable_const (a := ⟨h, hh⟩))).prodMk
    measurable_const)

end
end MindFormal
