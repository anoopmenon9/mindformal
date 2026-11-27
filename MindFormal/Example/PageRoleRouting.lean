import MindFormal.Example.PageRun
set_option linter.style.header false

/-! Strict-past selection of the first query request from the existing record. -/
namespace MindFormal.PageFamily
noncomputable section
open Set MeasureTheory
attribute [local instance] Classical.propDecidable

variable {N : ℕ}

/-- The record is finite, so scanning past the acquisition cut reaches
either its first query request or an empty slot. -/
theorem querySlot_exists (a : ℝ) (h : FiniteActionHistory (Fin N)) :
    ∃ n, a ≤ (h.val n).1 ∨ (h.val n).2 = Sum.inr () := by
  obtain ⟨n,hn⟩ := h.property
  exact ⟨n,Or.inr (congrArg Prod.snd (hn n le_rfl))⟩

/-- A pure selector of an existing slot, with no additional record type. -/
def querySlot (a : ℝ) (h : FiniteActionHistory (Fin N)) : ℕ :=
  Nat.find (querySlot_exists a h)

/-- The copied role is read once from the first post-acquisition request. -/
def firstQueryRole (a : ℝ) (h : FiniteActionHistory (Fin N)) : Option (Fin N) :=
  match (h.val (querySlot a h)).2 with
  | Sum.inl i => some i
  | Sum.inr _ => none

/-- The selector is measurable on the original finite-history space. -/
theorem querySlot_measurable (a : ℝ) : Measurable (querySlot (N := N) a) := by
  apply measurable_find
  intro n
  have he : Measurable fun h : FiniteActionHistory (Fin N) ↦ h.val n :=
    (measurable_pi_apply n).comp measurable_subtype_coe
  exact (measurableSet_le measurable_const he.fst).union
    (measurableSet_eq_fun he.snd measurable_const)

/-- The same selector can be used in the existing finite-menu world builder. -/
theorem firstQueryRole_measurable (a : ℝ) : Measurable (firstQueryRole (N := N) a) := by
  have he : Measurable fun h : FiniteActionHistory (Fin N) ↦ (h.val (querySlot a h)).2 :=
    (history_slot_measurable.comp (measurable_id.prodMk (querySlot_measurable a))).snd
  exact (measurable_of_finite (fun l : Fin N ⊕ Unit ↦ match l with
    | Sum.inl i => some i
    | Sum.inr _ => none)).comp he

/-- A selected request is an occupied original slot between the acquisition
cut and the strict read time. This also covers reads before any query act. -/
theorem firstQueryRole_sound (a s : ℝ) (hist : FiniteActionHistory (Fin N))
    {i : Fin N} (hi : firstQueryRole a (actionPast s hist) = some i) :
    ∃ n τ, hist.val n = (τ, Sum.inl i) ∧ a ≤ τ ∧ τ < s := by
  let n := querySlot a (actionPast s hist)
  have hn := Nat.find_spec (querySlot_exists a (actionPast s hist))
  change a ≤ ((actionPast s hist).val n).1 ∨
    ((actionPast s hist).val n).2 = Sum.inr () at hn
  have hl : ((actionPast s hist).val n).2 = Sum.inl i := by
    unfold firstQueryRole at hi
    change (match ((actionPast s hist).val n).2 with
      | Sum.inl j => some j | Sum.inr _ => none) = some i at hi
    cases he : ((actionPast s hist).val n).2 <;> simp_all
  have hs : (hist.val n).1 < s := by
    by_contra hh
    simp [actionPast, hh, emptyActionSlot] at hl
  have he : (hist.val n).2 = Sum.inl i := by simpa [actionPast, hs] using hl
  refine ⟨n, (hist.val n).1, ?_, ?_, hs⟩
  · rw [← he]
  · simpa [actionPast, hs, he] using hn

theorem firstQueryRole_none (a s : ℝ) (hist : FiniteActionHistory (Fin N))
    (h : ∀ n τ i, hist.val n = (τ, Sum.inl i) → a ≤ τ → s ≤ τ) :
    firstQueryRole a (actionPast s hist) = none := by
  cases he : firstQueryRole a (actionPast s hist) with
  | none => rfl
  | some i =>
    obtain ⟨n,τ,hn,ha,hs⟩ := firstQueryRole_sound a s hist he
    exact False.elim ((not_lt_of_ge (h n τ i hn ha)) hs)

/-- Any actual first request remains the selected role at every later
strict-past read, irrespective of all subsequent acts and their labels. -/
theorem firstQueryRole_latched (a : ℝ) (hist : FiniteActionHistory (Fin N))
    (hc : ChronologicalHistory hist) {n : ℕ} {τ s : ℝ} {i : Fin N}
    (hn : hist.val n = (τ, Sum.inl i)) (ha : a ≤ τ) (hs : τ < s)
    (hfirst : ∀ m r j, hist.val m = (r, Sum.inl j) → a ≤ r → τ ≤ r) :
    firstQueryRole a (actionPast s hist) = some i := by
  have hlabel : (hist.val n).2 = Sum.inl i := congrArg Prod.snd hn
  have hslot : querySlot a (actionPast s hist) = n := by
    apply (Nat.find_eq_iff _).mpr
    constructor
    · left
      simpa [actionPast,hn,hs] using ha
    · intro m hm
      obtain ⟨j,hj⟩ := hc.2.2.1 m n i hm hlabel
      have hmt : (hist.val m).1 < τ := by
        simpa only [hn] using hc.2.1 m n j i hm hj hlabel
      have hma : (hist.val m).1 < a := by
        by_contra hh
        have he : hist.val m = ((hist.val m).1,Sum.inl j) := by
          rw [← hj]
        have hh' := hfirst m (hist.val m).1 j he (le_of_not_gt hh)
        linarith
      simp [actionPast, hmt.trans hs, hj, not_le.mpr hma]
  unfold firstQueryRole
  rw [hslot]
  simp [actionPast,hn,hs]

end
end MindFormal.PageFamily
