import MindFormal.Example.PageReductions.ZeroPreparation
import MindFormal.Tools.BrownianStopping
set_option linter.style.header false

/-! The R3 schedule can use its native preparation stop. This constructor
uses the existing ConstructedWorld; the family is insensitive to the future
stop while that stop has not yet happened. There is no state reset. -/
namespace MindFormal.PageReductions.Preparation
noncomputable section
open Set MeasureTheory
open scoped NNReal
variable {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}

theorem stoppedTime_measurable (B : EquationGround Ω (Flat.Coord N))
    (τ : Ω → ℝ≥0) (hτ : IsStoppingTime B.filtration (fun ω ↦ (τ ω : WithTop ℝ≥0)))
    (H : ℝ≥0) : Measurable[B.filtration H] (fun ω ↦ min (τ ω) H) := by
  have hm := (hτ.min_const H).measurable_of_le (i := H) (fun ω ↦ min_le_right (τ ω : WithTop ℝ≥0)
    (H : WithTop ℝ≥0))
  have he := hm.untopD 0
  simpa only [← WithTop.coe_min,WithTop.untopD_coe] using he

/-- Primitive family regularity and finite-menu bounds suffice for the
shared-source stopping schedule to be an admitted causal world. -/
def continueAt (P : Flat.Parameters N) (B : EquationGround Ω (Flat.Coord N))
    (τ : Ω → ℝ≥0) (hτ : IsStoppingTime B.filtration (fun ω ↦ (τ ω : WithTop ℝ≥0)))
    (family : ℝ≥0 → ℝ → FiniteActionHistory (Fin N) → Fin N → ℝ)
    (hm : Measurable (fun p : ℝ≥0 × (ℝ × FiniteActionHistory (Fin N)) ↦
      family p.1 p.2.1 p.2.2))
    (hfuture : ∀ (a b : ℝ≥0) t hist, t ≤ (a:ℝ) → t ≤ (b:ℝ) → family a t hist = family b t hist)
    (hn : ∀ a t hist, 0 ≤ family a t hist)
    (U : ℝ) (hU : 0 ≤ U) (hb : ∀ a t hist, ‖family a t hist‖ ≤ U) :
    ConstructedWorld (Flat.mind P) B where
  world := fun t hist ω ↦ family (τ ω) t hist
  causal := {
    joint := by
      exact hm.comp (((BrownianFiltration.measurable_finiteTime hτ).comp measurable_snd).prodMk
        ((measurable_coe_nnreal_real.comp measurable_fst.fst).prodMk
          (actionPast_measurable.comp ((measurable_coe_nnreal_real.comp measurable_fst.fst).prodMk
            (measurable_subtype_coe.comp measurable_fst.snd)))))
    history_progressive := fun H ↦ by
      have hmτ := stoppedTime_measurable B τ hτ H
      let : MeasurableSpace Ω := B.filtration H
      have he : (fun p : (Iic H × {hist : FiniteActionHistory (Fin N) // ChronologicalHistory
        hist}) × Ω ↦
          strictPastInput (fun t hist ω ↦ family (τ ω) t hist) (p.1.1:ℝ≥0) p.1.2.val p.2) =
          fun p ↦ family (min (τ p.2) H) (p.1.1:ℝ≥0)
            (actionPast (p.1.1:ℝ≥0) p.1.2.val) := by
        funext p
        change family (τ p.2) _ _ = _
        by_cases ht : τ p.2 ≤ H
        · rw [min_eq_left ht]
        · rw [min_eq_right (le_of_not_ge ht)]
          exact hfuture _ _ _ _ (by exact_mod_cast p.1.1.property.trans (le_of_not_ge ht))
            (by exact_mod_cast p.1.1.property)
      rw [he]
      exact hm.comp ((hmτ.comp measurable_snd).prodMk
        ((measurable_coe_nnreal_real.comp (measurable_subtype_coe.comp measurable_fst.fst)).prodMk
          (actionPast_measurable.comp
            ((measurable_coe_nnreal_real.comp (measurable_subtype_coe.comp
              measurable_fst.fst)).prodMk
              (measurable_subtype_coe.comp measurable_fst.snd)))))
    common_bound := Filter.Eventually.of_forall fun _ _ _ _ _ ↦ ⟨U,hU,fun _ _ ↦ hb _ _ _⟩ }
  nonnegative := fun _ _ _ _ _ ↦ hn _ _ _
  off_sensed := fun _ _ _ _ _ i hi ↦ False.elim (hi (Finset.mem_univ i))

/-- The stopped schedule reads exactly its chosen family's strict past;
the preparation clock has not inspected a proposed query answer. -/
theorem continueAt_read (P : Flat.Parameters N) (B : EquationGround Ω (Flat.Coord N))
    (τ : Ω → ℝ≥0) (hτ : IsStoppingTime B.filtration (fun ω ↦ (τ ω : WithTop ℝ≥0)))
    (family : ℝ≥0 → ℝ → FiniteActionHistory (Fin N) → Fin N → ℝ)
    (hm : Measurable (fun p : ℝ≥0 × (ℝ × FiniteActionHistory (Fin N)) ↦ family p.1 p.2.1 p.2.2))
    (hfuture : ∀ (a b : ℝ≥0) t hist, t ≤ (a:ℝ) → t ≤ (b:ℝ) → family a t hist = family b t hist)
    (hn : ∀ a t hist, 0 ≤ family a t hist) (U : ℝ) (hU : 0 ≤ U)
    (hb : ∀ a t hist, ‖family a t hist‖ ≤ U)
    (t : ℝ) (hist : FiniteActionHistory (Fin N)) (ω : Ω) :
    strictPastInput (continueAt P B τ hτ family hm hfuture hn U hU hb).world t hist ω =
      family (τ ω) t (actionPast t hist) := rfl

end
end MindFormal.PageReductions.Preparation
