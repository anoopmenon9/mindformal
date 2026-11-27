import MindFormal.Example.PageReductions.PreparationWorld
import MindFormal.Example.PageReductions.RoleCalendar
set_option linter.style.header false

/-! The original R3 wait followed by the supplied novel argument, blank,
name query and latched address copy, on the same causal world interface. -/
namespace MindFormal.PageReductions.Role
noncomputable section
open Set MeasureTheory Page
open scoped NNReal
attribute [local instance] Classical.decEq Classical.propDecidable
variable {N K J : ℕ}

theorem querySlot_joint : Measurable (fun p : ℝ × FiniteActionHistory (Fin N) ↦
    PageFamily.querySlot p.1 p.2) := by
  apply measurable_find
  intro n
  have hn : Measurable (fun p : ℝ × FiniteActionHistory (Fin N) ↦ p.2.val n) :=
    (measurable_pi_apply n).comp (measurable_subtype_coe.comp measurable_snd)
  exact (measurableSet_le measurable_fst hn.fst).union (measurableSet_eq_fun hn.snd
    measurable_const)

theorem firstQueryRole_joint : Measurable (fun p : ℝ × FiniteActionHistory (Fin N) ↦
    PageFamily.firstQueryRole p.1 p.2) := by
  have he : Measurable (fun p : ℝ × FiniteActionHistory (Fin N) ↦
      (p.2.val (PageFamily.querySlot p.1 p.2)).2) :=
    (history_slot_measurable.comp (measurable_snd.prodMk querySlot_joint)).snd
  exact (measurable_of_finite (fun l : Fin N ⊕ Unit ↦ match l with
    | .inl i => some i | .inr _ => none)).comp he

def delayedFamily (P : Flat.Parameters N) (oldStart oldEnd : Fin K → ℝ)
    (oldValue : Fin K → Fin N → ℝ) (newStart newEnd : Fin J → ℝ)
    (newValue : Fin J → Fin N → ℝ) (L : ℝ) (cue : Fin N) (address : Fin N → Fin N)
    (a : ℝ≥0) (t : ℝ) (hist : FiniteActionHistory (Fin N)) : Fin N → ℝ :=
  if t ≤ a then Calendar.menu oldValue (Telling.select (Calendar.slots oldStart oldEnd) t)
  else menu P newValue cue address (Telling.select (Calendar.slots newStart newEnd) (t-a),
    PageFamily.firstQueryRole (a+L) hist,decide (a+L<t))

theorem delayedFamily_measurable (P : Flat.Parameters N) (oldStart oldEnd : Fin K → ℝ)
    (oldValue : Fin K → Fin N → ℝ) (newStart newEnd : Fin J → ℝ)
    (newValue : Fin J → Fin N → ℝ) (L : ℝ) (cue : Fin N) (address : Fin N → Fin N) :
    Measurable (fun p : ℝ≥0 × (ℝ × FiniteActionHistory (Fin N)) ↦
      delayedFamily P oldStart oldEnd oldValue newStart newEnd newValue L cue address p.1 p.2.1
        p.2.2) := by
  have ht : Measurable (fun p : ℝ≥0 × (ℝ × FiniteActionHistory (Fin N)) ↦ p.2.1) :=
    measurable_snd.fst
  have ha : Measurable (fun p : ℝ≥0 × (ℝ × FiniteActionHistory (Fin N)) ↦ (p.1:ℝ)) :=
    measurable_coe_nnreal_real.comp measurable_fst
  have hh : Measurable (fun p : ℝ≥0 × (ℝ × FiniteActionHistory (Fin N)) ↦ p.2.2) :=
    measurable_snd.snd
  apply Measurable.ite (measurableSet_le ht ha)
  · exact (measurable_of_finite (Calendar.menu oldValue)).comp ((Telling.select_measurable
    _).comp ht)
  · apply (measurable_of_finite (menu P newValue cue address)).comp
    apply Measurable.prodMk
    · exact (Telling.select_measurable _).comp (ht.sub ha)
    · apply Measurable.prodMk
      · exact firstQueryRole_joint.comp ((ha.add_const L).prodMk hh)
      · have he : (fun p : ℝ≥0 × (ℝ × FiniteActionHistory (Fin N)) ↦ decide ((p.1:ℝ)+L<p.2.1)) =
            fun p ↦ if (p.1:ℝ)+L<p.2.1 then true else false := by funext p; split_ifs <;> simp_all
        rw [he]
        exact measurable_const.ite (measurableSet_lt (ha.add_const L) ht) measurable_const

theorem delayedFamily_bounds (P : Flat.Parameters N) (oldStart oldEnd : Fin K → ℝ)
    (oldValue : Fin K → Fin N → ℝ) (newStart newEnd : Fin J → ℝ)
    (newValue : Fin J → Fin N → ℝ) (L : ℝ) (cue : Fin N) (address : Fin N → Fin N)
    {U : ℝ} (hσ : P.activity.σ ≤ U)
    (hold : ∀ k i, 0 ≤ oldValue k i ∧ oldValue k i ≤ U)
    (hnew : ∀ k i, 0 ≤ newValue k i ∧ newValue k i ≤ U)
    (a : ℝ≥0) (t : ℝ) (hist : FiniteActionHistory (Fin N)) :
    (0 ≤ delayedFamily P oldStart oldEnd oldValue newStart newEnd newValue L cue address a t hist) ∧
      ‖delayedFamily P oldStart oldEnd oldValue newStart newEnd newValue L cue address a t hist‖
        ≤ U := by
  have hU : 0 ≤ U := P.activity.σ_pos.le.trans hσ
  have hb : ∀ i, 0 ≤ delayedFamily P oldStart oldEnd oldValue newStart newEnd newValue L cue
    address a t hist i ∧
      delayedFamily P oldStart oldEnd oldValue newStart newEnd newValue L cue address a t hist i
        ≤ U := by
    intro i
    unfold delayedFamily menu
    dsimp only
    split_ifs
    · cases hk : Telling.select (Calendar.slots oldStart oldEnd) t with
      | none => simpa [hk,Calendar.menu] using hU
      | some k => simpa [hk,Calendar.menu] using hold k i
    · dsimp only
      split_ifs
      · exact ⟨P.activity.σ_pos.le,hσ⟩
      · exact ⟨le_rfl,hU⟩
    · cases hk : Telling.select (Calendar.slots newStart newEnd) (t-a) with
      | none => simpa [hk,Calendar.menu] using hU
      | some k => simpa [hk,Calendar.menu] using hnew k i
  refine ⟨fun i ↦ (hb i).1,(pi_norm_le_iff_of_nonneg hU).mpr fun i ↦ ?_⟩
  simpa only [Real.norm_eq_abs,abs_of_nonneg (hb i).1] using (hb i).2

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The native zero clock is an admissible choice of τ here. Querying and
copying occur strictly after that clock; all preparatory state is retained. -/
def delayedWorld (P : Flat.Parameters N) (B : EquationGround Ω (Flat.Coord N))
    (τ : Ω → ℝ≥0) (hτ : IsStoppingTime B.filtration (fun ω ↦ (τ ω : WithTop ℝ≥0)))
    (oldStart oldEnd : Fin K → ℝ) (oldValue : Fin K → Fin N → ℝ)
    (newStart newEnd : Fin J → ℝ) (newValue : Fin J → Fin N → ℝ)
    (L : ℝ) (cue : Fin N) (address : Fin N → Fin N) (U : ℝ) (hσ : P.activity.σ ≤ U)
    (hold : ∀ k i, 0 ≤ oldValue k i ∧ oldValue k i ≤ U)
    (hnew : ∀ k i, 0 ≤ newValue k i ∧ newValue k i ≤ U) : ConstructedWorld (Flat.mind P) B :=
  Preparation.continueAt P B τ hτ (delayedFamily P oldStart oldEnd oldValue newStart newEnd
    newValue L cue address)
    (delayedFamily_measurable _ _ _ _ _ _ _ _ _ _)
    (by intro a b t hist ha hb; simp only [delayedFamily,ite_eq_left ha,ite_eq_left hb])
    (fun a t hist ↦ (delayedFamily_bounds P oldStart oldEnd oldValue newStart newEnd newValue L
      cue address
      hσ hold hnew a t hist).1) U (P.activity.σ_pos.le.trans hσ)
    (fun a t hist ↦ (delayedFamily_bounds P oldStart oldEnd oldValue newStart newEnd newValue L
      cue address
      hσ hold hnew a t hist).2)

end
end MindFormal.PageReductions.Role
