import MindFormal.Example.PageReductions.DelayedRoleWorld
set_option linter.style.header false

/-! The stopped TR3 world follows the prescribed old calendar, then the
novel calendar, and exposes the same two literal-copy operations. -/
namespace MindFormal.PageReductions.Role
noncomputable section
open Set MeasureTheory Page
open scoped NNReal
variable {Ω : Type*} [MeasurableSpace Ω] {N K J : ℕ}
    (P : Flat.Parameters N) (B : EquationGround Ω (Flat.Coord N))
    (τ : Ω → ℝ≥0) (hτ : IsStoppingTime B.filtration (fun ω ↦ (τ ω : WithTop ℝ≥0)))
    (oldStart oldEnd : Fin K → ℝ) (oldValue : Fin K → Fin N → ℝ)
    (newStart newEnd : Fin J → ℝ) (newValue : Fin J → Fin N → ℝ)
    (L : ℝ) (cue : Fin N) (address : Fin N → Fin N) (U : ℝ) (hσ : P.activity.σ ≤ U)
    (hold : ∀ k i, 0 ≤ oldValue k i ∧ oldValue k i ≤ U)
    (hnew : ∀ k i, 0 ≤ newValue k i ∧ newValue k i ≤ U)
local notation "W" => delayedWorld P B τ hτ oldStart oldEnd oldValue newStart newEnd newValue L
  cue address U hσ hold hnew

theorem delayed_read (t : ℝ) (hist : FiniteActionHistory (Fin N)) (ω : Ω) :
    strictPastInput (W).world t hist ω =
      delayedFamily P oldStart oldEnd oldValue newStart newEnd newValue L cue address
        (τ ω) t (actionPast t hist) := rfl

theorem delayed_prefix (t : ℝ) (hist hist' : FiniteActionHistory (Fin N)) (ω : Ω)
    (ht : t ≤ τ ω) :
    strictPastInput (W).world t hist ω =
      strictPastInput (Calendar.world P B oldStart oldEnd oldValue (fun k i ↦ (hold k
        i).1)).world t hist' ω := by
  change (if t ≤ (τ ω:ℝ) then _ else _) = _
  rw [ite_eq_left ht]
  change Calendar.menu oldValue (Telling.select (Calendar.slots oldStart oldEnd) t) =
    Calendar.menu oldValue ((Fintype.equivFin (Option (Fin K))).symm
      (Fintype.equivFin (Option (Fin K)) (Telling.select (Calendar.slots oldStart oldEnd) t)))
  rw [Equiv.symm_apply_apply]

theorem delayed_loading (hab : ∀ k, newStart k ≤ newEnd k)
    (hdis : Pairwise fun k l ↦ Disjoint (Ioc (newStart k) (newEnd k)) (Ioc (newStart l) (newEnd l)))
    (t : ℝ) (hist : FiniteActionHistory (Fin N)) (ω : Ω)
    (ht : (τ ω : ℝ) < t) (hL : t ≤ (τ ω : ℝ) + L) :
    strictPastInput (W).world t hist ω =
      stepSignal (pulseCut newStart newEnd) (pulseJump newValue) (t-τ ω) := by
  rw [delayed_read]
  simp only [delayedFamily, ite_eq_right (not_le.mpr ht), decide_eq_false (not_lt.mpr hL)]
  exact Calendar.selected_display newStart newEnd newValue hab hdis _

theorem delayed_query_bound (hL : 0 ≤ L) (t : ℝ) (hist : FiniteActionHistory (Fin N)) (ω : Ω)
    (ht : (τ ω : ℝ) + L < t) (i : Fin N) : strictPastInput (W).world t hist ω i ≤ P.activity.σ := by
  rw [delayed_read]
  simp only [delayedFamily,ite_eq_right (by linarith : ¬ t ≤ (τ ω:ℝ)),menu,decide_eq_true
    ht,↓reduceIte]
  split_ifs <;> linarith [P.activity.σ_pos]

theorem delayed_cue (hL : 0 ≤ L) (t : ℝ) (hist : FiniteActionHistory (Fin N)) (ω : Ω)
    (ht : (τ ω : ℝ) + L < t)
    (hbefore : ∀ n s i, hist.val n = (s, Sum.inl i) → (τ ω : ℝ) + L ≤ s → t ≤ s) :
    strictPastInput (W).world t hist ω = fun i ↦ if i = cue then P.activity.σ else 0 := by
  rw [delayed_read]
  funext i
  simp only [delayedFamily,ite_eq_right (by linarith : ¬ t ≤ (τ ω:ℝ)),menu,decide_eq_true
    ht,↓reduceIte,
    PageFamily.firstQueryRole_none ((τ ω:ℝ)+L) t hist hbefore,Option.elim_none]
  rfl

theorem delayed_copy (hL : 0 ≤ L) (hist : FiniteActionHistory (Fin N)) (ω : Ω)
    (hh : ChronologicalHistory hist) {n : ℕ} {s t : ℝ} {role : Fin N}
    (hn : hist.val n = (s, Sum.inl role)) (hs : (τ ω : ℝ) + L ≤ s) (ht : s < t)
    (hfirst : ∀ m r i, hist.val m = (r, Sum.inl i) → (τ ω : ℝ) + L ≤ r → s ≤ r) :
    strictPastInput (W).world t hist ω = fun i ↦ if i = address role then P.activity.σ else 0 := by
  rw [delayed_read]
  funext i
  simp only [delayedFamily,ite_eq_right (by linarith : ¬ t ≤ (τ ω:ℝ)),menu,decide_eq_true
    (hs.trans_lt ht),
    ↓reduceIte,PageFamily.firstQueryRole_latched ((τ ω:ℝ)+L) hist hh hn hs ht
      hfirst,Option.elim_some]
  rfl

end
end MindFormal.PageReductions.Role
