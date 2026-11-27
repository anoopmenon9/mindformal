import MindFormal.Example.PageReductions.TellingQuery
import MindFormal.Example.PageRoleRouting
set_option linter.style.header false

/-! The original role/address interface: a prescribed finite acquisition
calendar, then a name cue, then the literal in the first requested slot.
Both role ports use the same operation and later acts cannot revise it. -/
namespace MindFormal.PageReductions.Role
noncomputable section
open Set MeasureTheory Page
open scoped NNReal
attribute [local instance] Classical.decEq Classical.propDecidable
variable {N K : ℕ}

abbrev Mode (N K : ℕ) := Option (Fin K) × Option (Fin N) × Bool

def menu (P : Flat.Parameters N) (v : Fin K → Fin N → ℝ)
    (cue : Fin N) (address : Fin N → Fin N) (m : Mode N K) (i : Fin N) : ℝ :=
  if m.2.2 then
    if i = (m.2.1.elim cue address) then P.activity.σ else 0
  else Calendar.menu v m.1 i

def select (a b : Fin K → ℝ) (T : ℝ) (t : ℝ)
    (hist : FiniteActionHistory (Fin N)) : Mode N K :=
  (Telling.select (Calendar.slots a b) t,PageFamily.firstQueryRole T hist,decide (T<t))

theorem select_measurable (a b : Fin K → ℝ) (T : ℝ) :
    Measurable (Function.uncurry (select (N := N) a b T)) := by
  apply Measurable.prodMk
  · exact (Telling.select_measurable _).comp measurable_fst
  apply Measurable.prodMk
  · exact (PageFamily.firstQueryRole_measurable T).comp measurable_snd
  have he : (fun p : ℝ × FiniteActionHistory (Fin N) ↦ decide (T<p.1)) =
      fun p ↦ if T<p.1 then true else false := by
    funext p
    split_ifs <;> simp_all
  rw [he]
  exact measurable_const.ite (measurableSet_lt measurable_const measurable_fst) measurable_const

theorem menu_nonneg (P : Flat.Parameters N) (v : Fin K → Fin N → ℝ)
    (hv : ∀ k, 0 ≤ v k) (cue : Fin N) (address : Fin N → Fin N) (m : Mode N K) :
    0 ≤ menu P v cue address m := by
  intro i
  unfold menu
  split_ifs
  · exact P.activity.σ_pos.le
  · rfl
  · cases hm : m.1 with
    | none => simp [Calendar.menu]
    | some k => simpa [Calendar.menu,hm] using hv k i

variable {Ω : Type*} [MeasurableSpace Ω]

def world (P : Flat.Parameters N) (B : EquationGround Ω (Flat.Coord N))
    (a b : Fin K → ℝ) (v : Fin K → Fin N → ℝ) (hv : ∀ k, 0 ≤ v k)
    (T : ℝ) (cue : Fin N) (address : Fin N → Fin N) : ConstructedWorld (Flat.mind P) B :=
  Flat.world P B
    (fun k ↦ menu P v cue address ((Fintype.equivFin (Mode N K)).symm k))
    (fun _ ↦ menu_nonneg P v hv cue address _)
    (fun t hist ↦ Fintype.equivFin (Mode N K) (select a b T t hist))
    ((measurable_of_finite _).comp (select_measurable a b T))

theorem world_read (P : Flat.Parameters N) (B : EquationGround Ω (Flat.Coord N))
    (a b : Fin K → ℝ) (v : Fin K → Fin N → ℝ) (hv : ∀ k, 0 ≤ v k)
    (T : ℝ) (cue : Fin N) (address : Fin N → Fin N)
    (t : ℝ) (hist : FiniteActionHistory (Fin N)) (ω : Ω) :
    strictPastInput (world P B a b v hv T cue address).world t hist ω =
      menu P v cue address (select a b T t (actionPast t hist)) := by
  change menu P v cue address ((Fintype.equivFin (Mode N K)).symm
    (Fintype.equivFin (Mode N K) (select a b T t (actionPast t hist)))) = _
  rw [Equiv.symm_apply_apply]

theorem world_training (P : Flat.Parameters N) (B : EquationGround Ω (Flat.Coord N))
    (a b : Fin K → ℝ) (v : Fin K → Fin N → ℝ) (hv : ∀ k, 0 ≤ v k)
    (hab : ∀ k, a k ≤ b k)
    (hdis : Pairwise fun k l ↦ Disjoint (Ioc (a k) (b k)) (Ioc (a l) (b l)))
    (T : ℝ) (cue : Fin N) (address : Fin N → Fin N)
    {t : ℝ} (ht : t ≤ T) (hist : FiniteActionHistory (Fin N)) (ω : Ω) :
    strictPastInput (world P B a b v hv T cue address).world t hist ω =
      stepSignal (pulseCut a b) (pulseJump v) t := by
  rw [world_read]
  simp only [select, decide_eq_false (not_lt.mpr ht)]
  exact Calendar.selected_display a b v hab hdis t

theorem world_query_bound (P : Flat.Parameters N) (B : EquationGround Ω (Flat.Coord N))
    (a b : Fin K → ℝ) (v : Fin K → Fin N → ℝ) (hv : ∀ k, 0 ≤ v k)
    (T : ℝ) (cue : Fin N) (address : Fin N → Fin N)
    {t : ℝ} (ht : T < t) (hist : FiniteActionHistory (Fin N)) (ω : Ω) (i : Fin N) :
    strictPastInput (world P B a b v hv T cue address).world t hist ω i ≤ P.activity.σ := by
  rw [world_read]
  simp only [menu,select,decide_eq_true ht,↓reduceIte]
  split_ifs <;> linarith [P.activity.σ_pos]

theorem world_cue (P : Flat.Parameters N) (B : EquationGround Ω (Flat.Coord N))
    (a b : Fin K → ℝ) (v : Fin K → Fin N → ℝ) (hv : ∀ k, 0 ≤ v k)
    (T : ℝ) (cue : Fin N) (address : Fin N → Fin N)
    {t : ℝ} (ht : T < t) (hist : FiniteActionHistory (Fin N)) (ω : Ω)
    (hbefore : ∀ n τ i, hist.val n = (τ, Sum.inl i) → T ≤ τ → t ≤ τ) :
    strictPastInput (world P B a b v hv T cue address).world t hist ω =
      fun i ↦ if i = cue then P.activity.σ else 0 := by
  rw [world_read]
  funext i
  simp only [menu,select,decide_eq_true ht,↓reduceIte,
    PageFamily.firstQueryRole_none T t hist hbefore,Option.elim_none]

theorem world_copy (P : Flat.Parameters N) (B : EquationGround Ω (Flat.Coord N))
    (a b : Fin K → ℝ) (v : Fin K → Fin N → ℝ) (hv : ∀ k, 0 ≤ v k)
    (T : ℝ) (cue : Fin N) (address : Fin N → Fin N)
    (hist : FiniteActionHistory (Fin N)) (ω : Ω) (hc : ChronologicalHistory hist)
    {n : ℕ} {τ t : ℝ} {role : Fin N} (hn : hist.val n = (τ, Sum.inl role))
    (hT : T ≤ τ) (ht : τ < t)
    (hfirst : ∀ m s i, hist.val m = (s, Sum.inl i) → T ≤ s → τ ≤ s) :
    strictPastInput (world P B a b v hv T cue address).world t hist ω =
      fun i ↦ if i = address role then P.activity.σ else 0 := by
  rw [world_read]
  funext i
  simp only [menu,select,decide_eq_true (hT.trans_lt ht),↓reduceIte,
    PageFamily.firstQueryRole_latched T hist hc hn hT ht hfirst,Option.elim_some]

end
end MindFormal.PageReductions.Role
