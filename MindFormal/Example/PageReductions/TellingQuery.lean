import MindFormal.Example.PageReductions.Calendar
import MindFormal.Example.PageReductions.WordCalendar
set_option linter.style.header false

/-! The prescribed original telling calendar followed by the p-only query. -/
namespace MindFormal.PageReductions.Telling
noncomputable section
open Set MeasureTheory Page
open scoped NNReal
attribute [local instance] Classical.decEq Classical.propDecidable

def calendarStart {n : ℕ} (d b : ℝ) (k : Fin (n * 4)) : ℝ :=
  slot d b (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2

def calendarEnd {n : ℕ} (d b : ℝ) (k : Fin (n * 4)) : ℝ := calendarStart d b k+d

def calendarValue {n N : ℕ} (names : Fin 4 ↪ Fin N) (U : ℝ)
    (k : Fin (n * 4)) : Fin N → ℝ := menu names U (some (finProdFinEquiv.symm k).2)

theorem calendar_order {n : ℕ} {d b : ℝ} (hd : 0 ≤ d) (k : Fin (n * 4)) :
    calendarStart d b k ≤ calendarEnd d b k := le_add_of_nonneg_right hd

theorem calendar_nonneg {n : ℕ} {d b : ℝ} (hd : 0 ≤ d) (hb : 0 ≤ b)
    (k : Fin (n * 4)) : 0 ≤ calendarStart d b k := by
  unfold calendarStart slot cycle
  positivity

theorem calendar_disjoint {n : ℕ} {d b : ℝ} (hd : 0 < d) (hb : 0 ≤ b) :
    Pairwise fun j k : Fin (n*4) ↦ Disjoint
      (Ioc (calendarStart d b j) (calendarEnd d b j))
      (Ioc (calendarStart d b k) (calendarEnd d b k)) := by
  intro j k hjk
  apply Set.disjoint_left.mpr
  intro t hj hk
  have he := slot_unique hd hb hj hk
  have hp : finProdFinEquiv.symm j = finProdFinEquiv.symm k :=
    Prod.ext (Fin.ext he.1) he.2
  exact hjk (finProdFinEquiv.symm.injective hp)

theorem calendar_bounds {n N : ℕ} (names : Fin 4 ↪ Fin N) {U : ℝ} (hU : 0 ≤ U)
    (k : Fin (n * 4)) (i : Fin N) :
    0 ≤ calendarValue names U k i ∧ calendarValue names U k i ≤ U := by
  simp only [calendarValue,menu]
  split_ifs <;> exact ⟨by linarith,by linarith⟩

/-- The original n-cycle training horizon includes all four words and
all n charged blanks; no trailing word is silently truncated. -/
theorem calendar_complete {n : ℕ} {d b : ℝ} (hd : 0 ≤ d) (hb : 0 ≤ b)
    (k : Fin (n * 4)) : calendarEnd d b k ≤ n*cycle d b := by
  let kr := finProdFinEquiv.symm k
  have hkn : (kr.1.val:ℝ)+1 ≤ n := by exact_mod_cast kr.1.isLt
  have hr : (kr.2.val:ℝ)+1 ≤ 4 := by exact_mod_cast kr.2.isLt
  have hC : 0 ≤ cycle d b := by unfold cycle; positivity
  have he := mul_le_mul_of_nonneg_right hkn hC
  have hf := mul_le_mul_of_nonneg_right hr hd
  change kr.1.val*cycle d b+kr.2.val*d+d ≤ n*cycle d b
  unfold cycle at he ⊢
  nlinarith

/-- The original single-word plateau has its printed a, with every other
content in the complete pool still present. -/
theorem calendar_target {n N : ℕ} (P : Flat.Parameters N) (names : Fin 4 ↪ Fin N)
    {U : ℝ} (ha : 0 < U / (P.activity.σ + U) - P.activity.g) (k : Fin (n * 4)) (i : Fin N) :
    normalizedTarget P.activity.σ P.activity.g (calendarValue names U k) i =
      if i = names (finProdFinEquiv.symm k).2 then U/(P.activity.σ+U)-P.activity.g else 0 :=
  Fading.membership_target P.activity.g_pos.le ha _ _

variable {Ω : Type*} [MeasurableSpace Ω] {N K : ℕ}

/-- A finite display followed by a sustained instruction query. The world
ignores acts, exactly as in TR1; positivity and causality are constructed. -/
def queryWorld (P : Flat.Parameters N) (B : EquationGround Ω (Flat.Coord N))
    (a b : Fin K → ℝ) (v : Fin K → Fin N → ℝ) (hv : ∀ k, 0 ≤ v k)
    (T : ℝ) (p : Fin N) : ConstructedWorld (Flat.mind P) B :=
  Flat.world P B
    (fun k i ↦ let m := (Fintype.equivFin (Option (Fin K) × Bool)).symm k
      if m.2 then (if i = p then P.activity.σ else 0) else Calendar.menu v m.1 i)
    (by
      intro k i
      have hσ := P.activity.σ_pos.le
      dsimp only
      split_ifs
      · exact hσ
      · exact le_rfl
      · cases he : ((Fintype.equivFin (Option (Fin K) × Bool)).symm k).1 with
        | none => simp [Calendar.menu]
        | some j => simpa only [he,Calendar.menu] using hv j i)
    (fun t _ ↦ Fintype.equivFin (Option (Fin K) × Bool)
      (select (Calendar.slots a b) t,decide (T < t)))
    (by
      apply (measurable_of_finite _).comp
      apply Measurable.prodMk
      · exact (select_measurable _).comp measurable_fst
      · have he : (fun p : ℝ × FiniteActionHistory (Fin N) ↦ decide (T < p.1)) =
            fun p ↦ if T < p.1 then true else false := by
          funext p
          split_ifs <;> simp_all
        rw [he]
        exact measurable_const.ite (measurableSet_lt measurable_const measurable_fst)
          measurable_const)

theorem queryWorld_training (P : Flat.Parameters N) (B : EquationGround Ω (Flat.Coord N))
    (a b : Fin K → ℝ) (v : Fin K → Fin N → ℝ) (hv : ∀ k, 0 ≤ v k)
    (hab : ∀ k, a k ≤ b k)
    (hdis : Pairwise fun k l ↦ Disjoint (Ioc (a k) (b k)) (Ioc (a l) (b l)))
    (T : ℝ) (p : Fin N) {t : ℝ} (ht : t ≤ T) (hist : FiniteActionHistory (Fin N)) (ω : Ω) :
    strictPastInput (queryWorld P B a b v hv T p).world t hist ω =
      stepSignal (pulseCut a b) (pulseJump v) t := by
  change (fun i ↦ if ((Fintype.equivFin (Option (Fin K) × Bool)).symm
    (Fintype.equivFin (Option (Fin K) × Bool)
      (select (Calendar.slots a b) t,decide (T<t)))).2 then
        (if i = p then P.activity.σ else 0) else Calendar.menu v
          ((Fintype.equivFin (Option (Fin K) × Bool)).symm
            (Fintype.equivFin (Option (Fin K) × Bool)
              (select (Calendar.slots a b) t,decide (T<t)))).1 i) = _
  simp only [Equiv.symm_apply_apply,decide_eq_false (not_lt.mpr ht),Bool.false_eq_true,
    ↓reduceIte]
  exact Calendar.selected_display a b v hab hdis t

theorem queryWorld_query (P : Flat.Parameters N) (B : EquationGround Ω (Flat.Coord N))
    (a b : Fin K → ℝ) (v : Fin K → Fin N → ℝ) (hv : ∀ k, 0 ≤ v k)
    (T : ℝ) (p : Fin N) {t : ℝ} (ht : T < t) (hist : FiniteActionHistory (Fin N)) (ω : Ω) :
    strictPastInput (queryWorld P B a b v hv T p).world t hist ω =
      fun i ↦ if i = p then P.activity.σ else 0 := by
  change (fun i ↦ if ((Fintype.equivFin (Option (Fin K) × Bool)).symm
    (Fintype.equivFin (Option (Fin K) × Bool)
      (select (Calendar.slots a b) t,decide (T<t)))).2 then
        (if i = p then P.activity.σ else 0) else Calendar.menu v
          ((Fintype.equivFin (Option (Fin K) × Bool)).symm
            (Fintype.equivFin (Option (Fin K) × Bool)
              (select (Calendar.slots a b) t,decide (T<t)))).1 i) = _
  simp only [Equiv.symm_apply_apply,decide_eq_true ht,↓reduceIte]

end
end MindFormal.PageReductions.Telling
