import MindFormal.Example.PageReductions.TellingCalendar
import MindFormal.Equations.FinitePulses
set_option linter.style.header false

/-! Source-specific finite prescribed calendars over the existing world.
The shared pulse algebra is imported, including target and variation facts. -/
namespace MindFormal.PageReductions.Calendar
noncomputable section
open Set MeasureTheory Page
open scoped NNReal
attribute [local instance] Classical.decEq Classical.propDecidable

theorem select_none {K : ℕ} (L : List (ℝ × ℝ × Fin K)) {t : ℝ}
    (h : ∀ a ∈ L, ¬(a.1 < t ∧ t ≤ a.2.1)) : Telling.select L t = none := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    rw [Telling.select, ite_eq_right (h a (by simp))]
    exact ih (fun b hb ↦ h b (by simp [hb]))

def slots {K : ℕ} (a b : Fin K → ℝ) : List (ℝ × ℝ × Fin K) :=
  Finset.univ.toList.map (fun k ↦ (a k,b k,k))

def menu {K N : ℕ} (v : Fin K → Fin N → ℝ) : Option (Fin K) → Fin N → ℝ
  | none => 0
  | some k => v k

theorem selected_display {K N : ℕ} (a b : Fin K → ℝ) (v : Fin K → Fin N → ℝ)
    (hab : ∀ k, a k ≤ b k)
    (hdis : Pairwise fun k l ↦ Disjoint (Ioc (a k) (b k)) (Ioc (a l) (b l))) (t : ℝ) :
    menu v (Telling.select (slots a b) t) = stepSignal (pulseCut a b) (pulseJump v) t := by
  by_cases ht : ∃ k, t ∈ Ioc (a k) (b k)
  · obtain ⟨k, hk⟩ := ht
    have hm : (a k,b k,k) ∈ slots a b := by
      simp only [slots, List.mem_map, Finset.mem_toList, Finset.mem_univ, true_and]
      exact ⟨k,rfl⟩
    have he := Telling.select_of_unique (slots a b) hm hk (by
      intro c hc hct
      obtain ⟨l,_,rfl⟩ := List.mem_map.mp hc
      by_contra hne
      exact Set.disjoint_left.mp (hdis hne) hct hk)
    rw [he, menu, pulse_value a b v hab hdis hk]
  · have hn : ∀ k, t ∉ Ioc (a k) (b k) := by simpa using ht
    rw [select_none (slots a b) (by
      intro c hc
      obtain ⟨k,_,rfl⟩ := List.mem_map.mp hc
      exact hn k), menu, pulse_zero a b v hab hn]

variable {Ω : Type*} [MeasurableSpace Ω] {N K : ℕ}

/-- A finite prescribed source calendar, with strict-past act-ignoring input. -/
def world (P : Flat.Parameters N) (G : EquationGround Ω (Flat.Coord N))
    (a b : Fin K → ℝ) (v : Fin K → Fin N → ℝ) (hv : ∀ k, 0 ≤ v k) :
    ConstructedWorld (Flat.mind P) G :=
  Flat.world P G (menu v ∘ (Fintype.equivFin (Option (Fin K))).symm)
    (fun k i ↦ by
      cases h : (Fintype.equivFin (Option (Fin K))).symm k with
      | none => simp [h, menu]
      | some j =>
          change (0:ℝ) ≤ menu v ((Fintype.equivFin (Option (Fin K))).symm k) i
          rw [h]
          exact hv j i)
    (fun t _ ↦ Fintype.equivFin (Option (Fin K)) (Telling.select (slots a b) t))
    ((measurable_of_finite _).comp ((Telling.select_measurable _).comp measurable_fst))

theorem world_read (P : Flat.Parameters N) (G : EquationGround Ω (Flat.Coord N))
    (a b : Fin K → ℝ) (v : Fin K → Fin N → ℝ) (hv : ∀ k, 0 ≤ v k)
    (hab : ∀ k, a k ≤ b k)
    (hdis : Pairwise fun k l ↦ Disjoint (Ioc (a k) (b k)) (Ioc (a l) (b l)))
    (t : ℝ) (hist : FiniteActionHistory (Fin N)) (ω : Ω) :
    strictPastInput (world P G a b v hv).world t hist ω =
      stepSignal (pulseCut a b) (pulseJump v) t := by
  change menu v ((Fintype.equivFin (Option (Fin K))).symm
    (Fintype.equivFin (Option (Fin K)) (Telling.select (slots a b) t))) = _
  rw [Equiv.symm_apply_apply]
  exact selected_display a b v hab hdis t

/-- Every coefficient target is computed from the original calendar.
This discharges the reference-target hold used by T2 and A5. -/
theorem world_target (P : Flat.Parameters N) (G : EquationGround Ω (Flat.Coord N))
    (a b : Fin K → ℝ) (v : Fin K → Fin N → ℝ) (hv : ∀ k, 0 ≤ v k)
    (hab : ∀ k, a k ≤ b k)
    (hdis : Pairwise fun k l ↦ Disjoint (Ioc (a k) (b k)) (Ioc (a l) (b l)))
    (t : ℝ) (hist : FiniteActionHistory (Fin N)) (ω : Ω) :
    normalizedTarget P.activity.σ P.activity.g
        (strictPastInput (world P G a b v hv).world t hist ω) =
      stepSignal (pulseCut a b)
        (pulseJump (fun k ↦ normalizedTarget P.activity.σ P.activity.g (v k))) t := by
  rw [world_read P G a b v hv hab hdis]
  exact pulse_model a b v P.activity.g_pos.le hab hdis t

end
end MindFormal.PageReductions.Calendar
