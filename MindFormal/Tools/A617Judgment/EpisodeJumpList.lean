import MindFormal.Tools.A617Judgment.EpisodePath
import Mathlib.Topology.Order.Cadlag
set_option linter.style.header false

/-! Finite marked episode paths, including their actual jump update and
one-sided limits. The initial state persists through the entire list. -/
namespace MindFormal.A617Judgment.Episodes.FiniteJumps
noncomputable section
open MeasureTheory Filter Set
open scoped Topology
variable {I : Type*}
abbrev Event (I : Type*) := ℝ × (I → I)

def evolve (initial : I) (events : List (Event I)) : I :=
  events.foldl (fun s e ↦ e.2 s) initial

def through (initial : I) : List (Event I) → ℝ → I
  | [], _ => initial
  | e :: es, t => through (if e.1 ≤ t then e.2 initial else initial) es t

def before (initial : I) : List (Event I) → ℝ → I
  | [], _ => initial
  | e :: es, t => before (if e.1 < t then e.2 initial else initial) es t

theorem through_append (s : I) (a b : List (Event I)) (t : ℝ) :
    through s (a ++ b) t = through (through s a t) b t := by
  induction a generalizing s with
  | nil => rfl
  | cons e a ih => simpa only [List.cons_append,through] using ih _

theorem before_append (s : I) (a b : List (Event I)) (t : ℝ) :
    before s (a ++ b) t = before (before s a t) b t := by
  induction a generalizing s with
  | nil => rfl
  | cons e a ih => simpa only [List.cons_append,before] using ih _

theorem through_all (s : I) (es : List (Event I)) (t : ℝ)
    (h : ∀ e ∈ es, e.1 ≤ t) : through s es t = evolve s es := by
  induction es generalizing s with
  | nil => rfl
  | cons e es ih =>
    simp only [through,ite_eq_left (h e (by simp)),evolve,List.foldl_cons]
    exact ih _ (fun f hf ↦ h f (by simp [hf]))

theorem before_all (s : I) (es : List (Event I)) (t : ℝ)
    (h : ∀ e ∈ es, e.1 < t) : before s es t = evolve s es := by
  induction es generalizing s with
  | nil => rfl
  | cons e es ih =>
    simp only [before,ite_eq_left (h e (by simp)),evolve,List.foldl_cons]
    exact ih _ (fun f hf ↦ h f (by simp [hf]))

theorem through_none (s : I) (es : List (Event I)) (t : ℝ)
    (h : ∀ e ∈ es, t < e.1) : through s es t = s := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    simp only [through,ite_eq_right (not_le.mpr (h e (by simp)))]
    exact ih (fun f hf ↦ h f (by simp [hf]))

theorem before_none (s : I) (es : List (Event I)) (t : ℝ)
    (h : ∀ e ∈ es, t ≤ e.1) : before s es t = s := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    simp only [before,ite_eq_right (not_lt.mpr (h e (by simp)))]
    exact ih (fun f hf ↦ h f (by simp [hf]))

theorem through_zero (s : I) (es : List (Event I))
    (h : ∀ e ∈ es, 0 < e.1) : through s es 0 = s := through_none s es 0 h

/-- The world changes by the mark at the unique event at this time. -/
theorem jump_update (s : I) (a b : List (Event I)) (e : Event I)
    (h : (a ++ e :: b).Pairwise (fun x y ↦ x.1 < y.1)) :
    through s (a ++ e :: b) e.1 = e.2 (before s (a ++ e :: b) e.1) := by
  obtain ⟨_,hb,hab⟩ := List.pairwise_append.1 h
  have ha : ∀ x ∈ a, x.1 < e.1 := fun x hx ↦ hab x hx e (by simp)
  have hb' : ∀ x ∈ b, e.1 < x.1 := (List.pairwise_cons.1 hb).1
  rw [through_append,before_append,through_all s a e.1 (fun x hx ↦ (ha x hx).le),
    before_all s a e.1 ha]
  simp only [through,before,le_refl,ite_true,lt_self_iff_false,ite_false]
  rw [through_none _ b e.1 hb',before_none _ b e.1 (fun x hx ↦ (hb' x hx).le)]

theorem through_congr (s : I) (es : List (Event I)) {t u : ℝ}
    (h : ∀ e ∈ es, (e.1 ≤ t ↔ e.1 ≤ u)) : through s es t = through s es u := by
  induction es generalizing s with
  | nil => rfl
  | cons e es ih =>
    simp only [through]
    simp only [h e (by simp)]
    exact ih _ (fun f hf ↦ h f (by simp [hf]))

theorem through_eq_before (s : I) (es : List (Event I)) {t u : ℝ}
    (h : ∀ e ∈ es, (e.1 ≤ t ↔ e.1 < u)) : through s es t = before s es u := by
  induction es generalizing s with
  | nil => rfl
  | cons e es ih =>
    simp only [through,before]
    simp only [h e (by simp)]
    exact ih _ (fun f hf ↦ h f (by simp [hf]))

theorem right_decisions (es : List (Event I)) (t : ℝ) :
    ∀ᶠ u in 𝓝[>] t, ∀ e ∈ es, (e.1 ≤ u ↔ e.1 ≤ t) := by
  induction es with
  | nil => simp
  | cons e es ih =>
    have he : ∀ᶠ u in 𝓝[>] t, e.1 ≤ u ↔ e.1 ≤ t := by
      by_cases ht : e.1 ≤ t
      · filter_upwards [self_mem_nhdsWithin] with u hu
        exact iff_of_true (ht.trans hu.le) ht
      · have hn : ∀ᶠ u in 𝓝[>] t, u < e.1 :=
          (eventually_lt_nhds (not_le.mp ht)).filter_mono nhdsWithin_le_nhds
        filter_upwards [hn] with u hu
        exact iff_of_false (not_le.mpr hu) ht
    filter_upwards [he,ih] with u hu hi f hf
    rcases List.mem_cons.1 hf with rfl | hf
    · exact hu
    · exact hi f hf

theorem left_decisions (es : List (Event I)) (t : ℝ) :
    ∀ᶠ u in 𝓝[<] t, ∀ e ∈ es, (e.1 ≤ u ↔ e.1 < t) := by
  induction es with
  | nil => simp
  | cons e es ih =>
    have he : ∀ᶠ u in 𝓝[<] t, e.1 ≤ u ↔ e.1 < t := by
      by_cases ht : e.1 < t
      · have hn : ∀ᶠ u in 𝓝[<] t, e.1 < u :=
          (eventually_gt_nhds ht).filter_mono nhdsWithin_le_nhds
        filter_upwards [hn] with u hu
        exact iff_of_true hu.le ht
      · filter_upwards [self_mem_nhdsWithin] with u hu
        exact iff_of_false (not_le.mpr (hu.trans_le (not_lt.mp ht))) ht
    filter_upwards [he,ih] with u hu hi f hf
    rcases List.mem_cons.1 hf with rfl | hf
    · exact hu
    · exact hi f hf

theorem through_cadlag [TopologicalSpace I] (s : I) (es : List (Event I)) :
    IsCadlag (through s es) where
  isRightContinuous t := by
    apply tendsto_const_nhds.congr'
    exact (right_decisions es t).mono fun u hu ↦ (through_congr s es hu).symm
  tendsto_nhdsLT t := by
    refine ⟨before s es t,?_⟩
    apply tendsto_const_nhds.congr'
    exact (left_decisions es t).mono fun u hu ↦ (through_eq_before s es hu).symm

theorem measurable_through [MeasurableSpace I] [Countable I] [MeasurableSingletonClass I]
    (s : I) (es : List (Event I)) : Measurable (through s es) := by
  have hh (es : List (Event I)) (f : ℝ → I) (hf : Measurable f) :
      Measurable (fun t ↦ through (f t) es t) := by
    induction es generalizing f with
    | nil => exact hf
    | cons e es ih =>
      apply ih
      exact Measurable.ite measurableSet_Ici ((measurable_of_countable e.2).comp hf) hf
  exact hh es (fun _ ↦ s) measurable_const

end
end MindFormal.A617Judgment.Episodes.FiniteJumps
