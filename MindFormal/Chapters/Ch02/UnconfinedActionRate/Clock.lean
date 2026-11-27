import MindFormal.Example.UnconfinedLearning.Construction
import MindFormal.Tools.RefractoryOccupation
set_option linter.style.header false

/-! Source-specific identification of V's finite records with the existing
singleton sign recursion. All endpoints remain closed. -/
namespace MindFormal.UnconfinedActionRate
noncomputable section
open Set MeasureTheory
open scoped NNReal
attribute [local instance] Classical.decEq Classical.propDecidable

theorem search_before {g v : ℝ → Fin 1 → ℝ} {r H : ℝ}
    (s : NativeSearch g v r H) {t : ℝ} (ht : t ≤ H) :
    (∃ a i, s.event = some (a,i) ∧ a ≤ t) ↔
      ∃ a, r ≤ a ∧ a ≤ t ∧ ∃ i, 0 ≤ g a i := by
  constructor
  · rintro ⟨a,i,he,hat⟩
    have ha := s.attained a i he
    exact ⟨a,ha.1,hat,i,ha.2.2⟩
  · rintro ⟨a,hra,hat,i,hgi⟩
    cases he : s.event with
    | none => exact False.elim (not_lt_of_ge hgi (s.deferred he a ⟨hra,hat.trans ht⟩ i))
    | some p =>
      refine ⟨p.1,p.2,rfl,le_of_not_gt fun hta ↦ ?_⟩
      exact not_lt_of_ge hgi (s.earliest p.1 p.2 he a hra (hat.trans_lt hta) i)

theorem search_before_sign {g v : ℝ → Fin 1 → ℝ} {r H : ℝ}
    (s : NativeSearch g v r H) (hr : 0 ≤ r) (x : ℝ≥0 → ℝ)
    (hg : ∀ t, 0 ≤ t → ∀ i, 0 ≤ g t i ↔ 0 ≤ x t.toNNReal)
    (t : ℝ≥0) (ht : (t : ℝ) ≤ H) :
    (∃ a i, s.event = some (a,i) ∧ a ≤ t) ↔
      ∃ u : ℝ≥0, u ≤ t ∧ r ≤ u ∧ 0 ≤ x u := by
  rw [search_before s ht]
  constructor
  · rintro ⟨a,hra,hat,i,hgi⟩
    have ha : 0 ≤ a := hr.trans hra
    refine ⟨⟨a,ha⟩,hat,hra,?_⟩
    have he : a.toNNReal = ⟨a,ha⟩ := NNReal.eq (Real.coe_toNNReal a ha)
    simpa only [he] using (hg a ha i).mp hgi
  · rintro ⟨u,hut,hru,hx⟩
    exact ⟨u,hru,hut,0,(hg u u.coe_nonneg 0).mpr (by simpa using hx)⟩

/-- The finite native first-hit rule gives exactly the same indices as
the all-future sign clock. The proof includes terminal deferral. -/
theorem schedule_before_sign {g v : ℝ → Fin 1 → ℝ} (H : ℝ≥0)
    (s : NativeSchedule g v H 2) (x : ℝ≥0 → ℝ) (hc : Continuous x)
    (hg : ∀ t, 0 ≤ t → ∀ i, 0 ≤ g t i ↔ 0 ≤ x t.toNNReal) :
    ∀ j, ∀ (t : ℝ≥0) (_ht : t ≤ H),
      (∃ a i, (s.search j).event = some (a,i) ∧ a ≤ t) ↔
        RefractoryOccupation.event x 2 j ≤ t := by
  intro j
  induction j with
  | zero =>
    intro t ht
    change _ ↔ nativeTime (fun u (_ : Unit) (_ : Unit) ↦ x u)
      (fun _ ↦ (0 : WithTop ℝ≥0)) () ≤ t
    rw [nativeTime_le_iff (fun _ ↦ hc) t]
    constructor
    · intro he
      obtain ⟨u,hut,_,hxu⟩ := (search_before_sign (s.search 0)
        (s.initial_release.symm ▸ le_rfl) x hg t ht).mp he
      exact ⟨u,hut,bot_le,(),hxu⟩
    · rintro ⟨u,hut,_,_,hxu⟩
      exact (search_before_sign (s.search 0)
        (s.initial_release.symm ▸ le_rfl) x hg t ht).mpr
          ⟨u,hut,by simpa only [s.initial_release] using u.coe_nonneg,hxu⟩
  | succ j ih =>
    intro t ht
    cases he : (s.search j).event with
    | none =>
      constructor
      · rintro ⟨a,i,ha,_⟩
        rw [s.terminal j he] at ha
        cases ha
      · intro hn
        have hp : RefractoryOccupation.event x 2 j ≤ t :=
          (RefractoryOccupation.event_monotone hc 2 (Nat.le_succ j)).trans hn
        obtain ⟨a,i,ha,_⟩ := (ih t ht).mpr hp
        rw [he] at ha
        cases ha
    | some p =>
      have hp0 : 0 ≤ p.1 := le_trans (by positivity : (0:ℝ) ≤ j*2)
        (native_event_time_lower s j p.1 p.2 he)
      let pn : ℝ≥0 := ⟨p.1,hp0⟩
      have hpH : pn ≤ H := ((s.search j).attained p.1 p.2 he).2.1
      have hlep : RefractoryOccupation.event x 2 j ≤ pn :=
        (ih pn hpH).mp ⟨p.1,p.2,he,le_rfl⟩
      obtain ⟨u,hu⟩ := WithTop.ne_top_iff_exists.mp
        (ne_top_of_le_ne_top WithTop.coe_ne_top hlep)
      have heu : RefractoryOccupation.event x 2 j = u := hu.symm
      have hup : u ≤ pn := WithTop.coe_le_coe.mp (heu ▸ hlep)
      have hpu : pn ≤ u := by
        obtain ⟨a,i,ha,hat⟩ := (ih u (hup.trans hpH)).mpr heu.le
        have heq : p.1 = a := congrArg Prod.fst (Option.some.inj (he.symm.trans ha))
        change p.1 ≤ u
        simpa only [← heq] using hat
      have hep : RefractoryOccupation.event x 2 j = pn :=
        heu.trans (congrArg (fun u : ℝ≥0 ↦ (u : WithTop ℝ≥0)) (le_antisymm hup hpu))
      have hrel := s.next_release j p.1 p.2 he
      have hr0 : 0 ≤ s.release (j+1) := by rw [hrel]; positivity
      change _ ↔ nativeTime (fun u (_ : Unit) (_ : Unit) ↦ x u)
        (fun _ ↦ RefractoryOccupation.event x 2 j+2) () ≤ t
      rw [nativeTime_le_iff (fun _ ↦ hc) t]
      constructor
      · intro hn
        obtain ⟨u,hut,hru,hxu⟩ :=
          (search_before_sign (s.search (j+1)) hr0 x hg t ht).mp hn
        refine ⟨u,hut,?_,(),hxu⟩
        rw [hep]
        change (pn : WithTop ℝ≥0)+((2 : ℝ≥0) : WithTop ℝ≥0) ≤ (u : WithTop ℝ≥0)
        rw [← WithTop.coe_add, WithTop.coe_le_coe]
        rw [hrel] at hru
        apply NNReal.coe_le_coe.mp
        change p.1+2 ≤ (u : ℝ)
        exact hru
      · rintro ⟨u,hut,hru,_,hxu⟩
        apply (search_before_sign (s.search (j+1)) hr0 x hg t ht).mpr
        refine ⟨u,hut,?_,hxu⟩
        rw [hep] at hru
        change (pn : WithTop ℝ≥0)+((2 : ℝ≥0) : WithTop ℝ≥0) ≤ (u : WithTop ℝ≥0) at hru
        rw [← WithTop.coe_add, WithTop.coe_le_coe] at hru
        rw [hrel]
        have hrr := NNReal.coe_le_coe.mpr hru
        exact hrr

end
end MindFormal.UnconfinedActionRate
