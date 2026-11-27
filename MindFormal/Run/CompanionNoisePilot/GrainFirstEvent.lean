import MindFormal.Run.AccessibleOutcome.Reference
import MindFormal.Run.CompanionNoisePilot.GrainPair
set_option linter.style.header false

namespace MindFormal.CompanionNoisePilot
noncomputable section
open Set
attribute [local instance] Classical.propDecidable

/-- Earliest-event transfer with simultaneous focus/action qualification.
A focus hit cannot precede the empty-response first action because its
qualification implies action qualification at that same physical state. -/
theorem simultaneous_initial_transfer {H : ℝ} {N : ℕ} {E : Type*}
    [TopologicalSpace E] (F : CoupledFlow H N E) (h : ClockHistories N)
    (hh : ∀ c, (h c).val = nativeActionHistory (F.schedule h c))
    (hq : ∀ x i, 0 ≤ F.guard true x i → 0 ≤ F.guard false x i)
    {t : ℝ} {i : Fin N}
    (he : ((F.schedule (AccessibleOutcome.emptyClocks N) false).search 0).event =
      some (t, i)) :
    ((F.schedule h false).search 0).event = some (t,i) := by
  let e := AccessibleOutcome.emptyClocks N
  have hat := ((F.schedule e false).search 0).attained t i he
  have ht : t ∈ Icc 0 H :=
    ⟨by simpa only [(F.schedule e false).initial_release] using hat.1,hat.2.1⟩
  have hpast : ∀ a : HorizonTime H,
      (∀ c k s j, ((F.schedule h c).search k).event = some (s,j) → (a : ℝ) ≤ s) →
      ∀ u : HorizonTime H, u ≤ a → F.path h u = F.path e u := by
    intro a ha
    apply F.causal
    intro c
    rw [hh c]
    exact AccessibleOutcome.past_empty _ (ha c)
  have hbefore : ∀ c k s j,
      ((F.schedule h c).search k).event = some (s,j) → t ≤ s := by
    by_contra hn
    push Not at hn
    obtain ⟨c,k,s,j,hs,hst⟩ := hn
    let A : Set ℝ := {a | ∃ c k j, ((F.schedule h c).search k).event = some (a,j)}
    have hfin : A.Finite :=
      ((native_event_times_finite (F.schedule h false)).union
        (native_event_times_finite (F.schedule h true))).subset (by
          rintro a ⟨c,k,j,he⟩
          cases c
          · exact Or.inl ⟨k,j,he⟩
          · exact Or.inr ⟨k,j,he⟩)
    obtain ⟨a,ha,hmin⟩ := Set.exists_min_image A id hfin ⟨s,c,k,j,hs⟩
    obtain ⟨d,l,b,hab⟩ := ha
    have ha0 : 0 ≤ a := (mul_nonneg (Nat.cast_nonneg l) (F.pause_pos d).le).trans
      (native_event_time_lower (F.schedule h d) l a b hab)
    have haH : a ≤ H := ((F.schedule h d).search l).attained a b hab |>.2.1
    have hal : a < t := (hmin s ⟨c,k,j,hs⟩).trans_lt hst
    have hpath := hpast ⟨a,ha0,haH⟩ (fun c k s j hs ↦ hmin s ⟨c,k,j,hs⟩)
    have hx := coupled_schedule_transfer F h e ⟨a,ha0,haH⟩ hpath d l a b hab le_rfl
    have hxq := ((F.schedule e d).search l).attained a b hx |>.2.2
    have hneg := ((F.schedule e false).search 0).earliest t i he a
      (by simpa only [(F.schedule e false).initial_release] using ha0) hal b
    apply (not_le_of_gt hneg)
    cases d
    · exact hxq
    · exact hq _ _ hxq
  have hpath := hpast ⟨t,ht⟩ hbefore
  exact coupled_schedule_transfer F e h ⟨t,ht⟩
    (fun u hu ↦ (hpath u hu).symm) false 0 t i he le_rfl

/-- A strict rival clearance and terminal hit for the empty response
force the actual first label, including a simultaneous native focus hit. -/
theorem simultaneous_first_label {H : ℝ} {N : ℕ} {E : Type*}
    [TopologicalSpace E] (F : CoupledFlow H N E) (h : ClockHistories N)
    (hh : ∀ c, (h c).val = nativeActionHistory (F.schedule h c))
    (hq : ∀ x i, 0 ≤ F.guard true x i → 0 ≤ F.guard false x i)
    (i : Fin N)
    (hrival : ∀ s ∈ Icc 0 H, ∀ j, j ≠ i →
      F.guard false ((F.path (AccessibleOutcome.emptyClocks N)).IccExtend
        F.horizon_nonneg s) j < 0)
    (hwin : 0 ≤ F.guard false ((F.path (AccessibleOutcome.emptyClocks N)).IccExtend
      F.horizon_nonneg H) i) :
    ∃ t ∈ Icc 0 H, ((F.schedule h false).search 0).event = some (t,i) := by
  let S := F.schedule (AccessibleOutcome.emptyClocks N) false
  obtain ⟨t,j,he,ht⟩ := native_qualified_by (S.search 0)
    (by rw [S.initial_release]; exact ⟨F.horizon_nonneg,le_rfl⟩) i hwin
  have hat := (S.search 0).attained t j he
  have ht0 : 0 ≤ t := by simpa only [S.initial_release] using hat.1
  have hji : j = i := by
    by_contra hn
    exact (not_le_of_gt (hrival t ⟨ht0,ht⟩ j hn)) hat.2.2
  subst j
  exact ⟨t,⟨ht0,ht⟩,simultaneous_initial_transfer F h hh hq he⟩

end
end MindFormal.CompanionNoisePilot
