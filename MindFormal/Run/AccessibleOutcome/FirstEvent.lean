import MindFormal.Run.PhysicalCoupledUniqueness
set_option linter.style.header false

namespace MindFormal.AccessibleOutcome
noncomputable section
open Set
attribute [local instance] Classical.propDecidable

/-- 02.20 RP18: empty prescribed records for both native clocks. -/
def emptyClocks (N : ℕ) : ClockHistories N :=
  fun _ ↦ ⟨emptyHistory (Fin N), emptyHistory_valid (Fin N)⟩

/-- 02.20 RP18: absence of native events strictly before a cut derives the
empty strict past, including an event exactly at the cut. -/
theorem past_empty {N : ℕ} {g v : ℝ → Fin N → ℝ} {H p a : ℝ}
    (S : NativeSchedule g v H p)
    (h : ∀ k t i, (S.search k).event = some (t, i) → a ≤ t) :
    actionPast a (nativeActionHistory S) = actionPast a (emptyHistory (Fin N)) := by
  apply Subtype.ext
  funext k
  change (if ((nativeActionHistory S).val k).1 < a then
    (nativeActionHistory S).val k else emptyActionSlot (Fin N)) =
      (if (0 : ℝ) < a then emptyActionSlot (Fin N) else emptyActionSlot (Fin N))
  rw [ite_self]
  cases he : (S.search k).event with
  | none =>
    simp [nativeActionHistory, he, emptyActionSlot]
  | some q =>
    have ht := not_lt.mpr (h k q.1 q.2 he)
    simp [nativeActionHistory, he, ht]

/-- 02.20 RP18: the first action of the empty-record response transfers to
the self-consistent native response when its focus remains unqualified until
that action. Causality and the earliest actual event prove the empty past;
no actual quiet schedule or cross-response identity is assumed. This helper
is deterministic and applies to the constructed constant-additive flow. -/
theorem initial_event_transfer {H : ℝ} {N : ℕ} {E : Type*} [TopologicalSpace E]
    (F : CoupledFlow H N E) (h : ClockHistories N)
    (hh : ∀ c, (h c).val = nativeActionHistory (F.schedule h c))
    {t : ℝ} {i : Fin N}
    (he : ((F.schedule (emptyClocks N) false).search 0).event = some (t, i))
    (hq : ∀ s ∈ Icc 0 t, ∀ j,
      F.guard true ((F.path (emptyClocks N)).IccExtend F.horizon_nonneg s) j < 0) :
    ((F.schedule h false).search 0).event = some (t, i) ∧
      ∀ k s j, ((F.schedule h true).search k).event = some (s, j) → t < s := by
  let e := emptyClocks N
  have hat := ((F.schedule e false).search 0).attained t i he
  have ht : t ∈ Icc 0 H := by
    exact ⟨by simpa only [(F.schedule e false).initial_release] using hat.1, hat.2.1⟩
  have hpast : ∀ a : HorizonTime H,
      (∀ c k s j, ((F.schedule h c).search k).event = some (s, j) → (a : ℝ) ≤ s) →
      ∀ u : HorizonTime H, u ≤ a → F.path h u = F.path e u := by
    intro a ha
    apply F.causal
    intro c
    rw [hh c]
    exact past_empty _ (ha c)
  have hbefore : ∀ c k s j, ((F.schedule h c).search k).event = some (s, j) → t ≤ s := by
    by_contra hn
    push Not at hn
    obtain ⟨c, k, s, j, hs, hst⟩ := hn
    let A : Set ℝ := {a | ∃ c k j, ((F.schedule h c).search k).event = some (a, j)}
    have hfin : A.Finite := by
      exact ((native_event_times_finite (F.schedule h false)).union
        (native_event_times_finite (F.schedule h true))).subset (by
          rintro a ⟨c, k, j, he⟩
          cases c
          · exact Or.inl ⟨k, j, he⟩
          · exact Or.inr ⟨k, j, he⟩)
    obtain ⟨a, ha, hmin⟩ := Set.exists_min_image A id hfin ⟨s, c, k, j, hs⟩
    obtain ⟨d, l, b, hab⟩ := ha
    have ha0 : 0 ≤ a := (mul_nonneg (Nat.cast_nonneg l) (F.pause_pos d).le).trans
      (native_event_time_lower (F.schedule h d) l a b hab)
    have haH : a ≤ H := ((F.schedule h d).search l).attained a b hab |>.2.1
    have hal : a < t := (hmin s ⟨c, k, j, hs⟩).trans_lt hst
    have hpath := hpast ⟨a, ha0, haH⟩ (fun c k s j hs ↦ hmin s ⟨c, k, j, hs⟩)
    have hx := coupled_schedule_transfer F h e ⟨a, ha0, haH⟩ hpath d l a b hab le_rfl
    have hxq := ((F.schedule e d).search l).attained a b hx |>.2.2
    cases d
    · have hneg := ((F.schedule e false).search 0).earliest t i he a
        (by simpa only [(F.schedule e false).initial_release] using ha0) hal b
      exact (not_le_of_gt hneg) hxq
    · exact (not_le_of_gt (hq a ⟨ha0, hal.le⟩ b)) hxq
  have hpath := hpast ⟨t, ht⟩ hbefore
  have hact := coupled_schedule_transfer F e h ⟨t, ht⟩
    (fun u hu ↦ (hpath u hu).symm) false 0 t i he le_rfl
  refine ⟨hact, ?_⟩
  intro k s j hs
  have hts := hbefore true k s j hs
  by_contra hn
  have hst : s = t := le_antisymm (le_of_not_gt hn) hts
  subst s
  have hx := coupled_schedule_transfer F h e ⟨t, ht⟩ hpath true k t j hs le_rfl
  exact (not_le_of_gt (hq t ⟨ht.1, le_rfl⟩ j))
    (((F.schedule e true).search k).attained t j hx |>.2.2)

/-- 02.20 RP18: strict rival and focus clearance of the empty-record
response, and qualification of the proposed label by the inclusive horizon,
force its actual first native action. Native attainment and priority rules
are inherited from the constructed searches, including a hit at H. -/
theorem first_label_from_empty {H : ℝ} {N : ℕ} {E : Type*} [TopologicalSpace E]
    (F : CoupledFlow H N E) (h : ClockHistories N)
    (hh : ∀ c, (h c).val = nativeActionHistory (F.schedule h c))
    (i : Fin N)
    (hfocus : ∀ s ∈ Icc 0 H, ∀ j,
      F.guard true ((F.path (emptyClocks N)).IccExtend F.horizon_nonneg s) j < 0)
    (hrival : ∀ s ∈ Icc 0 H, ∀ j, j ≠ i →
      F.guard false ((F.path (emptyClocks N)).IccExtend F.horizon_nonneg s) j < 0)
    (hwin : 0 ≤ F.guard false ((F.path (emptyClocks N)).IccExtend
      F.horizon_nonneg H) i) :
    ∃ t ∈ Icc 0 H, ((F.schedule h false).search 0).event = some (t, i) ∧
      ∀ k s j, ((F.schedule h true).search k).event = some (s, j) → t < s := by
  let S := F.schedule (emptyClocks N) false
  obtain ⟨t, j, he, ht⟩ := native_qualified_by (S.search 0)
    (by rw [S.initial_release]; exact ⟨F.horizon_nonneg, le_rfl⟩) i hwin
  have hat := (S.search 0).attained t j he
  have ht0 : 0 ≤ t := by simpa only [S.initial_release] using hat.1
  have hji : j = i := by
    by_contra hn
    exact (not_le_of_gt (hrival t ⟨ht0, ht⟩ j hn)) hat.2.2
  subst j
  exact ⟨t, ⟨ht0, ht⟩, initial_event_transfer F h hh he
    (fun s hs j ↦ hfocus s ⟨hs.1, hs.2.trans ht⟩ j)⟩

/-- 02.20 RP18 / 03.19 OC17: after first-label transfer and focus
exclusion, causality identifies the actual prefix, including the action
endpoint, with the empty-record response. -/
theorem first_prefix_empty {H : ℝ} {N : ℕ} {E : Type*} [TopologicalSpace E]
    (F : CoupledFlow H N E) (h : ClockHistories N)
    (hh : ∀ c, (h c).val = nativeActionHistory (F.schedule h c))
    {t : ℝ} {i : Fin N}
    (he : ((F.schedule h false).search 0).event = some (t, i))
    (hf : ∀ k s j, ((F.schedule h true).search k).event = some (s, j) → t < s) :
    ∀ a : HorizonTime H, a ≤ t → F.path h a = F.path (emptyClocks N) a := by
  have ht := ((F.schedule h false).search 0).attained t i he
  rw [(F.schedule h false).initial_release] at ht
  apply F.causal h (emptyClocks N) ⟨t, ht.1, ht.2.1⟩
  intro c
  rw [hh c]
  apply past_empty
  intro k s j hs
  cases c
  · by_cases hk : k = 0
    · subst k
      exact le_of_eq (congrArg Prod.fst (Option.some.inj (he.symm.trans hs)))
    · have hsep := native_event_separated (F.schedule h false) (Nat.pos_of_ne_zero hk) he hs
      linarith [F.pause_pos false]
  · exact (hf k s j hs).le

end
end MindFormal.AccessibleOutcome
