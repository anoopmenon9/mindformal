import MindFormal.Run.GroupsWorld.InheritedClock
import MindFormal.Run.StatePieces
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

/-! Native records carrying the entering refractory duration. The finite
count, prefix and path-locality results refer to the actual delayed first
search and retain all later refractory releases and ties. -/

namespace MindFormal.GroupsWorld
noncomputable section
open Set MeasureTheory
open scoped NNReal
variable {N n : ℕ} {T Λ : Type*}
  (R : PhysicalNativeReads N n T) (pause : Bool → ℝ) (hp : ∀ c, 0 < pause c)
  (remaining : Bool → ℝ≥0)

def carriedPathSchedule {H : ℝ} (hH : 0 ≤ H)
    (z : C(HorizonTime H, MindState (Fin N) n T Λ)) (c : Bool) :
    NativeSchedule (residualGuard (remaining c)
    (fun t ↦ R.guards c ((retractPath z).IccExtend hH t)))
      (fun t ↦ R.scores c ((retractPath z).IccExtend hH t)) H (pause c) :=
  inheritedSchedule _ _ (remaining c) (hp c) (fun _ ↦ by fun_prop)

/-- 02.12: the native record of a state path, as a finite history. -/
def carriedPathRecord {H : ℝ} (hH : 0 ≤ H)
    (z : C(HorizonTime H, MindState (Fin N) n T Λ)) (c : Bool) :
    FiniteActionHistory (Fin N) :=
  nativeActionHistory (carriedPathSchedule R pause hp remaining hH z c)

theorem carriedPathRecord_chronological {H : ℝ} (hH : 0 ≤ H)
    (z : C(HorizonTime H, MindState (Fin N) n T Λ)) (c : Bool) :
    ChronologicalHistory (carriedPathRecord R pause hp remaining hH z c) :=
  nativeActionHistory_chronological _

/-- 02.12: the two native records of a state path. -/
def carriedPathRecords {H : ℝ} (hH : 0 ≤ H) (z : C(HorizonTime H, MindState (Fin N) n T Λ)) :
    ClockHistories N :=
  fun c ↦ ⟨carriedPathRecord R pause hp remaining hH z c,
    carriedPathRecord_chronological R pause hp remaining hH z c⟩

theorem carriedPathRecord_val {H : ℝ} (hH : 0 ≤ H) (z : C(HorizonTime H, MindState (Fin N) n T Λ))
    (c : Bool) (j : ℕ) :
    (carriedPathRecord R pause hp remaining hH z c).val j =
      match ((carriedPathSchedule R pause hp remaining hH z c).search j).event with
      | none => emptyActionSlot (Fin N)
      | some p => (p.1, Sum.inl p.2) := rfl

/-- A full slot of a path's record is an event of its schedule, within the horizon. -/
theorem carriedPathRecord_full {H : ℝ} (hH : 0 ≤ H) (z : C(HorizonTime H, MindState (Fin N) n T Λ))
    (c : Bool) (j : ℕ) (hj : SlotFull ((carriedPathRecord R pause hp remaining hH z c).val j)) :
    ∃ p : ℝ × Fin N, ((carriedPathSchedule R pause hp remaining hH z c).search j).event = some p ∧
      (carriedPathRecord R pause hp remaining hH z c).val j = (p.1, Sum.inl p.2) ∧
        0 ≤ p.1 ∧ p.1 ≤ H := by
  rw [carriedPathRecord_val] at hj ⊢
  cases he : ((carriedPathSchedule R pause hp remaining hH z c).search j).event with
  | none => simp [he, SlotFull, emptyActionSlot] at hj
  | some p =>
    have ha := ((carriedPathSchedule R pause hp remaining hH z c).search j).attained p.1 p.2 he
    have h0 : 0 ≤ p.1 := (mul_nonneg (Nat.cast_nonneg j) (hp c).le).trans
      (native_event_time_lower (carriedPathSchedule R pause hp remaining hH z c) j p.1 p.2 he)
    exact ⟨p, rfl, rfl, h0, ha.2.1⟩

/-- A full slot's index is within the count cap. -/
theorem carriedPathRecord_full_index {H : ℝ} (hH : 0 ≤ H)
    (z : C(HorizonTime H, MindState (Fin N) n T Λ))
    (c : Bool) (j : ℕ) (hj : SlotFull ((carriedPathRecord R pause hp remaining hH z c).val j)) :
    j ≤ ⌊H / pause c⌋₊ := by
  obtain ⟨p, he, -⟩ := carriedPathRecord_full R pause hp remaining hH z c j hj
  exact native_event_index_cap _ he

/-- **Records on a shorter horizon are the censored records**: on `[0, a]`, a path's record is
its record on `[0, H]` censored at `a`. -/
theorem carriedPathRecord_prefix {H : ℝ} (hH : 0 ≤ H) (a : HorizonTime H)
    (z : C(HorizonTime H, MindState (Fin N) n T Λ)) (c : Bool) :
    carriedPathRecord R pause hp remaining a.property.1 (prefixPath a z) c
      = censorHistory ((a : ℝ).toNNReal : WithTop ℝ≥0)
        (carriedPathRecord R pause hp remaining hH z c) := by
  have hev := native_schedule_local_censor
    (carriedPathSchedule R pause hp remaining a.property.1 (prefixPath a z) c)
    (carriedPathSchedule R pause hp remaining hH z c) a.property.2
    (fun t ht ↦ by
      funext i
      exact congrArg (fun y ↦ min (R.guards c y i) (t - remaining c))
        (prefixPath_extend hH a (retractPath z) t ht))
    (fun t ht ↦ congrArg (R.scores c) (prefixPath_extend hH a (retractPath z) t ht))
  apply Subtype.ext
  funext j
  rw [censorHistory_val, carriedPathRecord_val, carriedPathRecord_val, hev j]
  cases he : ((carriedPathSchedule R pause hp remaining hH z c).search j).event with
  | none =>
    change emptyActionSlot (Fin N) = if slotTime (emptyActionSlot (Fin N)) ≤ _ then _ else _
    split_ifs <;> rfl
  | some p =>
    change (match (if p.1 ≤ (a : ℝ) then some p else none) with
      | none => emptyActionSlot (Fin N)
      | some p => (p.1, Sum.inl p.2)) =
      if slotTime ((p.1, Sum.inl p.2) : ActionSlot (Fin N)) ≤ ((a : ℝ).toNNReal : WithTop ℝ≥0)
      then (p.1, Sum.inl p.2) else emptyActionSlot (Fin N)
    have hiff : slotTime ((p.1, Sum.inl p.2) : ActionSlot (Fin N))
        ≤ ((a : ℝ).toNNReal : WithTop ℝ≥0) ↔ p.1 ≤ a := by
      rw [slotTime, WithTop.coe_le_coe]
      exact Real.toNNReal_le_toNNReal_iff a.property.1
    by_cases hpa : p.1 ≤ a
    · rw [ite_eq_left hpa, ite_eq_left (hiff.mpr hpa)]
    · rw [ite_eq_right hpa, ite_eq_right (fun h ↦ hpa (hiff.mp h))]

/-- **Records are local in the path**: two paths that agree up to `a` have the same full slots at
or before `a`. -/
theorem carriedPathRecord_transfer {H : ℝ}
    (hH : 0 ≤ H) (z z' : C(HorizonTime H, MindState (Fin N) n T Λ))
    {a : ℝ} (hzz : ∀ t : HorizonTime H, (t : ℝ) ≤ a → z t = z' t) (c : Bool) (j : ℕ)
    (hj : SlotFull ((carriedPathRecord R pause hp remaining hH z c).val j))
    (ha : ((carriedPathRecord R pause hp remaining hH z c).val j).1 ≤ a) :
    (carriedPathRecord R pause hp remaining hH z' c).val j =
      (carriedPathRecord R pause hp remaining hH z c).val j := by
  obtain ⟨p, he, hv, hp0, hpH⟩ := carriedPathRecord_full R pause hp remaining hH z c j hj
  rw [hv] at ha
  have hext : ∀ u ∈ Icc 0 (min a H),
      (retractPath z).IccExtend hH u = (retractPath z').IccExtend hH u := by
    intro u hu
    have hu' : u ∈ Icc 0 H := ⟨hu.1, hu.2.trans (min_le_right _ _)⟩
    rw [show (retractPath z).IccExtend hH u = retractPath z ⟨u, hu'⟩ from
      Set.IccExtend_val hH (retractPath z) ⟨u, hu'⟩,
      show (retractPath z').IccExtend hH u = retractPath z' ⟨u, hu'⟩ from
      Set.IccExtend_val hH (retractPath z') ⟨u, hu'⟩]
    change physicalRetract (z ⟨u, hu'⟩) = physicalRetract (z' ⟨u, hu'⟩)
    rw [hzz ⟨u, hu'⟩ (hu.2.trans (min_le_left _ _))]
  have he' := native_schedule_local_transfer (carriedPathSchedule R pause hp remaining hH z c)
    (carriedPathSchedule R pause hp remaining hH z' c) (min_le_right a H)
    (fun u hu ↦ by
      funext i
      exact congrArg (fun y ↦ min (R.guards c y i) (u - remaining c)) (hext u hu))
    (fun u hu ↦ congrArg (R.scores c) (hext u hu))
    j p.1 p.2 he (le_min ha hpH)
  rw [carriedPathRecord_val, carriedPathRecord_val, he', he]


end
end MindFormal.GroupsWorld
