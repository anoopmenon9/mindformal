import MindFormal.Run.GroupsWorld.ClockPrefix
import MindFormal.Run.GroupsWorld.ClockStops
set_option linter.style.header false

/-! Original-ground path agreement identifies the actual native records on
every shorter horizon, with both clocks and all priority decisions retained. -/

namespace MindFormal.GroupsWorld
noncomputable section
open Set
open scoped NNReal

theorem procRecords_prefix {Ω : Type*} {N n : ℕ} {V Λ : Type*}
    (R : PhysicalNativeReads N n V) (pause : Bool → ℝ) (hp : ∀ c, 0 < pause c)
    {X Y : ℝ≥0 → Ω → MindState (Fin N) n V Λ}
    (hX : ∀ ω, Continuous fun t ↦ X t ω) (hY : ∀ ω, Continuous fun t ↦ Y t ω)
    {S T : ℝ≥0} (hST : S ≤ T) (ω : Ω) (hag : ∀ t ≤ S, X t ω = Y t ω) :
    procRecords R pause hp hX S ω = cutClocks S (procRecords R pause hp hY T ω) := by
  have hpath : processPath hX S ω = processPath hY S ω := by
    apply ContinuousMap.ext
    intro t
    exact hag (Real.toNNReal t) (Real.toNNReal_le_iff_le_coe.mpr t.property.2)
  funext c
  apply Subtype.ext
  change procRecord R pause _ hX S ω c = censorHistory S (procRecord R pause _ hY T ω c)
  calc
    procRecord R pause _ hX S ω c = procRecord R pause _ hY S ω c := by
      unfold procRecord
      rw [hpath]
    _ = _ := procRecord_le R pause _ hY hST ω c

theorem cutClock_lt_iff (H : ℝ≥0) (θ : WithTop ℝ≥0) {t : ℝ≥0} (ht : t ≤ H) :
    cutClock H θ < t ↔ θ < t := by
  by_cases hθ : θ ≤ H
  · rw [cutClock, ite_eq_left hθ]
  · rw [cutClock, ite_eq_right hθ]
    constructor
    · exact fun h ↦ False.elim ((not_lt.mpr le_top) h)
    · exact fun h ↦ False.elim (hθ (h.le.trans (WithTop.coe_le_coe.mpr ht)))

theorem censorHistory_cutClock {C : Type*} (H : ℝ≥0) (θ : WithTop ℝ≥0)
    (h : FiniteActionHistory C) :
    censorHistory (cutClock H θ) (censorHistory H h) =
      censorHistory H (censorHistory θ h) := by
  rw [censorHistory_censorHistory, censorHistory_censorHistory, min_cutClock, min_comm]

end
end MindFormal.GroupsWorld
