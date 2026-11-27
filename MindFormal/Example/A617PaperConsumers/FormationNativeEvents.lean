import MindFormal.Example.A617PaperConsumers.FormationWordTables
import MindFormal.Run.NativeWindow

set_option linter.style.header false

namespace MindFormal.A617PaperConsumers.Formation
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

variable {Ω : Type*} [MeasurableSpace Ω]
    {B : EquationGround Ω Coord} {hB : CompletedEquationGround B}
    {stage : Fin 3} {w : Word} {ω : Ω}
local notation "G" => fixedPath B hB stage w ω

theorem focus_guard_formula (t : ℝ) (i : Fin 6) :
    (G).reads.guards true ((G).realPath t) i =
      min ((G).x t i - 1 / 20) ((G).x t i - 1 / 5) := by
  have hr : (G).reads = (mind deliveryAmplitude fixedNoise).reads := rfl
  rw [hr]
  norm_num [mind, base, RationalMind.toInstance, PhysicalNativeReads.guards,
    RationalMind.readMap, physicalReadState, linearForm_apply, linearRead_apply,
    PhysicalGlobalData.x, PhysicalGlobalData.state, PhysicalGlobalData.realPath]

theorem action_guard_formula (t : ℝ) (i : Fin 6) :
    (G).reads.guards false ((G).realPath t) i =
      if i.val < 3 then (G).x t i + (G).v t i 0 () - (G).v t i 1 () - 3 / 20 else -1 := by
  have hr : (G).reads = (mind deliveryAmplitude fixedNoise).reads := rfl
  rw [hr]
  norm_num [mind, base, RationalMind.toInstance, PhysicalNativeReads.guards,
    RationalMind.readMap, physicalReadState, linearForm_apply, linearRead_apply,
    PhysicalGlobalData.x, PhysicalGlobalData.v, PhysicalGlobalData.state,
    PhysicalGlobalData.realPath, Fin.sum_univ_succ]
  split_ifs <;> ring

theorem native_pause (c : Bool) : (G).pause c = 1 / 5 := by
  change (mind deliveryAmplitude fixedNoise).pause c = _
  cases c <;> norm_num [mind, base, RationalMind.toInstance]

variable (Q : Tube B hB stage w ω)
include Q

theorem native_qualified {t : ℝ} (ht : t ∈ Icc (0 : ℝ) horizon)
    (i : Fin 6) (hi : i.val < 2) (hx : 1 / 5 < (G).x t i) (c : Bool) :
    0 ≤ (G).reads.guards c ((G).realPath t) i := by
  cases c
  · rw [action_guard_formula, ite_eq_left (show i.val < 3 by omega)]
    have h0 := (abs_le.mp (Q.values t ht i 0)).1
    have h1 := (abs_le.mp (Q.values t ht i 1)).2
    norm_num [deliveryAmplitude] at h0 h1
    linarith only [hx, h0, h1]
  · rw [focus_guard_formula]
    exact le_min (by linarith only [hx]) (by linarith only [hx])

theorem qualifying_window {L U : ℝ} (hL : 0 ≤ L) (hU : U ≤ horizon)
    (hspan : L + 1 / 5 ≤ U) (i : Fin 6) (hi : i.val < 2)
    (hx : ∀ t ∈ Icc L U, 1 / 5 < (G).x t i) (c : Bool) :
    ∃ k t j, t ∈ Icc L U ∧ (((G).native horizon c).search k).event = some (t, j) := by
  apply native_event_in_window ((G).native horizon c) hL
    (by rw [native_pause]; exact hspan) hU i
  intro t ht
  exact native_qualified Q ⟨hL.trans ht.1, ht.2.trans hU⟩ i hi (hx t ht) c

theorem aperture_native_events (j : Fin w.1.val) (c : Bool) :
    ∃ k t i, t ∈ Icc (aperture j.val + 1 / 20) (aperture j.val + 1 / 4) ∧
      (((G).native horizon c).search k).event = some (t, i) := by
  have hab := aperture_bounds w j
  have ha : 0 ≤ aperture j.val :=
    (by norm_num [ready] : (0 : ℝ) ≤ ready).trans hab.1
  apply qualifying_window Q (L := aperture j.val + 1 / 20)
    (U := aperture j.val + 1 / 4)
    (add_nonneg ha (by norm_num))
    (by linarith only [hab.2]) (by linarith) (letter (w.2 j)) (w.2 j).isLt ?_ c
  intro t ht
  have hh := offered_active Q j ⟨ht.1, by linarith only [ht.2]⟩
  linarith only [hh]

theorem strong_native_events (hs : stage ≠ 0) (c : Bool) :
    (∃ k t i, t ∈ Icc (2002 : ℝ) (2003 : ℝ) ∧
      (((G).native horizon c).search k).event = some (t, i)) ∧
    (∃ k t i, t ∈ Icc (3002 : ℝ) (3003 : ℝ) ∧
      (((G).native horizon c).search k).event = some (t, i)) := by
  constructor
  · apply qualifying_window Q (by norm_num) (by norm_num [horizon]) (by norm_num)
      0 (by norm_num) ?_ c
    intro t ht
    have hh := (strong_late_activity Q hs ⟨by linarith only [ht.1],
      by linarith only [ht.2]⟩ 0 (by norm_num)).1
    linarith only [hh]
  · apply qualifying_window Q (by norm_num) (by norm_num [horizon]) (by norm_num)
      0 (by norm_num) ?_ c
    intro t ht
    have hh := (strong_late_activity Q hs ⟨by linarith only [ht.1],
      by linarith only [ht.2]⟩ 0 (by norm_num)).1
    linarith only [hh]

end
end MindFormal.A617PaperConsumers.Formation
