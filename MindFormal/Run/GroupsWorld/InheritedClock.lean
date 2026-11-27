import MindFormal.Run.ResidualNative
import MindFormal.Run.CoupledHorizon
import MindFormal.Run.PhysicalCoupledMeasurability
set_option linter.style.header false

/-! A first release inherited at entry is implemented by a continuous
closed guard. Subsequent releases are the actual hit plus the native pause.
The construction is measurable in the complete continuous guard path and
the retained release, including deferral and ties. -/

namespace MindFormal.GroupsWorld
noncomputable section
open Set MeasureTheory
open scoped NNReal

variable {N : ℕ} {H pause : ℝ}

def inheritedSchedule (guard : ℝ → Fin N → ℝ) (score : ℝ → Fin N → ℝ)
    (remaining : ℝ≥0) (hp : 0 < pause) (hc : ∀ i, Continuous (fun t ↦ guard t i)) :
    NativeSchedule (residualGuard remaining guard) score H pause :=
  nativeScheduleOfPaths _ _ H pause hp (fun i ↦
    ((hc i).min (continuous_id.sub continuous_const)).continuousOn)

def inheritedSearch (guard : ℝ → Fin N → ℝ) (score : ℝ → Fin N → ℝ)
    (remaining : ℝ≥0) (hp : 0 < pause) (hc : ∀ i, Continuous (fun t ↦ guard t i)) (k : ℕ) :
    NativeSearch guard score
      (max ((inheritedSchedule (H := H) guard score remaining hp hc).release k) remaining) H :=
  ((inheritedSchedule (H := H) guard score remaining hp hc).search k).fromResidual remaining
    (fun i ↦ (hc i).continuousOn)

theorem inheritedSearch_initial (guard score : ℝ → Fin N → ℝ)
    (remaining : ℝ≥0) (hp : 0 < pause) (hc : ∀ i, Continuous (fun t ↦ guard t i)) :
    max ((inheritedSchedule (H := H) guard score remaining hp hc).release 0) (remaining : ℝ) =
      remaining := by
  rw [(inheritedSchedule (H := H) guard score remaining hp hc).initial_release,
    max_eq_right remaining.coe_nonneg]

theorem inheritedSearch_next (guard score : ℝ → Fin N → ℝ)
    (remaining : ℝ≥0) (hp : 0 < pause) (hc : ∀ i, Continuous (fun t ↦ guard t i))
    {k : ℕ} {t : ℝ} {i : Fin N}
    (he : (inheritedSearch (H := H) guard score remaining hp hc k).event = some (t, i)) :
    max ((inheritedSchedule (H := H) guard score remaining hp hc).release (k + 1))
      (remaining : ℝ) = t + pause := by
  have ht := (inheritedSearch (H := H) guard score remaining hp hc k).attained t i he
  rw [(inheritedSchedule (H := H) guard score remaining hp hc).next_release k t i he]
  have hd : (remaining : ℝ) ≤ t := (le_max_right _ _).trans ht.1
  exact max_eq_left (by linarith)

def inheritedCompactGuard (_hH : 0 ≤ H) (remaining : ℝ≥0)
    (guard : C(HorizonTime H, Fin N → ℝ)) : C(HorizonTime H, Fin N → ℝ) :=
  ⟨fun t i ↦ min (guard t i) ((t : ℝ) - remaining), by fun_prop⟩

theorem measurable_inheritedCompactGuard (hH : 0 ≤ H) :
    Measurable (fun p : ℝ≥0 × C(HorizonTime H, Fin N → ℝ) ↦
      inheritedCompactGuard hH p.1 p.2) := by
  apply ContinuousMap.measurable_iff_eval.mpr
  intro t
  apply Measurable.of_eval
  intro i
  exact (((measurable_pi_apply i).comp ((ContinuousMap.measurable_eval t).comp
    measurable_snd))).min (measurable_const.sub (measurable_coe_nnreal_real.comp measurable_fst))

theorem inherited_history_measurable {Ω : Type*} [MeasurableSpace Ω]
    (hH : 0 ≤ H) (hp : 0 < pause) (remaining : Ω → ℝ≥0)
    (guard : Ω → C(HorizonTime H, Fin N → ℝ)) (score : Ω → ℝ → Fin N → ℝ)
    (hr : Measurable remaining) (hg : Measurable guard)
    (hs : Measurable (fun p : Ω × ℝ ↦ score p.1 p.2)) :
    Measurable (fun ω ↦ nativeActionHistory
      (inheritedSchedule (H := H) (fun t ↦ (guard ω).IccExtend hH t) (score ω) (remaining ω) hp
        (fun i ↦ by fun_prop))) := by
  let g := fun ω ↦ inheritedCompactGuard hH (remaining ω) (guard ω)
  have hgm : Measurable g := (measurable_inheritedCompactGuard hH).comp (hr.prodMk hg)
  have hm := nativeActionHistory_measurable hH hp g score hgm hs
  convert hm using 1
  funext ω
  apply Subtype.ext
  funext k
  have he := native_schedule_local_censor
    (inheritedSchedule (H := H) (fun t ↦ (guard ω).IccExtend hH t) (score ω) (remaining ω) hp
      (fun i ↦ by fun_prop)) (measurableNativeSchedule hH hp (g ω) (score ω)) le_rfl
    (fun t ht ↦ by
      unfold residualGuard
      rw [show (g ω).IccExtend hH t = (g ω) ⟨t, ht⟩ from by
        rw [ContinuousMap.coe_IccExtend]
        exact Set.IccExtend_of_mem _ _ ht]
      change (fun i ↦ min ((guard ω).IccExtend hH t i) (t - remaining ω)) = _
      rw [show (guard ω).IccExtend hH t = guard ω ⟨t, ht⟩ from by
        rw [ContinuousMap.coe_IccExtend]
        exact Set.IccExtend_of_mem _ _ ht]
      rfl) (fun _ _ ↦ rfl) k
  have hc : censorNativeEvent H
      ((measurableNativeSchedule hH hp (g ω) (score ω)).search k).event =
      ((measurableNativeSchedule hH hp (g ω) (score ω)).search k).event := by
    cases hf : ((measurableNativeSchedule hH hp (g ω) (score ω)).search k).event with
    | none => rfl
    | some p =>
      have ht := ((measurableNativeSchedule hH hp (g ω) (score ω)).search k).attained _ _ hf
      simp only [censorNativeEvent, ht.2.1, ite_true]
  dsimp only [nativeActionHistory]
  rw [hc] at he
  rw [he]

end
end MindFormal.GroupsWorld
