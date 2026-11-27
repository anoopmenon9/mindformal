import MindFormal.Run.CompanionNoisePilot.GrainReflection
import MindFormal.Equations.CompanionNoisePilot.GrainDrift
import MindFormal.Run.PhysicalNonexplosion
set_option linter.style.header false

namespace MindFormal.CompanionNoisePilot
noncomputable section
open Set MeasureTheory

def grainPath {H : ℝ} (x : C(HorizonTime H, CoarseGrain)) :
    C(HorizonTime H, FineGrain) :=
  (⟨grainLift,grainLift.continuous⟩ : C(CoarseGrain,FineGrain)).comp x

theorem grainPath_extend {H : ℝ} (hH : 0 ≤ H)
    (x : C(HorizonTime H, CoarseGrain)) (t : ℝ) :
    (grainPath x).IccExtend hH t = grainLift (x.IccExtend hH t) := rfl

/-- Transport the actual reflected integral equation, allowing exactly the
time-null endpoint discrepancy of strictly past causal feedback. -/
theorem grain_fixed_transport {H : ℝ} (hH : 0 ≤ H)
    (U Q : ℝ → ℝ) (q u : ℝ → Fin 2 → ℝ)
    (hq : ∀ᵐ t ∂volume, max (q t 0) (q t 1) = Q t ∧
      u t = fun i ↦ U t + Q t - q t i)
    (start : CoarseGrain) (w x : C(HorizonTime H, CoarseGrain))
    (hx : PhysicalFixedSolution hH coarseGrainData
      (fun t _ ↦ 2 * U t) (fun t _ ↦ Q t) start w x) :
    PhysicalFixedSolution hH fineGrainData u q (grainLift start)
      (grainPath w) (grainPath x) := by
  obtain ⟨hx0,hxp,hi,he⟩ := hx
  have hd : (fun t ↦ assembledDrift fineGrainData (u t) (q t)
      ((grainPath x).IccExtend hH t)) =ᵐ[volume]
      fun t ↦ grainLift (assembledDrift coarseGrainData (fun _ ↦ 2 * U t)
        (fun _ ↦ Q t) (x.IccExtend hH t)) := by
    filter_upwards [hq] with t ht
    rw [grainPath_extend,ht.2]
    exact grain_drift _ _ _ _ ht.1
  have hi' : IntervalIntegrable
      (fun t ↦ assembledDrift fineGrainData (u t) (q t)
        ((grainPath x).IccExtend hH t)) volume 0 H :=
    ⟨(grainLift.integrable_comp hi.1).congr (ae_restrict_of_ae hd.symm),
      (grainLift.integrable_comp hi.2).congr (ae_restrict_of_ae hd.symm)⟩
  refine ⟨?_,fun t ↦ grainLift_physical (hxp t),hi',?_⟩
  · change grainLift (x _) = grainLift start
    rw [hx0]
  · have hfree : forcingInput hH _ hi' (grainLift start) (grainPath w) =
        grainPath (forcingInput hH _ hi start w) := by
      apply ContinuousMap.ext
      intro t
      have hit : IntervalIntegrable
          (fun s ↦ assembledDrift coarseGrainData (fun _ ↦ 2 * U s)
            (fun _ ↦ Q s) (x.IccExtend hH s)) volume 0 (t : ℝ) :=
        hi.mono_set (by
          rw [uIcc_of_le t.property.1,uIcc_of_le hH]
          exact Icc_subset_Icc_right t.property.2)
      have hint := intervalIntegral.integral_congr_ae
        (a := (0 : ℝ)) (b := (t : ℝ))
        (hd.mono (fun s hs _ ↦ hs))
      have hm := grainLift.intervalIntegral_comp_comm hit
      change grainLift start + (∫ s in (0 : ℝ)..(t : ℝ),
          assembledDrift fineGrainData (u s) (q s) ((grainPath x).IccExtend hH s)) +
          grainLift (w t) =
        grainLift (start + (∫ s in (0 : ℝ)..(t : ℝ),
          assembledDrift coarseGrainData (fun _ ↦ 2 * U s) (fun _ ↦ Q s)
            (x.IccExtend hH s)) + w t)
      rw [hint,hm,map_add,map_add]
    change productReflection mindFloor _ = grainPath x
    rw [hfree]
    ext t c
    unfold grainPath
    rw [grain_reflection]
    have hh := congrArg (fun p : C(HorizonTime H,CoarseGrain) ↦ p t) he
    exact congrArg (fun z : CoarseGrain ↦ grainLift z c) hh

end
end MindFormal.CompanionNoisePilot
