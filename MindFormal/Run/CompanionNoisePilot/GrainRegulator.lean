import MindFormal.Run.CompanionNoisePilot.GrainConjugacy
set_option linter.style.header false

namespace MindFormal.CompanionNoisePilot
noncomputable section
open Set MeasureTheory

variable {H : ℝ} {F : PhysicalCouplingData H 2 2 Unit Unit}
  {C : PhysicalCouplingData H 1 2 Unit Unit}

theorem native_grain_free (P : GrainPair F C) :
    F.freePath F.coupledHistory = grainPath (C.freePath C.coupledHistory) := by
  have hp := native_grain_conjugacy P
  have hclock : (F.coupledHistory true).val = (F.coupledHistory false).val :=
    ((physical_coupled_solution F).2 true).trans
      ((P.fine_clocks F.coupledPath).trans ((physical_coupled_solution F).2 false).symm)
  let U : ℝ → ℝ := fun t ↦ C.world.input (C.coupledHistory false).val t 0 / 2
  let Q : ℝ → ℝ := fun t ↦ historyPulse 1 (C.coupledHistory true).val t 0
  let q := historyPulse 1 (F.coupledHistory true).val
  have hmax (t) : max (q t 0) (q t 1) = Q t := by
    change max (historyPulse 1 (F.coupledHistory true).val t 0)
      (historyPulse 1 (F.coupledHistory true).val t 1) = _
    rw [← grainHistory_pulse,hp.2.1 true]
  have hq : ∀ᵐ t ∂volume, F.world.input (F.coupledHistory false).val t =
      fun i ↦ U t + Q t - q t i := by
    filter_upwards [strict_history_pulse_ae (F.coupledHistory false).val 1] with t ht
    rw [P.world _ (F.coupledHistory false).property,hp.2.1 false]
    funext i
    rw [grainHistory_pulse,ht,← hclock]
    change U t + max (q t 0) (q t 1) - q t i = U t + Q t - q t i
    rw [hmax t]
  have hstate : physicalPathValue F.coupledPath =
      grainPath (physicalPathValue C.coupledPath) := by rw [hp.1]; rfl
  have hs (t : ℝ) : (F.response F.coupledHistory).IccExtend F.horizon_nonneg t =
      grainLift ((C.response C.coupledHistory).IccExtend C.horizon_nonneg t) := by
    change (physicalPathValue F.coupledPath).IccExtend F.horizon_nonneg t =
      grainLift ((physicalPathValue C.coupledPath).IccExtend C.horizon_nonneg t)
    rw [hstate]
    exact grainPath_extend _ _ _
  let bF := fun t ↦ assembledDrift F.data (F.world.input (F.coupledHistory false).val t)
    (historyPulse (F.pause true) (F.coupledHistory true).val t)
    ((F.response F.coupledHistory).IccExtend F.horizon_nonneg t)
  let bC := fun t ↦ assembledDrift C.data (C.world.input (C.coupledHistory false).val t)
    (historyPulse (C.pause true) (C.coupledHistory true).val t)
    ((C.response C.coupledHistory).IccExtend C.horizon_nonneg t)
  have hb : bF =ᵐ[volume] fun t ↦ grainLift (bC t) := by
    filter_upwards [hq] with t ht
    have hu : C.world.input (C.coupledHistory false).val t = fun _ ↦ 2 * U t := by
      funext i
      have hi : i = 0 := Subsingleton.elim _ _
      subst i
      dsimp [U]
      ring
    have hQ : historyPulse 1 (C.coupledHistory true).val t = fun _ ↦ Q t := by
      funext i
      exact congrArg (historyPulse 1 (C.coupledHistory true).val t) (Subsingleton.elim i 0)
    dsimp only [bF,bC]
    rw [P.fine_data,P.coarse_data,P.fine_pause,P.coarse_pause,hs,ht,hu,hQ]
    exact grain_drift _ _ _ _ (hmax t)
  apply ContinuousMap.ext
  intro t
  have hi : IntervalIntegrable bC volume 0 (t : ℝ) :=
    (physical_response_spec C C.coupledHistory).2.2.choose.mono_set (by
      rw [uIcc_of_le t.property.1,uIcc_of_le C.horizon_nonneg]
      exact Icc_subset_Icc_right t.property.2)
  have hint : (∫ s in (0 : ℝ)..(t : ℝ), bF s) =
      grainLift (∫ s in (0 : ℝ)..(t : ℝ), bC s) :=
    (intervalIntegral.integral_congr_ae (hb.mono (fun s hs _ ↦ hs))).trans
      (grainLift.intervalIntegral_comp_comm hi)
  change F.start.val + (∫ s in (0 : ℝ)..(t : ℝ), bF s) + F.driver t =
    grainLift (C.start.val + (∫ s in (0 : ℝ)..(t : ℝ), bC s) + C.driver t)
  rw [P.start,P.driver,hint,map_add,map_add]

/-- Both actual fine pushes agree and the coarse push is twice either
one. This is equality of the constructed minimal normal regulators. -/
theorem native_grain_regulator (P : GrainPair F C) (t : HorizonTime H) (i : Fin 2) :
    F.regulator F.coupledHistory t i = (1 / 2) * C.regulator C.coupledHistory t 0 := by
  change floorRegulator (pathCoordinate (F.freePath F.coupledHistory) (.inr (.inl i))) t = _
  rw [native_grain_free P]
  have he : pathCoordinate (grainPath (C.freePath C.coupledHistory)) (.inr (.inl i)) =
      (1 / 2 : ℝ) • pathCoordinate (C.freePath C.coupledHistory) (.inr (.inl 0)) := by
    ext s
    rfl
  rw [he]
  exact scaled_floor_regulator _ _ (by norm_num) t

end
end MindFormal.CompanionNoisePilot
