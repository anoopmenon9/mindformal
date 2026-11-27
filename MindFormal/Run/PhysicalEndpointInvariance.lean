import MindFormal.Run.NativeEndpoints
import MindFormal.Run.PhysicalNonexplosion
set_option linter.style.header false

namespace MindFormal
noncomputable section
open Set MeasureTheory

/-- 02.12: for H>=0 and finite coordinates, volume-AE agreement of ordinary
integrable vector forcings gives
the same reflected integrated path, with the same start/continuous additive
driver and arbitrary floor mask. This is restricted to the additive-driver
setting and does not identify state-dependent stochastic integrals. -/
theorem reflectedForcing_congr_ae {H : ℝ} {I : Type*} [Fintype I]
    (hH : 0 ≤ H) (reflect : I → Bool) (f g : ℝ → I → ℝ)
    (hf : IntervalIntegrable f volume 0 H) (hg : IntervalIntegrable g volume 0 H)
    (start : I → ℝ) (w : C(HorizonTime H, I → ℝ)) (he : f =ᵐ[volume] g) :
    reflectedForcing hH reflect f hf start w = reflectedForcing hH reflect g hg start w := by
  apply congrArg (productReflection reflect)
  apply ContinuousMap.ext
  intro t
  change start + (∫ s in (0 : ℝ)..(t : ℝ), f s) + w t =
    start + (∫ s in (0 : ℝ)..(t : ℝ), g s) + w t
  rw [intervalIntegral.integral_congr_ae (he.mono (fun _ h _ ↦ h))]

/-- 02.12: changing the prescribed mode on a time-null set preserves an
actual physical fixed-history solution of the original I--III/D4 equation.
Finite coordinates, H>=0 and a continuous additive driver suffice; integrability
for the new mode is derived from the old solution, with the same arbitrary
primitive data, input and start. No primitive extension or
outside-domain growth hypothesis is used in this transfer theorem. -/
theorem physicalSolution_mode_ae_transfer {C T Λ : Type*} {n : ℕ}
    [Fintype C] [Fintype T] [Fintype Λ] {H : ℝ} (hH : 0 ≤ H)
    (d : MindDriftData C n T Λ) (u q q' : ℝ → C → ℝ) (he : q =ᵐ[volume] q')
    (start : MindState C n T Λ) (w x : C(HorizonTime H, MindState C n T Λ))
    (hx : PhysicalFixedSolution hH d u q start w x) :
    PhysicalFixedSolution hH d u q' start w x := by
  obtain ⟨hx0, hphys, hi, hfix⟩ := hx
  have hf : (fun t ↦ assembledDrift d (u t) (q t) (x.IccExtend hH t)) =ᵐ[volume]
      (fun t ↦ assembledDrift d (u t) (q' t) (x.IccExtend hH t)) := by
    filter_upwards [he] with t ht
    rw [ht]
  have hi' := hi.congr_ae (ae_restrict_of_ae hf)
  refine ⟨hx0, hphys, hi', ?_⟩
  exact (reflectedForcing_congr_ae hH mindFloor _ _ hi hi' start w hf).symm.trans hfix

end
end MindFormal
