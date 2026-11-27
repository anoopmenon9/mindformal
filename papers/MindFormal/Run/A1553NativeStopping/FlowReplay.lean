/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/
import MindFormal.Run.A1553NativeStopping.Wiener
import MindFormal.Run.A1067NativeFlowKernel.Version
import MindFormal.Tools.A1553NativeStopping.BorelFlow

set_option linter.style.header false

namespace MindFormal.A1553NativeStopping
noncomputable section
open Set Filter MeasureTheory GroupsWorld A914PrimitiveLaw A1067NativeFlowKernel
open scoped NNReal

variable {N n p q m k : ℕ}
  (I : EquationInstance N n (Fin p) (Fin q) (Fin m)) (hI : HSInstanceAdmission I)
  (inp : InputFamily N) (H ρ U R : ℝ≥0)

/-- The same Wiener code works jointly in all localized flow parameters.
The corresponding solution is the reflected equation against the original rows. -/
theorem exists_driverFlow (w : Fin k → Fin N) :
    ∃ G : WienerBank m → C(Par N n p q k, C(HorizonTime (H : ℝ), St N n p q)),
      Measurable G ∧
      ∀ θ, (fun ω : Canon (driverLaw m) ↦ G (toPrim (driverLaw m) ω).2 θ) =ᵐ[
          (driverLaw m).completion]
        pathOn H (flowSol I hI inp H ρ U R (driver_brownian m) (canon_null _) w θ)
          (flowSol_spec I hI inp H ρ U R (driver_brownian m) (canon_null _) w θ).1 := by
  obtain ⟨Y, hm, hs, hc⟩ :=
    exists_flowVersion I hI inp H ρ U R (driver_brownian m) (canon_null _) w
  obtain ⟨F, hF, hFY⟩ := exists_borelFlow hm hc
  refine ⟨F ∘ driverSample, hF.comp measurable_driverSample, fun θ ↦ ?_⟩
  have hid (u : DriverSample m) : driverSample u.2 = u :=
    Prod.ext (Subsingleton.elim _ _) rfl
  have hrep : (fun ω : Canon (driverLaw m) ↦ F (driverSample (toPrim (driverLaw m) ω).2) θ)
      =ᵐ[(driverLaw m).completion] Y θ := by
    filter_upwards [hFY] with u hEq
    rw [show toPrim (driverLaw m) u = u from rfl, hid u]
    exact hEq θ
  exact hrep.trans (hs θ)

end
end MindFormal.A1553NativeStopping
