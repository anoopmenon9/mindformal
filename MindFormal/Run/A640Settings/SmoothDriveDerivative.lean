import MindFormal.Run.A640Settings.SmoothDrive
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A640Settings
noncomputable section

def inputPulseDerivative : (ℝ×ℝ) →L[ℝ] ℝ :=
  ContinuousLinearMap.fst ℝ ℝ ℝ+ContinuousLinearMap.snd ℝ ℝ ℝ

theorem smoothDrive_hasFDerivAt_zero (u q : ℝ) :
    HasFDerivAt (fun z : (ℝ×ℝ)×TwoValues ↦ smoothDrive z.1.1 z.1.2 z.2)
      (inputPulseDerivative.comp (ContinuousLinearMap.fst ℝ (ℝ×ℝ) TwoValues)) ((u,q),0) := by
  let V : ((ℝ×ℝ)×TwoValues) →L[ℝ] TwoValues := ContinuousLinearMap.snd ℝ (ℝ×ℝ) TwoValues
  let p (b : Fin 2) : ((ℝ×ℝ)×TwoValues) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : Unit ↦ ℝ) ()).comp
      ((ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : Fin 2 ↦ Unit → ℝ) b).comp V)
  have hp (b : Fin 2) : HasFDerivAt (fun z : (ℝ×ℝ)×TwoValues ↦ (z.2 b ())^2)
      (0 : ((ℝ×ℝ)×TwoValues) →L[ℝ] ℝ) ((u,q),0) := by
    simpa [p,V] using (p b).hasFDerivAt (x:=((u,q),0)) |>.pow 2
  have hS : HasFDerivAt (fun z : (ℝ×ℝ)×TwoValues ↦ squaredBank z.2)
      (0 : ((ℝ×ℝ)×TwoValues) →L[ℝ] ℝ) ((u,q),0) := by
    simpa only [squaredBank,Pi.add_def,add_zero] using (hp 0).add (hp 1)
  have hden := (hasFDerivAt_const (1:ℝ) ((u,q),0)).add hS
  have hinv := (hasFDerivAt_inv (by norm_num [squaredBank] :
    (1+squaredBank (0:TwoValues))≠0)).comp ((u,q),0) hden
  have hM : HasFDerivAt (fun z : (ℝ×ℝ)×TwoValues ↦ smoothMagnitude z.2)
      (0 : ((ℝ×ℝ)×TwoValues) →L[ℝ] ℝ) ((u,q),0) := by
    convert hS.mul hinv using 1 <;>
      simp [smoothMagnitude,squaredBank,div_eq_mul_inv,Pi.mul_def,Pi.add_def,Function.comp_def]
  have hU := (inputPulseDerivative.comp (ContinuousLinearMap.fst ℝ (ℝ×ℝ) TwoValues)).hasFDerivAt
    (x:=((u,q),0))
  convert hU.mul ((hasFDerivAt_const (1:ℝ) ((u,q),0)).add hM) using 1 <;>
    simp [inputPulseDerivative,smoothDrive,smoothMagnitude,squaredBank,Pi.mul_def,Pi.add_def]

end
end MindFormal.A640Settings
