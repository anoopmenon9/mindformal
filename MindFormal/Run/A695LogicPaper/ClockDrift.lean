import MindFormal.Run.A695LogicPaper.ClockAdmission

set_option linter.style.header false

namespace MindFormal.A695LogicPaper.ClockTransport
noncomputable section
open scoped NNReal BigOperators

variable {N n : ℕ} {V Λ J : Type*} [Fintype V] [Fintype Λ] [Fintype J]

omit [Fintype V] [Fintype J] in
/-- D4 and the actual derivative of the same presence function acquire
the physical rate factor. -/
theorem presence_rate (I : EquationInstance N n V Λ J) (γ : ℝ≥0) (hγ : 0 < γ)
    (s : MindState (Fin N) n V Λ) (i : Fin N) :
    assembledPresenceRate (rescale I γ hγ).drift s i=
      γ*assembledPresenceRate I.drift s i := by
  simp only [assembledPresenceRate,rescale,EquationInstance.drift,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l _
  ring

omit [Fintype V] [Fintype J] in
/-- Every value residual, at every horizon and component, has the
same physical rate factor. Primary delivery and all contributors remain. -/
theorem residual (I : EquationInstance N n V Λ J) (γ : ℝ≥0) (hγ : 0 < γ)
    (u : Fin N → ℝ) (s : MindState (Fin N) n V Λ) (a : V) (b : Fin n) :
    assembledResidual (rescale I γ hγ).drift u s a b=
      γ*assembledResidual I.drift u s a b := by
  rw [assembledResidual,assembledResidual]
  simp_rw [presence_rate]
  change (γ:ℝ)*I.delivery _ b+∑ j, ((γ:ℝ)*assembledPresenceRate I.drift s j-
    I.presence (mindTrace s j)/(I.τ a/γ))*mindValue s j b a=_
  rw [mul_add,Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  simp only [div_div_eq_mul_div,EquationInstance.drift]
  ring

omit [Fintype V] [Fintype J] in
/-- Physical time multiplies the complete I/II/III/D4 drift, with both
relation writers, all value components and the self-including pool. -/
theorem drift (I : EquationInstance N n V Λ J) (γ : ℝ≥0) (hγ : 0 < γ)
    (u q : Fin N → ℝ) (s : MindState (Fin N) n V Λ) :
    assembledDrift (rescale I γ hγ).drift u q s=
      (γ:ℝ) • assembledDrift I.drift u q s := by
  have hres : (fun a b ↦ |assembledResidual (rescale I γ hγ).drift u s a b|)=
      (γ:ℝ) • (fun a b ↦ |assembledResidual I.drift u s a b|) := by
    funext a b
    simp only [residual,abs_mul,abs_of_nonneg (NNReal.coe_nonneg γ),Pi.smul_apply,smul_eq_mul]
  have hinput : assembledInputs (rescale I γ hγ).drift u q s=assembledInputs I.drift u q s := rfl
  funext c
  rcases c with ij | i | iba | il
  · change _*((γ:ℝ)*I.gain _)=γ*(_*I.gain _)
    rw [hres,inv_smul_smul₀ (NNReal.coe_ne_zero.mpr hγ.ne')]
    simp only [rescale,EquationInstance.drift]
    ring
  · change ((γ:ℝ)*I.activity.ν)*(normalizedTarget I.activity.σ I.activity.g
      (assembledInputs (rescale I γ hγ).drift u q s) i-mindActivity s i)=
        γ*(I.activity.ν*(normalizedTarget I.activity.σ I.activity.g
          (assembledInputs I.drift u q s) i-mindActivity s i))
    rw [hinput]
    ring
  · change I.presence _*((γ:ℝ)*I.η _)*I.response
      ((γ:ℝ)⁻¹ • assembledResidual (rescale I γ hγ).drift u s iba.2.2) iba.2.1=_
    have hr : assembledResidual (rescale I γ hγ).drift u s iba.2.2=
        (γ:ℝ) • assembledResidual I.drift u s iba.2.2 := by
      funext b
      exact residual I γ hγ u s iba.2.2 b
    rw [hr,inv_smul_smul₀ (NNReal.coe_ne_zero.mpr hγ.ne')]
    change _=γ*(I.presence _*I.η _*I.response _ _)
    ring
  · change ((γ:ℝ)*I.rate il.2)*(mindActivity s il.1-mindTrace s il.1 il.2)=
      γ*(I.rate il.2*(mindActivity s il.1-mindTrace s il.1 il.2))
    ring

end
end MindFormal.A695LogicPaper.ClockTransport
