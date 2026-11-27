import MindFormal.Example.A595Carried.CT1Path

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A595Carried.CT1
noncomputable section
open Set MeasureTheory CoholdingExample
open scoped NNReal BigOperators

variable {N : ℕ} (P : Parameters)

theorem native_relation (ε : ℝ) (s : State N) (u : Fin N → ℝ) (i j : Fin N) :
    assembledDrift (coefficients N P ε) u 0 s (.inl (i,j))=
      rowField (P.m : ℝ) (9/10) (mindActivity s) (fun k ↦ mindTrace s k ())
        u i (mindRelation s i) j := by
  change (_+_)*(coefficients N P ε).gain _=_
  simp only [coefficients_gain,coefficients_beta,coefficients_presence,coefficients_drive,
    Pi.zero_apply,zero_div,add_zero,rowField]
  ring

theorem native_trace (ε : ℝ) (s : State N) (u : Fin N → ℝ) (i : Fin N) :
    assembledDrift (coefficients N P ε) u 0 s (.inr (.inr (.inr (i,()))))=
      (P.rate : ℝ)*(mindActivity s i-mindTrace s i ()) := rfl

theorem native_value_zero (ε : ℝ) (s : State N) (u : Fin N → ℝ)
    (hv : ∀ i b a,mindValue s i b a=0) (i : Fin N) (b : Fin 1) (a : Unit) :
    assembledDrift (coefficients N P ε) u 0 s (.inr (.inr (.inl (i,b,a))))=0 := by
  change _*_*((coefficients N P ε).response _ b)=0
  rw [coefficients_response]
  have hδ : assembledResidual (coefficients N P ε) u s a 0=0 := by
    simp only [assembledResidual,coefficients_reward,hv,mul_zero,Finset.sum_const_zero,add_zero]
  rw [hδ,mul_zero]

namespace ControlledBank
variable {P} {H : ℝ≥0} {S : PhysicalState N 1 Unit Unit} {x u : ℝ → Fin N → ℝ}
  (B : ControlledBank P H S x u)

theorem native_relation_equation (ε : ℝ) (t : HorizonTime H) (i j : Fin N) :
    mindRelation (B.state t) i j=mindRelation S.val i j+
      ∫ s in (0 : ℝ)..(t : ℝ),assembledDrift (coefficients N P ε) (u s) 0 (B.state s) (.inl (i,j)) := by
  rw [B.relation t i j]
  congr 1
  apply intervalIntegral.integral_congr
  intro s _
  dsimp only
  rw [native_relation]
  rw [show mindActivity (B.state s)=x s from funext (B.activity s)]

theorem native_trace_equation (ε : ℝ) (t : ℝ) (i : Fin N) :
    mindTrace (B.state t) i ()=mindTrace S.val i ()+
      ∫ s in (0 : ℝ)..t,assembledDrift (coefficients N P ε) (u s) 0 (B.state s) (.inr (.inr (.inr (i,())))) := by
  have hx : Continuous (fun s ↦ x s i) := by
    have hh : (fun s ↦ x s i)=fun s ↦ mindActivity (B.state s) i := by
      funext s
      exact (B.activity s i).symm
    rw [hh]
    exact (continuous_apply (.inr (.inl i))).comp B.continuous
  rw [B.trace,filtered_equation hx]
  congr 1
  apply intervalIntegral.integral_congr
  intro s _
  dsimp only
  rw [native_trace,B.activity,B.trace]

theorem native_value_equation (ε : ℝ) (t : ℝ) (i : Fin N) (b : Fin 1) (a : Unit) :
    mindValue (B.state t) i b a=mindValue S.val i b a+
      ∫ s in (0 : ℝ)..t,assembledDrift (coefficients N P ε) (u s) 0 (B.state s) (.inr (.inr (.inl (i,b,a)))) := by
  have hs : mindValue S.val i b a=0 := by rw [← B.initial]; exact B.value 0 i b a
  simp only [B.value,hs,native_value_zero P ε _ _ (fun _ _ _ ↦ B.value _ _ _ _),
    intervalIntegral.integral_zero,add_zero]

end ControlledBank
end
end MindFormal.A595Carried.CT1
