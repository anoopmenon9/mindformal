import MindFormal.Example.ReceiptTiming.Mind
import MindFormal.Tools.ReceiptTiming.MatrixTransport

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.ReceiptTiming
noncomputable section
open Set
open scoped BigOperators
attribute [local instance] Classical.decEq

theorem presence_eq (ε : ℝ) (r : Unit → ℝ) : (mind ε).drift.presence r = r () := by
  simp [mind,EquationInstance.drift,RationalMind.toInstance,data]

theorem presence_derivative (ε : ℝ) (r : Unit → ℝ) (hr : 0 ≤ r) :
    (mind ε).drift.presenceDerivative r () = 1 := by
  have h := data.presenceDerivative_eq data_admissible r hr ()
  rw [show (mind ε).drift.presenceDerivative =
    (data.drift data_admissible).presenceDerivative from rfl]
  convert h using 1
  norm_num [data]

theorem response_eq (ε : ℝ) (z : Fin 2 → ℝ) (d : Fin 2) :
    (mind ε).drift.response z d = z d := by
  fin_cases d <;> simp [mind,EquationInstance.drift,RationalMind.toInstance,data]

theorem reward_eq (ε : ℝ) (u : Content → ℝ) (d : Fin 2) :
    (mind ε).drift.reward u d = ε⁻¹*u (if d=0 then 2 else 3) := by
  change ε⁻¹*(∑ i : {i // i ∈ data.primary}, (data.delivery d i.val : ℝ)*u i.val) = _
  rw [← Finset.sum_subtype data.primary (fun _ ↦ Iff.rfl)
    (fun i ↦ (data.delivery d i : ℝ)*u i)]
  fin_cases d <;> norm_num [data]

theorem presence_rate (ε : ℝ) (s : MindState Content 2 Unit Unit)
    (hs : PhysicalMindState s) (i : Content) :
    assembledPresenceRate (mind ε).drift s i = mindActivity s i-mindTrace s i () := by
  simp only [assembledPresenceRate,Fintype.sum_unique,presence_derivative ε _ (hs.2 i)]
  norm_num [mind,EquationInstance.drift,RationalMind.toInstance,data]

theorem residual_eq (ε : ℝ) (s : MindState Content 2 Unit Unit)
    (hs : PhysicalMindState s) (u : Content → ℝ) (d : Fin 2) :
    assembledResidual (mind ε).drift u s () d = ε⁻¹*u (if d=0 then 2 else 3)+
      ∑ j,(mindActivity s j-2*mindTrace s j ())*mindValue s j d () := by
  unfold assembledResidual
  rw [reward_eq]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [presence_rate ε s hs j,presence_eq]
  norm_num [mind,EquationInstance.drift,RationalMind.toInstance,data]
  left
  ring

/-- The full matrix coefficient in III, including primary-content values. -/
theorem value_matrix (ε : ℝ) (s : MindState Content 2 Unit Unit)
    (hs : PhysicalMindState s) (u q : Content → ℝ) (d : Fin 2) (i : Content) :
    assembledDrift (mind ε).drift u q s (.inr (.inr (.inl (i,d,())))) =
      (mind ε).η d*mindTrace s i ()*(ε⁻¹*u (if d=0 then 2 else 3))+
      matrixApply (contentTransport ((mind ε).η d) 1 (fun j ↦ mindTrace s j ())
        (fun j ↦ mindActivity s j-mindTrace s j ())) (fun j ↦ mindValue s j d ()) i := by
  change (mind ε).drift.presence (mindTrace s i)*(mind ε).η d*
    (mind ε).drift.response (assembledResidual (mind ε).drift u s ()) d = _
  rw [presence_eq,response_eq,residual_eq ε s hs u d]
  convert full_content_drift ((mind ε).η d) 1 (ε⁻¹*u (if d=0 then 2 else 3))
    (fun j ↦ mindTrace s j ()) (fun j ↦ mindActivity s j-mindTrace s j ())
    (fun j ↦ mindValue s j d ()) i using 1
  simp only [div_one,sub_sub]
  congr 2
  ring

end
end MindFormal.ReceiptTiming
