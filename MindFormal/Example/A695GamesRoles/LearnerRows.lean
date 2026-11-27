import MindFormal.Example.A695GamesRoles.LearnerAdmission
import MindFormal.Tools.A617Judgment.SupportAffineIdentity

set_option linter.style.header false
set_option linter.style.longLine false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695GamesRoles.Learner
noncomputable section
open Set A617Judgment.SupportLearning
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

variable (a : Fin 2) (K : ℕ) (epsilon : ℝ) (he : 0 < epsilon)

def nativeData : MindDriftData (Fin 7) 2 Unit Unit := (mind a K epsilon he).drift

def reward (u : Fin 7 → ℝ) (b : Fin 2) : ℝ :=
  (K:ℝ)*(if b=0 then u 5 else u 6)

theorem native_parameters :
    (nativeData a K epsilon he).activity.ν=(epsilon^3)⁻¹ ∧
    (nativeData a K epsilon he).activity.σ=3/10 ∧
    (nativeData a K epsilon he).activity.g=1/10000000000 ∧
    (∀ l, (nativeData a K epsilon he).rate l=epsilon^3) ∧
    (nativeData a K epsilon he).τ ()=1 := by
  norm_num [nativeData,mind,withFunctions,RationalMind.toInstance,groupData,data,
    EquationInstance.drift]

theorem native_inputs (u q : Fin 7 → ℝ) (z : State) (i : Fin 7) :
    assembledInputs (nativeData a K epsilon he) u q z i=
      max (A630GameLearning.Source.drive (epsilon^6) (u i) (q i) (mindValue z i)-
        epsilon^6*mindTrace z i ()+∑ j,mindRelation z i j*mindActivity z j) 0 := by
  simp [nativeData,assembledInputs,mind,withFunctions,RationalMind.toInstance,groupData,
    data,EquationInstance.drift,positivePartTransform,oneContentDriftData,rawInput,sub_eq_add_neg]

theorem native_presence (r : Unit → ℝ) :
    (nativeData a K epsilon he).presence r = r () := by
  simp [nativeData,mind,withFunctions,RationalMind.toInstance,groupData,data,
    EquationInstance.drift]

theorem native_presence_derivative (r : Unit → ℝ) (hr : 0 ≤ r) :
    (nativeData a K epsilon he).presenceDerivative r () = 1 := by
  have hh := data.presenceDerivative_eq data_admitted r hr ()
  change (data.drift data_admitted).presenceDerivative r () = 1
  simpa only [data,Rat.cast_one] using hh

theorem native_response (z : Fin 2 → ℝ) (b : Fin 2) :
    (nativeData a K epsilon he).response z b=z b := by
  fin_cases b <;> simp [nativeData,mind,withFunctions,RationalMind.toInstance,groupData,data,
    EquationInstance.drift,Fin.sum_univ_two]

theorem native_eta (b : Fin 2) :
    (nativeData a K epsilon he).η b=
      (if a=0 then epsilon^6 else epsilon)*(if b=0 then 36 else 72) := by
  by_cases ha : a=0 <;> fin_cases b <;>
    norm_num [nativeData,mind,withFunctions,RationalMind.toInstance,groupData,data,
      EquationInstance.drift,ha]

theorem native_beta : (nativeData a K epsilon he).β=1/2 := by
  norm_num [nativeData,mind,withFunctions,RationalMind.toInstance,groupData,data,
    EquationInstance.drift]

theorem native_reward (u : Fin 7 → ℝ) (b : Fin 2) :
    (nativeData a K epsilon he).reward u b=reward K u b := by
  change (∑ i : {i // i ∈ (groupData a K).primary},
    ((groupData a K).delivery b i:ℝ)*u i)=reward K u b
  rw [← Finset.sum_subtype (groupData a K).primary (fun _ ↦ Iff.rfl)
    (fun i : Fin 7 ↦ ((groupData a K).delivery b i:ℝ)*u i)]
  fin_cases b <;> norm_num [groupData,data,reward]

theorem native_trace (u q : Fin 7 → ℝ) (z : State) (i : Fin 7) :
    assembledDrift (nativeData a K epsilon he) u q z (.inr (.inr (.inr (i,()))))=
      epsilon^3*(mindActivity z i-mindTrace z i ()) := rfl

theorem native_residual (u : Fin 7 → ℝ) (z : State)
    (hz : PhysicalMindState z) (b : Fin 2) :
    assembledResidual (nativeData a K epsilon he) u z () b = reward K u b+
      ∑ j, (epsilon^3*(mindActivity z j-mindTrace z j ())-mindTrace z j ())*
        mindValue z j b () := by
  unfold assembledResidual
  rw [native_reward]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  unfold assembledPresenceRate
  rw [Fintype.sum_unique,native_presence_derivative a K epsilon he _ (hz.2 j),
    native_presence]
  norm_num [nativeData,mind,withFunctions,RationalMind.toInstance,groupData,data,
    EquationInstance.drift]

theorem native_value (u q : Fin 7 → ℝ) (z : State)
    (hz : PhysicalMindState z) (i : Fin 7) (b : Fin 2) :
    assembledDrift (nativeData a K epsilon he) u q z (.inr (.inr (.inl (i,b,()))))=
      (if a=0 then epsilon^6 else epsilon)*(if b=0 then 36 else 72)*mindTrace z i ()*
        (reward K u b+∑ j, (epsilon^3*(mindActivity z j-mindTrace z j ())-
          mindTrace z j ())*mindValue z j b ()) := by
  simp only [assembledDrift,Sum.elim_inr,Sum.elim_inl,native_presence,native_response]
  rw [native_residual a K epsilon he u z hz]
  rw [native_eta]
  ring

theorem native_relation (u q : Fin 7 → ℝ) (z : State) (i j : Fin 7) :
    assembledDrift (nativeData a K epsilon he) u q z (.inl (i,j))=
      relationWriter (1/2)
        (A630GameLearning.Source.gain (epsilon^6)
          (fun t b ↦ |assembledResidual (nativeData a K epsilon he) u z t b|))
        (fun k ↦ A630GameLearning.Source.drive (epsilon^6) (u k) (q k) (mindValue z k))
        (mindActivity z) (fun k ↦ mindTrace z k ()) (mindRelation z) i j := by
  rw [relationWriter_expanded]
  simp only [assembledDrift,Sum.elim_inl,native_beta,native_presence]
  change ((1-(1/2:ℝ))*mindTrace z j ()*
      (A630GameLearning.Source.drive (epsilon^6) (u i) (q i) (mindValue z i)-
        ∑ l,mindRelation z i l*mindActivity z l)+
      (1/2:ℝ)*mindActivity z i*(mindTrace z j ()-mindRelation z i j))*
      A630GameLearning.Source.gain (epsilon^6)
        (fun t b ↦ |assembledResidual (nativeData a K epsilon he) u z t b|)=_
  ring

end
end MindFormal.A695GamesRoles.Learner
