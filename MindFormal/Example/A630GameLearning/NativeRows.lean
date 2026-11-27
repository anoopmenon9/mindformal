import MindFormal.Example.A630GameLearning.Admission
import MindFormal.Tools.A617Judgment.SupportAffineIdentity

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A630GameLearning.Source
noncomputable section
open Set A617Judgment.SupportLearning
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

def nativeData (epsilon : ℝ) : MindDriftData (Fin 4) 2 Unit Unit :=
  (withFunctions (data.toInstance data_admitted 1) epsilon).drift

theorem mind_drift (a : Fin 2) (epsilon : ℝ) :
    (mind a epsilon).drift = nativeData epsilon := rfl

def nativeDrive (epsilon : ℝ) (u q : Fin 4→ℝ) (z : State) : Fin 4→ℝ :=
  fun i ↦ drive epsilon (u i) (q i) (mindValue z i)
def nativeGain (epsilon : ℝ) (u : Fin 4→ℝ) (z : State) : ℝ :=
  gain epsilon (fun a b ↦ |assembledResidual (nativeData epsilon) u z a b|)
def nativeReward (u : Fin 4→ℝ) : Fin 2→ℝ :=
  fun b ↦ if b=0 then 8*u 2 else u 3

theorem native_gain_bounds {epsilon : ℝ} (he : 0 ≤ epsilon) (u : Fin 4→ℝ) (z : State) :
    epsilon ≤ nativeGain epsilon u z ∧ nativeGain epsilon u z ≤ 3*epsilon :=
  gain_bounds he _ (by intro a b; exact abs_nonneg _)

theorem native_inputs (epsilon : ℝ) (u q : Fin 4→ℝ) (z : State) (i : Fin 4) :
    assembledInputs (nativeData epsilon) u q z i =
      max (nativeDrive epsilon u q z i - epsilon*mindTrace z i () +
        ∑ j, mindRelation z i j*mindActivity z j) 0 := by
  simp [nativeData,assembledInputs,nativeDrive,RationalMind.toInstance,
    EquationInstance.drift,withFunctions,data,positivePartTransform,oneContentDriftData,rawInput,sub_eq_add_neg]

theorem native_relation (epsilon : ℝ) (u q : Fin 4→ℝ) (z : State) (i j : Fin 4) :
    assembledDrift (nativeData epsilon) u q z (.inl (i,j)) =
      relationWriter (1/2) (nativeGain epsilon u z) (nativeDrive epsilon u q z)
        (mindActivity z) (fun k ↦ mindTrace z k ()) (mindRelation z) i j := by
  rw [relationWriter_expanded]
  simp [nativeGain,nativeDrive,assembledDrift,nativeData,RationalMind.toInstance,
    EquationInstance.drift,withFunctions,data,mul_comm]

theorem native_parameters (epsilon : ℝ) :
    (nativeData epsilon).activity.ν = 1 ∧ (nativeData epsilon).activity.σ = 3/10 ∧
    (nativeData epsilon).activity.g = 1/40 ∧
    (∀ l, (nativeData epsilon).rate l = 1) ∧ (nativeData epsilon).τ () = 1 := by
  norm_num [nativeData,data,RationalMind.toInstance,EquationInstance.drift,withFunctions]

theorem native_eta (epsilon : ℝ) (b : Fin 2) :
    (nativeData epsilon).η b = Comparison.rate b := by
  fin_cases b <;>
    norm_num [nativeData,Comparison.rate,data,RationalMind.toInstance,EquationInstance.drift,withFunctions]

theorem native_presence_derivative (epsilon : ℝ) (r : Unit→ℝ) (hr : 0 ≤ r) :
    (nativeData epsilon).presenceDerivative r () = 1 := by
  have hh := data.presenceDerivative_eq data_admitted r hr ()
  change (data.drift data_admitted).presenceDerivative r () = 1
  simpa only [data,Rat.cast_one] using hh

theorem native_presence (epsilon : ℝ) (r : Unit→ℝ) :
    (nativeData epsilon).presence r = r () := by
  simp [nativeData,data,RationalMind.toInstance,EquationInstance.drift,withFunctions]

theorem native_response (epsilon : ℝ) (z : Fin 2→ℝ) (b : Fin 2) :
    (nativeData epsilon).response z b = z b := by
  fin_cases b <;> simp [nativeData,data,RationalMind.toInstance,EquationInstance.drift,
    withFunctions,Fin.sum_univ_two]

theorem native_reward (epsilon : ℝ) (u : Fin 4→ℝ) (b : Fin 2) :
    (nativeData epsilon).reward u b = nativeReward u b := by
  change (∑ i : {i // i ∈ data.primary}, (data.delivery b i : ℝ)*u i) = nativeReward u b
  rw [← Finset.sum_subtype data.primary (fun _ ↦ Iff.rfl)
    (fun j : Fin 4 ↦ (data.delivery b j : ℝ)*u j)]
  fin_cases b <;> norm_num [data,nativeReward]

theorem native_residual (epsilon : ℝ) (u : Fin 4→ℝ) (z : State)
    (hz : PhysicalMindState z) (b : Fin 2) :
    assembledResidual (nativeData epsilon) u z () b = nativeReward u b +
      ∑ j, (mindActivity z j-2*mindTrace z j ())*mindValue z j b () := by
  unfold assembledResidual
  rw [native_reward]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  unfold assembledPresenceRate
  rw [Fintype.sum_unique,native_presence_derivative epsilon _ (hz.2 j),native_presence,
    (native_parameters epsilon).2.2.2.1,(native_parameters epsilon).2.2.2.2]
  ring

theorem native_value_row (epsilon : ℝ) (u q : Fin 4→ℝ) (z : State)
    (hz : PhysicalMindState z) (i : Fin 4) (b : Fin 2) :
    assembledDrift (nativeData epsilon) u q z (.inr (.inr (.inl (i,b,())))) =
      Comparison.rate b*mindTrace z i ()*(nativeReward u b +
        ∑ j, (mindActivity z j-2*mindTrace z j ())*mindValue z j b ()) := by
  simp only [assembledDrift,Sum.elim_inr,Sum.elim_inl,native_presence,native_response]
  rw [native_residual epsilon u z hz,native_eta]
  ring

end
end MindFormal.A630GameLearning.Source
