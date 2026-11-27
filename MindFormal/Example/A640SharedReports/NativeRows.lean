import MindFormal.Example.A640SharedReports.ComparisonValues
import MindFormal.Example.A640SharedReports.TargetComparison

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A640SharedReports.Source
noncomputable section
open Set A617Judgment.SupportLearning
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

def nativeData (floor flip:Bool) (epsilon:ℝ):MindDriftData (Fin 3) 2 Unit Unit:=
  (withFunctions ((data floor flip true).toInstance (data_admitted floor flip true) 1)
    ⟨0,by simp [data,RationalMind.toInstance]⟩
    ⟨1,by simp [data,RationalMind.toInstance]⟩ epsilon).drift

theorem mind_drift {A:Type} [Fintype A] (a:A) (floor flip fanout:Bool) (epsilon noise:ℝ):
    (mind a floor flip fanout epsilon noise).drift=nativeData floor flip epsilon:=rfl

def nativeDrive (epsilon:ℝ) (u q:Fin 3→ℝ) (z:State):Fin 3→ℝ:=
  fun i ↦ drive epsilon (u i) (q i) (mindValue z i)
def nativeGain (floor flip:Bool) (epsilon:ℝ) (u:Fin 3→ℝ) (z:State):ℝ:=
  gain epsilon (fun a b ↦ |assembledResidual (nativeData floor flip epsilon) u z a b|)
def nativeReward (epsilon:ℝ) (u:Fin 3→ℝ):Fin 2→ℝ:=
  fun b ↦ epsilon*Saturation.ratio (u (if b=0 then 0 else 1))
def nativeEta (flip:Bool) (b:Fin 2):ℝ:=
  if flip then (if b=0 then 2 else 1) else (if b=0 then 1 else 2)

theorem native_eta_bounds (flip:Bool) (b:Fin 2):nativeEta flip b∈Icc (0:ℝ) 2:=by
  unfold nativeEta
  split_ifs <;> norm_num

theorem native_gain_bounds (floor flip:Bool) {epsilon:ℝ} (he:0≤epsilon) (u:Fin 3→ℝ) (z:State):
    teachingGain≤nativeGain floor flip epsilon u z ∧
      nativeGain floor flip epsilon u z≤teachingGain*(1+2*epsilon):=
  gain_bounds he _ (by intro a b;exact abs_nonneg _)

theorem native_reward_bound {epsilon:ℝ} (he:0≤epsilon) (u:Fin 3→ℝ) (hu:0≤u) (b:Fin 2):
    |nativeReward epsilon u b|≤epsilon:=by
  have hr:=Saturation.ratio_bounds (hu (if b=0 then 0 else 1))
  unfold nativeReward
  rw [abs_of_nonneg (mul_nonneg he hr.1)]
  nlinarith

theorem native_inputs (floor flip:Bool) (epsilon:ℝ) (u q:Fin 3→ℝ) (z:State):
    assembledInputs (nativeData floor flip epsilon) u q z=
      fullInputs (nativeDrive epsilon u q z) (mindActivity z) (mindRelation z):=by
  funext i
  simp [nativeData,assembledInputs,fullInputs,nativeDrive,RationalMind.toInstance,
    EquationInstance.drift,withFunctions,data,positivePartTransform,oneContentDriftData,rawInput]

theorem native_relation (floor flip:Bool) (epsilon:ℝ) (u q:Fin 3→ℝ) (z:State) (i j:Fin 3):
    assembledDrift (nativeData floor flip epsilon) u q z (.inl (i,j))=
      relationWriter (1/2) (nativeGain floor flip epsilon u z) (nativeDrive epsilon u q z)
        (mindActivity z) (fun k ↦ mindTrace z k ()) (mindRelation z) i j:=by
  rw [relationWriter_expanded]
  simp [nativeGain,nativeDrive,assembledDrift,nativeData,RationalMind.toInstance,
    EquationInstance.drift,withFunctions,data,mul_comm]

theorem native_rate (floor flip:Bool) (epsilon:ℝ) (l:Unit):
    (nativeData floor flip epsilon).rate l=1000000:=by
  norm_num [nativeData,data,RationalMind.toInstance,EquationInstance.drift,withFunctions]

theorem native_horizon (floor flip:Bool) (epsilon:ℝ):
    (nativeData floor flip epsilon).τ ()=1:=by
  norm_num [nativeData,data,RationalMind.toInstance,EquationInstance.drift,withFunctions]

theorem native_eta (floor flip:Bool) (epsilon:ℝ) (b:Fin 2):
    (nativeData floor flip epsilon).η b=nativeEta flip b:=by
  cases flip <;> fin_cases b <;>
    norm_num [nativeData,nativeEta,data,RationalMind.toInstance,EquationInstance.drift,withFunctions]

theorem native_presence_derivative (floor flip:Bool) (epsilon:ℝ) (r:Unit→ℝ) (hr:0≤r):
    (nativeData floor flip epsilon).presenceDerivative r ()=1:=by
  change (comparisonData floor).presenceDerivative r ()=1
  exact comparison_presence_derivative floor r hr

theorem native_presence (floor flip:Bool) (epsilon:ℝ) (r:Unit→ℝ):
    (nativeData floor flip epsilon).presence r=r ():=by
  simp [nativeData,data,RationalMind.toInstance,EquationInstance.drift,withFunctions]

theorem native_response (floor flip:Bool) (epsilon:ℝ) (z:Fin 2→ℝ) (b:Fin 2):
    (nativeData floor flip epsilon).response z b=z b:=by
  fin_cases b <;> simp [nativeData,data,RationalMind.toInstance,EquationInstance.drift,withFunctions,Fin.sum_univ_two]

theorem native_residual (floor flip:Bool) (epsilon:ℝ) (u:Fin 3→ℝ) (z:State)
    (hz:PhysicalMindState z) (b:Fin 2):
    assembledResidual (nativeData floor flip epsilon) u z () b=nativeReward epsilon u b+
      ∑ j,(1000000*mindActivity z j-1000001*mindTrace z j ())*mindValue z j b ():=by
  unfold assembledResidual
  have hrew:(nativeData floor flip epsilon).reward u b=nativeReward epsilon u b:=by
    fin_cases b <;> rfl
  rw [hrew]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  unfold assembledPresenceRate
  rw [Fintype.sum_unique,native_presence_derivative floor flip epsilon _ (hz.2 j),native_presence,
    native_rate,native_horizon]
  change (1*1000000*(mindActivity z j-mindTrace z j ())-mindTrace z j ()/1)*mindValue z j b ()=_
  ring

theorem native_value_row (floor flip:Bool) (epsilon:ℝ) (u q:Fin 3→ℝ) (z:State)
    (hz:PhysicalMindState z) (i:Fin 3) (b:Fin 2):
    assembledDrift (nativeData floor flip epsilon) u q z (.inr (.inr (.inl (i,b,()))))=
      valueWriter (nativeEta flip b) 1000000 1 (nativeReward epsilon u)
        (mindActivity z) (fun j ↦ mindTrace z j ()) (fun j b ↦ mindValue z j b ()) i b:=by
  simp only [assembledDrift,Sum.elim_inr,Sum.elim_inl,native_presence,native_response]
  rw [native_residual floor flip epsilon u z hz]
  rw [native_eta]
  unfold valueWriter valueCoefficient
  simp only [div_one,Fin.sum_univ_three]
  ring

end
end MindFormal.A640SharedReports.Source
