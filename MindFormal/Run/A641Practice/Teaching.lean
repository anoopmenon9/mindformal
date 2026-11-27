import MindFormal.Run.A641Practice.Writers
import MindFormal.Tools.A641Practice.Teaching

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A641Practice
noncomputable section
open Set MeasureTheory
open scoped BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable
variable {C T Λ E : Type*} {n K : ℕ} [Fintype C] [Fintype Λ] [MeasurableSpace E]

def factorBit (z : Bool) : ℝ := if z then 1 else 0
def jointBit (Z : Fin K → Bool) : ℝ := if ∀ j, Z j=true then 1 else 0

theorem joint_bit_factor (Z : Fin K → Bool) (j : Fin K) :
    jointBit Z*factorBit (Z j)=jointBit Z := by
  unfold jointBit
  split_ifs with h
  · simp [factorBit,h j]
  · ring

/-- h_profiles and h_average for the named teaching comparison.
The occupation is the specified elapsed-time law, not episode counts.
The predictive read includes the entire native row; the profile hold
sets its other predictors to zero only in this comparison. -/
structure TeachingProfiles (d : MindDriftData C n T Λ) (factors : Fin K → C)
    (outcome : C) (W : Fin K → ℝ) (Ccue xcue eteach xteach m₁ m₂ mcap : ℝ) where
  input : E → C → ℝ
  pulse : E → C → ℝ
  state : E → MindState C n T Λ
  Z : E → Fin K → Bool
  occupation : Measure E
  probability : IsProbabilityMeasure occupation
  distinct : Function.Injective factors
  sender_presence : ∀ e j, d.presence (mindTrace (state e) (factors j))=Ccue*factorBit (Z e j)
  receiver_activity : ∀ e, mindActivity (state e) outcome=xteach*jointBit (Z e)
  receiver_drive : ∀ e, d.drive (input e outcome) (pulse e outcome) (mindValue (state e) outcome)=
    eteach*jointBit (Z e)
  links : ∀ e j, mindRelation (state e) outcome (factors j)=W j
  complete_prediction : ∀ e, (∑ l, mindRelation (state e) outcome l*mindActivity (state e) l)=
    xcue*∑ k, W k*factorBit (Z e k)
  integrable_pair : ∀ j k, Integrable (fun e ↦
    d.gain (fun a b ↦ |assembledResidual d (input e) (state e) a b|)*
      (factorBit (Z e j)*factorBit (Z e k))) occupation
  integrable_joint : Integrable (fun e ↦
    d.gain (fun a b ↦ |assembledResidual d (input e) (state e) a b|)*jointBit (Z e)) occupation
  moment_single : ∀ j, (∫ e,
    d.gain (fun a b ↦ |assembledResidual d (input e) (state e) a b|)*factorBit (Z e j) ∂occupation)=m₁
  moment_pair : ∀ j k, j≠k → (∫ e,
    d.gain (fun a b ↦ |assembledResidual d (input e) (state e) a b|)*
      (factorBit (Z e j)*factorBit (Z e k)) ∂occupation)=m₂
  moment_joint : (∫ e,
    d.gain (fun a b ↦ |assembledResidual d (input e) (state e) a b|)*jointBit (Z e) ∂occupation)=mcap

namespace TeachingProfiles
variable {d : MindDriftData C n T Λ} {factors : Fin K → C} {outcome : C} {W : Fin K → ℝ}
  {Ccue xcue eteach xteach m₁ m₂ mcap : ℝ}
  (P : TeachingProfiles (E:=E) d factors outcome W Ccue xcue eteach xteach m₁ m₂ mcap)

def meanWriter (j : Fin K) : ℝ := ∫ e,
  assembledDrift d (P.input e) (P.pulse e) (P.state e) (.inl (outcome,factors j)) ∂P.occupation

theorem pair_moment (j k : Fin K) :
    (∫ e,
      d.gain (fun a b ↦ |assembledResidual d (P.input e) (P.state e) a b|)*
      (factorBit (P.Z e j)*factorBit (P.Z e k)) ∂P.occupation)=if j=k then m₁ else m₂ := by
  by_cases h : j=k
  · subst k
    have hz e : factorBit (P.Z e j)*factorBit (P.Z e j)=factorBit (P.Z e j) := by
      cases P.Z e j <;> norm_num [factorBit]
    simp_rw [hz]
    simpa using P.moment_single j
  · rw [ite_eq_right h]
    exact P.moment_pair j k h

theorem mean_writer (j : Fin K) :
    P.meanWriter j=Ccue*((1-d.β)*eteach+d.β*xteach)*mcap-
      teachingMatrix ((1-d.β)*Ccue*xcue) (d.β*xteach) m₁ m₂ mcap W j := by
  have hpoint e : assembledDrift d (P.input e) (P.pulse e) (P.state e) (.inl (outcome,factors j))=
    Ccue*((1-d.β)*eteach+d.β*xteach)*
      (d.gain (fun a b ↦ |assembledResidual d (P.input e) (P.state e) a b|)*jointBit (P.Z e))-
    ((1-d.β)*Ccue*xcue)*∑ k,
      (d.gain (fun a b ↦ |assembledResidual d (P.input e) (P.state e) a b|)*
          (factorBit (P.Z e j)*factorBit (P.Z e k)))*W k-
    (d.β*xteach)*(d.gain (fun a b ↦ |assembledResidual d (P.input e) (P.state e) a b|)*jointBit (P.Z e))*W j := by
    dsimp only [assembledDrift,Sum.elim_inl]
    rw [P.sender_presence,P.receiver_activity,P.receiver_drive,P.links,P.complete_prediction]
    have hs : (∑ k,
        (d.gain (fun a b ↦ |assembledResidual d (P.input e) (P.state e) a b|)*
            (factorBit (P.Z e j)*factorBit (P.Z e k)))*W k)=
        d.gain (fun a b ↦ |assembledResidual d (P.input e) (P.state e) a b|)*
            factorBit (P.Z e j)*(∑ k, W k*factorBit (P.Z e k)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      ring
    rw [hs]
    have hj := joint_bit_factor (P.Z e) j
    linear_combination d.gain (fun a b ↦ |assembledResidual d (P.input e) (P.state e) a b|)*
        Ccue*((1-d.β)*eteach+d.β*xteach)*hj
  have hcross : (∫ e, ∑ k,
      (d.gain (fun a b ↦ |assembledResidual d (P.input e) (P.state e) a b|)*
          (factorBit (P.Z e j)*factorBit (P.Z e k)))*W k ∂P.occupation)=
      (m₁-m₂)*W j+m₂*∑ k, W k := by
    rw [integral_finsetSum _ (fun k _ ↦ (P.integrable_pair j k).mul_const (W k))]
    simp_rw [integral_mul_const,P.pair_moment]
    have he (k : Fin K) : (if j=k then m₁ else m₂)*W k=
        m₂*W k+(if k=j then (m₁-m₂)*W j else 0) := by
      by_cases h : k=j
      · subst k; simp; ring
      · simp [h,Ne.symm h]
    simp_rw [he]
    simp only [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
    ring
  unfold meanWriter
  simp_rw [hpoint]
  have hi := integrable_finsetSum Finset.univ (fun k _ ↦ (P.integrable_pair j k).mul_const (W k))
  have hsub := integral_sub
    ((P.integrable_joint.const_mul (Ccue*((1-d.β)*eteach+d.β*xteach))).sub
      (hi.const_mul ((1-d.β)*Ccue*xcue)))
    ((P.integrable_joint.const_mul (d.β*xteach)).mul_const (W j))
  have hsub0 := integral_sub (P.integrable_joint.const_mul (Ccue*((1-d.β)*eteach+d.β*xteach)))
    (hi.const_mul ((1-d.β)*Ccue*xcue))
  simp only [Pi.sub_apply] at hsub hsub0
  rw [hsub,hsub0]
  rw [integral_const_mul,integral_const_mul,integral_mul_const,integral_const_mul,
    P.moment_joint,hcross]
  dsimp only [teachingMatrix,teachingPerp]
  ring

end TeachingProfiles
end
end MindFormal.A641Practice
