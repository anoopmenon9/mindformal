import MindFormal.Example.A617Judgment.SupportBaseline
import MindFormal.Tools.A617Judgment.SupportValueBound
import MindFormal.Tools.A617Judgment.SupportPolynomials
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A617Judgment.SupportLearning
noncomputable section
open Set MeasureTheory Episodes
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable
variable {d : ℕ} [NeZero d] {P : Parameters d}

omit [NeZero d]

namespace Curriculum
variable (D : Curriculum P)

theorem level_primary (s : Fin d) (b : Fin 2) :
    D.level s (primaryPort d b)=P.dp*D.reward b s := by
  have ho (b : Fin 2) : primaryPort d b ≠ optionPort s := (option_ne_primary s b).symm
  fin_cases b <;> simp [level,ho,primary_zero_ne_one,Ne.symm (primary_zero_ne_one d)]

theorem native_reward (s : Fin d) (b : Fin 2) :
    (canonicalPresenceData P.mind.drift).reward (D.level s) b=D.reward b s := by
  change P.dp⁻¹*D.level s (primaryPort d b)=D.reward b s
  rw [D.level_primary]
  field_simp [P.dp_pos.ne']

end Curriculum

def slowState (z : MindState (Port d) 2 Unit Unit) : Slow d → ℝ
  | .inl (i,j) => mindRelation z i j
  | .inr (i,b) => mindValue z i b ()

def slowCoordinate : Slow d → Coord d
  | .inl c => .inl c
  | .inr (i,b) => .inr (.inr (.inl (i,b,())))

theorem slowState_apply (z : MindState (Port d) 2 Unit Unit) (c : Slow d) :
    slowState z c=z (slowCoordinate c) := by cases c <;> rfl

namespace Parameters
variable (P : Parameters d)

theorem native_presence_derivative (r : Unit → ℝ) (hr : 0 ≤ r) :
    (canonicalPresenceData P.mind.drift).presenceDerivative r ()=1 := by
  simp only [canonicalPresenceData,EquationInstance.drift,mind,auxiliary,PageFamily.mind,
    canonicalPresenceGradient]
  rw [PageFamily.presence_fderiv false r hr]
  simp

theorem native_residual (D : Curriculum P) (s : Fin d)
    (z : MindState (Port d) 2 Unit Unit) (hz : PhysicalMindState z) (b : Fin 2) :
    assembledResidual (canonicalPresenceData P.mind.drift) (D.level s) z () b=
      D.reward b s+∑ j,(P.rate*mindActivity z j-(P.rate+1/P.τ)*mindTrace z j ())*
        mindValue z j b () := by
  rw [assembledResidual,D.native_reward]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  have hp := P.native_presence_derivative (mindTrace z j) (hz.2 j)
  change ((∑ l : Unit,(canonicalPresenceData P.mind.drift).presenceDerivative
    (mindTrace z j) l*P.rate*(mindActivity z j-mindTrace z j l))-
    mindTrace z j ()/P.τ)*mindValue z j b ()=_
  simp only [Fintype.sum_unique,hp,one_mul]
  ring

theorem native_III (D : Curriculum P) (s : Fin d)
    (z : MindState (Port d) 2 Unit Unit) (hz : PhysicalMindState z) (i : Port d) (b : Fin 2) :
    assembledDrift (canonicalPresenceData P.mind.drift) (D.level s) 0 z
      (.inr (.inr (.inl (i,b,()))))=
      valueWriter P.η P.rate P.τ (fun b ↦ D.reward b s) (mindActivity z)
        (fun j ↦ mindTrace z j ()) (fun j b ↦ mindValue z j b ()) i b := by
  change mindTrace z i ()*P.η*
    assembledResidual (canonicalPresenceData P.mind.drift) (D.level s) z () b=_
  rw [P.native_residual D s z hz]
  have heq : (∑ j,valueCoefficient P.rate P.τ (mindActivity z)
      (fun j ↦ mindTrace z j ()) i j*mindValue z j b ())=
      mindTrace z i ()*(∑ j,(P.rate*mindActivity z j-
        (P.rate+1/P.τ)*mindTrace z j ())*mindValue z j b ()) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    unfold valueCoefficient
    ring
  unfold valueWriter
  rw [heq]
  ring

theorem native_II (u : Port d → ℝ) (z : MindState (Port d) 2 Unit Unit) (i j : Port d) :
    assembledDrift (canonicalPresenceData P.mind.drift) u 0 z (.inl (i,j))=
      relationWriter P.β P.m (fun k ↦ u k*(P.ε+salience P.Ls (mindValue z k)))
        (mindActivity z) (fun k ↦ mindTrace z k ()) (mindRelation z) i j := by
  change ((1-P.β)*mindTrace z j ()*(drive P.ε P.Ls (u i) 0 (mindValue z i)-
    ∑ k,mindRelation z i k*mindActivity z k)+
    P.β*mindActivity z i*(mindTrace z j ()-mindRelation z i j))*P.m=_
  have hsum : (∑ k,instantMatrix P.β (mindActivity z) (fun k ↦ mindTrace z k ()) i j k*
      mindRelation z i k)=
      (1-P.β)*mindTrace z j ()*(∑ k,mindRelation z i k*mindActivity z k)+
        P.β*mindActivity z i*mindRelation z i j := by
    simp only [instantMatrix,add_mul,Finset.sum_add_distrib,ite_mul,zero_mul,
      Finset.sum_ite_eq,Finset.mem_univ,ite_true]
    congr 1
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k hk
    ring
  simp only [drive,zero_div,add_zero,relationWriter,instantForce,hsum]
  ring

end Parameters
end
end MindFormal.A617Judgment.SupportLearning
