import MindFormal.Example.A617Judgment.SupportReadCertificate
import MindFormal.Example.A617Judgment.SupportQueryInput
import MindFormal.Tools.A617Judgment.SupportReferenceExtras
set_option linter.style.header false

namespace MindFormal.A617Judgment.SupportLearning
noncomputable section
open Set MeasureTheory Episodes
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable
variable {d : ℕ} [NeZero d] {P : Parameters d} {D : Curriculum P}
    {Q : Generator (Fin d)} {π : Fin d → ℝ} {T Lb H : ℝ≥0} {background : ℝ}

omit [NeZero d]

namespace AcquisitionCertificate
variable (C : AcquisitionCertificate P D Q π T)

def terminal (_C : AcquisitionCertificate P D Q π T) (i : Port d) (b : Fin 2) : ℝ :=
  (P.slowParameters D).reference D.reward Q π P.activity.ν (1-P.activity.g) T (.inr (i,b))
def support (i : Fin d) : ℝ := P.ε+C.terminal (optionPort i) 0
def threshold (i : Fin d) : ℝ := P.omega-P.cv*C.terminal (optionPort i) 1

theorem terminal_branch (i : Port d) : 0 ≤ C.terminal i 0 ∧ C.terminal i 0 ≤ P.Ls :=
  C.affine_branch T ⟨T.coe_nonneg,le_rfl⟩ i

theorem support_pos (i : Fin d) : 0 < C.support i := by
  have hh := (C.terminal_branch (optionPort i)).1
  unfold support
  linarith [P.ε_pos]

theorem terminal_extra (i : Port d) (hi : d ≤ i.val) (b : Fin 2) : C.terminal i b=0 :=
  (P.slowParameters D).reference_extra D.reward Q π P.activity.ν (1-P.activity.g) T i hi b

end AcquisitionCertificate

namespace ReadCertificate
variable {C : AcquisitionCertificate P D Q π T}
    (J : ReadCertificate P D Q π T Lb H background C)

def raw (_J : ReadCertificate P D Q π T Lb H background C) (M : Finset (Fin d)) : Port d → ℝ :=
  fun i ↦ P.queryInput M background i*(P.ε+C.terminal i 0)
def target (M : Finset (Fin d)) (i : Port d) : ℝ :=
  normalizedTarget P.activity.σ P.activity.g (J.raw M) i
def curve (M : Finset (Fin d)) (t : ℝ) (i : Port d) : ℝ :=
  referenceActivity P.activity.ν (J.target M i) 0 t
def score (M : Finset (Fin d)) (t : ℝ) (i : Port d) : ℝ :=
  J.curve M t i+P.cv*C.terminal i 1

theorem raw_nonneg {M : Finset (Fin d)} (hb : 0 ≤ background) (i : Port d) :
    0 ≤ J.raw M i := mul_nonneg (P.queryInput_nonneg M hb i)
      (add_nonneg P.ε_pos.le (C.terminal_branch i).1)

theorem raw_option (M : Finset (Fin d)) (i : Fin d) :
    J.raw M (optionPort i)=if i ∈ M then P.R*C.support i else 0 := by
  simp only [raw,P.queryInput_option,AcquisitionCertificate.support]
  split_ifs <;> simp

theorem raw_primary (M : Finset (Fin d)) (b : Fin 2) :
    J.raw M (primaryPort d b)=0 := by
  simp only [raw,P.queryInput_primary,zero_mul]

theorem raw_background (M : Finset (Fin d)) :
    J.raw M (backgroundPort d)=P.R*background := by
  rw [raw,P.queryInput_background,C.terminal_extra _ (by dsimp [backgroundPort]; omega)]
  have hε := P.ε_pos.ne'
  field_simp
  ring

theorem raw_sum (M : Finset (Fin d)) :
    (∑ i,J.raw M i)=P.R*(background+∑ i ∈ M,C.support i) := by
  unfold raw Parameters.queryInput
  simp only [Pi.add_apply,Finset.sum_apply,add_mul,Finset.sum_add_distrib,Finset.sum_mul]
  rw [Finset.sum_comm]
  simp only [Pi.single_apply,ite_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  rw [C.terminal_extra (backgroundPort d) (by dsimp [backgroundPort]; omega)]
  have hε := P.ε_pos.ne'
  rw [show P.R*background/P.ε*(P.ε+0)=P.R*background by field_simp; ring]
  simp only [AcquisitionCertificate.support]
  rw [mul_add,Finset.mul_sum]
  rw [add_comm _ (P.R*background)]

theorem complete_pool (M : Finset (Fin d)) :
    pool P.activity.σ (J.raw M)=
      P.R*(P.activity.σ/P.R+background+∑ i ∈ M,C.support i) := by
  rw [pool,J.raw_sum]
  have hR := P.R_pos.ne'
  field_simp
  ring

theorem target_option (M : Finset (Fin d)) (i : Fin d) :
    J.target M (optionPort i)=if i ∈ M then
      max (C.support i/(P.activity.σ/P.R+background+∑ j ∈ M,C.support j)-P.activity.g) 0
      else 0 := by
  unfold target normalizedTarget
  rw [J.raw_option,J.complete_pool]
  split_ifs
  · congr 1
    congr 1
    exact mul_div_mul_left _ _ P.R_pos.ne'
  · simp only [zero_div,zero_sub]
    exact max_eq_right (neg_nonpos.mpr P.activity.g_pos.le)

end ReadCertificate
end
end MindFormal.A617Judgment.SupportLearning
