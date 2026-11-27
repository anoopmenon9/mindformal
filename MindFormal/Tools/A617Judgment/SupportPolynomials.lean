import MindFormal.Tools.A617Judgment.EpisodeFiniteOccupation
import MindFormal.Tools.A617Judgment.EpisodeAveragedCoordinates
import MindFormal.Tools.A617Judgment.SupportComparison
set_option linter.style.header false

/-! The complete affine slow system on the labelled saturated-training
branch of S12. Primary and background coordinates are retained as zero
baseline filters, rather than removed from the native bank. -/
namespace MindFormal.A617Judgment.SupportLearning
noncomputable section
open Set MeasureTheory Matrix Episodes
open scoped BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

abbrev TrainingPort (d : ℕ) := Fin (d + 3)
abbrev Slow (d : ℕ) := (TrainingPort d × TrainingPort d) ⊕ (TrainingPort d × Fin 2)

def expand {d : ℕ} (x : Fin d → ℝ) (i : TrainingPort d) : ℝ :=
  if h : i.val < d then x ⟨i.val,h⟩ else 0

def Xpoly {d : ℕ} (i : TrainingPort d) : Quadratic (Fin d) :=
  if h : i.val < d then Quadratic.xPolynomial ⟨i.val,h⟩ 1 else 0

def RXpoly {d : ℕ} (i j : TrainingPort d) : Quadratic (Fin d) :=
  if h : i.val < d then
    if k : j.val < d then Quadratic.rxPolynomial ⟨i.val,h⟩ ⟨j.val,k⟩ 1 else 0
  else 0

def RRpoly {d : ℕ} (i j : TrainingPort d) : Quadratic (Fin d) :=
  if h : i.val < d then
    if k : j.val < d then Quadratic.rrPolynomial ⟨i.val,h⟩ ⟨j.val,k⟩ 1 else 0
  else 0

def RSpoly {d : ℕ} (i : TrainingPort d) (f : Fin d → ℝ) : Quadratic (Fin d) :=
  if h : i.val < d then Quadratic.rPolynomial ⟨i.val,h⟩ f else 0

def requested {d : ℕ} (s : Fin d) (i : TrainingPort d) : ℝ :=
  if i.val=s.val then 1 else 0

@[simp] theorem eval_zero {d : ℕ} (s : Fin d) (x r : Fin d → ℝ) :
    (0 : Quadratic (Fin d)).eval s x r=0 :=
  (Quadratic.evalMap s x r).map_zero

@[simp] theorem eval_negative {d : ℕ} (p : Quadratic (Fin d))
    (s : Fin d) (x r : Fin d → ℝ) :
    (-p).eval s x r= -p.eval s x r := (Quadratic.evalMap s x r).map_neg p

@[simp] theorem eval_ite {d : ℕ} (p : Prop) [Decidable p]
    (f g : Quadratic (Fin d)) (s : Fin d) (x r : Fin d → ℝ) :
    (if p then f else g).eval s x r=if p then f.eval s x r else g.eval s x r := by
  split_ifs <;> rfl

theorem eval_Xpoly {d : ℕ} (i : TrainingPort d) (s : Fin d) (x r : Fin d → ℝ) :
    (Xpoly i).eval s x r=expand x i := by
  unfold Xpoly expand
  split_ifs <;> simp

theorem eval_RXpoly {d : ℕ} (i j : TrainingPort d) (s : Fin d) (x r : Fin d → ℝ) :
    (RXpoly i j).eval s x r=expand r i*expand x j := by
  unfold RXpoly expand
  split_ifs <;> simp

theorem eval_RRpoly {d : ℕ} (i j : TrainingPort d) (s : Fin d) (x r : Fin d → ℝ) :
    (RRpoly i j).eval s x r=expand r i*expand r j := by
  unfold RRpoly expand
  split_ifs <;> simp

theorem eval_RSpoly {d : ℕ} (i : TrainingPort d) (f : Fin d → ℝ)
    (s : Fin d) (x r : Fin d → ℝ) :
    (RSpoly i f).eval s x r=f s*expand r i := by
  unfold RSpoly expand
  split_ifs <;> simp

/-- Primitive physical constants only; no learned state or chance is data. -/
structure SlowParameters where
  β : ℝ
  m : ℝ
  η : ℝ
  τ : ℝ
  rate : ℝ
  ε : ℝ
  U : ℝ

namespace SlowParameters
variable {d : ℕ} (P : SlowParameters) (reward : Fin 2 → Fin d → ℝ)

def force : Slow d → Quadratic (Fin d)
  | .inl (i,j) => (P.m*(1-P.β)*P.U*P.ε) • RSpoly j (fun s ↦ requested s i)+
      (P.m*P.β) • RXpoly j i
  | .inr (i,b) => P.η • RSpoly i (reward b)

def coefficient : Slow d → Slow d → Quadratic (Fin d)
  | .inl (i,j),.inl (k,l) => if k=i then
      (P.m*(1-P.β)) • RXpoly j l+
        (if l=j then (P.m*P.β) • Xpoly i else 0) else 0
  | .inl (i,j),.inr (k,b) => if k=i ∧ b=0 then
      (-P.m*(1-P.β)*P.U) • RSpoly j (fun s ↦ requested s i) else 0
  | .inr _,.inl _ => 0
  | .inr (i,b),.inr (j,c) => if c=b then
      (-P.η*P.rate) • RXpoly i j+
        (P.η*(P.rate+1/P.τ)) • RRpoly i j else 0

def averagedForce (Q : Generator (Fin d)) (π : Fin d → ℝ) (ν A : ℝ) : Slow d → ℝ :=
  fun c ↦ Quadratic.average Q π ν P.rate A (P.force reward c)

def averagedCoefficient (Q : Generator (Fin d)) (π : Fin d → ℝ) (ν A : ℝ) :
    Matrix (Slow d) (Slow d) ℝ :=
  fun c k ↦ Quadratic.average Q π ν P.rate A (P.coefficient c k)

/-- The averaged bank is computed from the full native block coefficients,
with zero initial condition. It is never a supplied terminal vector. -/
def reference (Q : Generator (Fin d)) (π : Fin d → ℝ) (ν A : ℝ) (t : ℝ) : Slow d → ℝ :=
  matrixLearningCoordinates (P.averagedCoefficient Q π ν A) 1
    (P.averagedForce reward Q π ν A) t

theorem reference_zero (Q : Generator (Fin d)) (π : Fin d → ℝ) (ν A : ℝ) :
    P.reference reward Q π ν A 0=0 := by
  simp [reference,matrixLearningCoordinates,matrixLearningRow]

theorem reference_integral (Q : Generator (Fin d)) (π : Fin d → ℝ) (ν A t : ℝ) :
    P.reference reward Q π ν A t=∫ s in 0..t,
      P.averagedForce reward Q π ν A-
        P.averagedCoefficient Q π ν A *ᵥ P.reference reward Q π ν A s := by
  simpa only [reference,one_smul] using matrixLearningCoordinates_integral
    (P.averagedCoefficient Q π ν A) 1 (P.averagedForce reward Q π ν A) t

def instantaneousForce (s : Fin d) (x r : Fin d → ℝ) : Slow d → ℝ :=
  fun c ↦ (P.force reward c).eval s x r

def instantaneousCoefficient (s : Fin d) (x r : Fin d → ℝ) : Matrix (Slow d) (Slow d) ℝ :=
  fun c k ↦ (P.coefficient c k).eval s x r

theorem force_relation (s : Fin d) (x r : Fin d → ℝ) (i j : TrainingPort d) :
    P.instantaneousForce reward s x r (.inl (i,j))=
      P.m*((1-P.β)*P.U*P.ε*requested s i*expand r j+P.β*expand r j*expand x i) := by
  simp only [instantaneousForce,force,Quadratic.eval_add,Quadratic.eval_smul,
    eval_RSpoly,eval_RXpoly]
  ring

theorem coefficient_relation (s : Fin d) (x r : Fin d → ℝ) (y : Slow d → ℝ)
    (i j : TrainingPort d) :
    (P.instantaneousCoefficient s x r *ᵥ y) (.inl (i,j))=
      P.m*((1-P.β)*expand r j*(∑ k, y (.inl (i,k))*expand x k)+
        P.β*expand x i*y (.inl (i,j))-
        (1-P.β)*P.U*requested s i*expand r j*y (.inr (i,0))) := by
  simp? [Matrix.mulVec,dotProduct,Fintype.sum_sum_type,Fintype.sum_prod_type,
    instantaneousCoefficient,coefficient,Quadratic.eval_add,Quadratic.eval_smul,
    eval_RXpoly,eval_Xpoly,eval_RSpoly,ite_mul,ite_and]
  simp? only [Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_sub_distrib,
    ite_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,ite_true,
    eval_negative,Quadratic.eval_smul,eval_RSpoly]
  ring_nf
  try simp? only [Finset.sum_add_distrib,Finset.sum_neg_distrib,
    ite_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  ring_nf
  simp? only [Finset.mul_sum]
  congr 2
  all_goals first
    | (apply Finset.sum_congr rfl; intros; ring)
    | (funext k; ring)

end SlowParameters
end
end MindFormal.A617Judgment.SupportLearning
