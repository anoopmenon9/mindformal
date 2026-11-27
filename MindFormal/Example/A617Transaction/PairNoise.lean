import MindFormal.Example.A617Transaction.Pair
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Independence
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A617Transaction.Symmetric
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal
attribute [local instance] Classical.decEq
variable {Ω : Type*} [MeasurableSpace Ω]

def twinInnovation (ε : ℝ) (G : EquationGround Ω (Fin 5)) (side : Bool) (t : ℝ≥0) (ω : Ω) : ℝ :=
  ε*(G.brownian 3 t ω+(if side then -G.brownian 4 t ω else G.brownian 4 t ω))

/-- The complete twin innovation processes are jointly Gaussian, since
all their finite reads are a linear image of the five original sources. -/
theorem twin_gaussian (ε : ℝ) (G : EquationGround Ω (Fin 5)) :
    IsGaussianProcess (Sum.elim (twinInnovation ε G false) (twinInnovation ε G true)) G.μ := by
  constructor
  intro I
  let time : (ℝ≥0 ⊕ ℝ≥0) → ℝ≥0 := Sum.elim id id
  have hg (j : Fin 5) : HasGaussianLaw (fun ω ↦ fun t : I ↦ G.brownian j (time t) ω) G.μ :=
    ((G.isBrownian j).isGaussianProcess.comp_right time).hasGaussianLaw I
  have hi : iIndepFun (fun j ω ↦ fun t : I ↦ G.brownian j (time t) ω) G.μ :=
    G.joint_independent.comp (fun (_ : Fin 5) (f : ℝ≥0 → ℝ) (t : I) ↦ f (time t)) (fun _ ↦ by
      apply Measurable.of_eval
      intro t
      exact measurable_pi_apply (time t))
  let L : (Fin 5 → I → ℝ) →L[ℝ] (I → ℝ) :=
    {toFun := fun x t ↦ ε*(x 3 t+match t.val with | .inl _ => x 4 t | .inr _ => -x 4 t)
     map_add' := by intro x y; ext t; rcases ht : t.val with u | u <;> simp [ht] <;> ring
     map_smul' := by intro a x; ext t; rcases ht : t.val with u | u <;> simp [ht] <;> ring
     cont := by
       apply continuous_pi
       intro t
       rcases t.val with u | u <;> fun_prop}
  convert (iIndepFun.hasGaussianLaw hg hi).map L using 1
  funext ω t
  rcases ht : t.val with u | u <;> simp [L,twinInnovation,time,ht]

/-- Independence holds for the whole innovation paths, not just equal-time
uncorrelated values. Their cross covariance vanishes at every pair of times. -/
theorem twin_independent (ε : ℝ) (G : EquationGround Ω (Fin 5)) :
    IndepFun (fun ω t ↦ twinInnovation ε G false t ω)
      (fun ω t ↦ twinInnovation ε G true t ω) G.μ := by
  let := G.probability
  have hm (j : Fin 5) (t : ℝ≥0) : MemLp (G.brownian j t) 2 G.μ :=
    brownian_memLp_two (G.isBrownian j) t
  have hab (s t : ℝ≥0) : cov[G.brownian 3 s,G.brownian 4 t;G.μ]=0 :=
    ((G.joint_independent.indepFun (show (3:Fin 5)≠4 by decide)).comp
      (measurable_pi_apply s) (measurable_pi_apply t)).covariance_eq_zero (hm 3 s) (hm 4 t)
  have hba (s t : ℝ≥0) : cov[G.brownian 4 s,G.brownian 3 t;G.μ]=0 := by
    rw [covariance_comm]
    exact hab t s
  apply (twin_gaussian ε G).indepFun_of_covariance_eq_zero
  · intro t
    exact (((G.isBrownian 3).isGaussianProcess.aemeasurable t).add
      ((G.isBrownian 4).isGaussianProcess.aemeasurable t)).const_mul ε
  · intro t
    exact (((G.isBrownian 3).isGaussianProcess.aemeasurable t).sub
      ((G.isBrownian 4).isGaussianProcess.aemeasurable t)).const_mul ε
  · intro s t
    change cov[fun ω ↦ ε*(G.brownian 3 s ω+G.brownian 4 s ω),
      fun ω ↦ ε*(G.brownian 3 t ω-G.brownian 4 t ω);G.μ]=0
    rw [covariance_const_mul_left,covariance_const_mul_right]
    change ε*(ε*cov[G.brownian 3 s+G.brownian 4 s,G.brownian 3 t-G.brownian 4 t;G.μ])=0
    rw [covariance_add_left (hm 3 s) (hm 4 s) ((hm 3 t).sub (hm 4 t)),
      covariance_sub_right (hm 3 s) (hm 3 t) (hm 4 t),
      covariance_sub_right (hm 4 s) (hm 3 t) (hm 4 t),hab,hba,
      (G.isBrownian 3).covariance_fun_eval,(G.isBrownian 4).covariance_fun_eval]
    ring

/-- These are exactly the two original rows of the modified construction. -/
theorem twin_rows (ε : ℝ) (G : EquationGround Ω (Fin 5)) (t : ℝ≥0) (ω : Ω) :
    (∑ j, independentMatrix ε (.inr (.inr (.inl (1,1,())))) j*G.brownian j t ω)=
      twinInnovation ε G false t ω ∧
    (∑ j, independentMatrix ε (.inr (.inr (.inl (2,1,())))) j*G.brownian j t ω)=
      twinInnovation ε G true t ω := by
  constructor <;> simp [independentMatrix,constantNoise,base,source,contrastDirection,twinInnovation,
    Fin.sum_univ_succ] <;> ring

end
end MindFormal.A617Transaction.Symmetric
