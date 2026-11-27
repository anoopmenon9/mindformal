import MindFormal.Chapters.Ch07Concepts.ConceptAlgebra
import Mathlib.Probability.Distributions.Binomial
import Mathlib.Analysis.Calculus.MeanValue
set_option linter.style.header false
set_option linter.style.whitespace false

/-! Algebra of the named held comparisons in 10.21–10.25. No held read in
this module is identified with a moving path or its stochastic mean. -/
namespace MindFormal.Concepts
noncomputable section
open Set MeasureTheory ProbabilityTheory Finset
open scoped BigOperators

/-- IL4.1, one encoded coordinate, for unequal acquired weights. Summing
this identity over encoded coordinates gives the squared-distance identity. -/
theorem weighted_spread {ι : Type*} [Fintype ι] (γ x : ι → ℝ)
    {G μ z : ℝ} (hG : ∑ m, γ m = G) (hμ : ∑ m, γ m*x m = G*μ) :
    (∑ m, γ m*(z-x m)^2) =
      G*(z-μ)^2 + ∑ m, γ m*(x m-μ)^2 := by
  have he (y : ℝ) : (∑ m, γ m*(y-x m)^2) =
      y^2*(∑ m,γ m)-2*y*(∑ m,γ m*x m)+∑ m,γ m*(x m)^2 := by
    simp only [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun m _ ↦ by ring
  rw [he z]
  have hs : (∑ m, γ m*(x m-μ)^2) = ∑ m,γ m*(μ-x m)^2 :=
    sum_congr rfl fun m _ ↦ by ring
  rw [hs,he μ,hG,hμ]
  ring

/-- IL4.2's complete displacement, including unequal total weights and
the changing remaining support. The equal-weight/held-remainder comparison
is obtained by setting Gi=Gj and Δu=0, rather than silently deleting them. -/
theorem quadratic_displacement (Gi Gj z₀ d μi μj Ki Kj ri rj ui uj : ℝ) :
    (Ki-Gi*(z₀+d-μi)^2+ri+ui)-(Kj-Gj*(z₀+d-μj)^2+rj+uj) =
      (Ki-Gi*(z₀-μi)^2)-(Kj-Gj*(z₀-μj)^2) +
      (Gj-Gi)*d^2+2*d*(Gj*(z₀-μj)-Gi*(z₀-μi))+ri-rj+ui-uj := by ring

/-- Acquired item support is compared to the adverse geometry and complete
remainder at the same evaluation; a presentation's old label grants nothing. -/
theorem item_support_margin {geometry remainder repeated allowance : ℝ}
    (support : -geometry-remainder+allowance < repeated) :
    allowance < geometry+remainder+repeated := by linarith

/-- IL6.2's count uses the union of placements, so overlap is counted once. -/
def recoveredPlacements {P G : Type*} [DecidableEq P]
    (single : Finset P) (groups : Finset G) (pieces : G → Finset P) : Finset P :=
  single ∪ groups.biUnion pieces

theorem randomization_difference (eG nG eR nR : ℝ) :
    (eG-nG)-(eR-nR) = (eG-eR)-(nG-nR) := by ring

theorem coincidence_pool :
    (1/10 : ℝ)/(1+1/10+2/10)=1/13 ∧
    (2/10 : ℝ)/(1+2/10+4/10)=1/8 ∧
    (1/10 : ℝ)/(1+2/10+4/10)=1/16 ∧
    (1/13 : ℝ)<1/10 ∧ (1/16 : ℝ)<1/10 ∧ (1/10 : ℝ)<1/8 := by norm_num

def signChance (q : ℝ) (b : Bool) : ℝ := if b then q else 1-q

/-- Enumeration of the reliable-match task's stochastic-record corner.
The X source is balanced, all three draws are independent, and a tied
record match gets a balanced response. These are holds of this comparison. -/
def abxCorner (qA qB : ℝ) : ℝ :=
  ∑ a : Bool, ∑ b : Bool, ∑ x : Bool,
    signChance qA a * signChance qB b *
      ((signChance qA x * (if a=b then 1/2 else if x=a then 1 else 0)) / 2 +
       (signChance qB x * (if a=b then 1/2 else if x=b then 1 else 0)) / 2)

theorem abx_enumeration (qA qB : ℝ) :
    abxCorner qA qB = 1/2+((2*qA-1)-(2*qB-1))^2/8 := by
  simp [abxCorner, signChance]
  ring

/-- An exact binomial tail. Binomial is mathlib's count of independent
Bernoulli preparations; independence belongs only to this named corner. -/
theorem binomial_tail (n k : ℕ) (p : unitInterval) :
    (binomial n p).real (Finset.Icc k n : Set ℕ) =
      ∑ m ∈ Finset.Icc k n, (n.choose m : ℝ)*(p:ℝ)^m*(1-(p:ℝ))^(n-m) := by
  rw [← sum_measureReal_singleton]
  exact sum_congr rfl fun m _ ↦ binomial_real_singleton n m p

def headTurnPass (p : ℝ) : ℝ := 45*p^8*(1-p)^2+10*p^9*(1-p)+p^10

theorem headTurnPass_binomial (p : unitInterval) :
    (binomial 10 p).real (Finset.Icc 8 10 : Set ℕ) = headTurnPass p := by
  rw [binomial_tail]
  norm_num [headTurnPass,Finset.sum_Icc_succ_top,Nat.choose]

theorem headTurnPass_derivative (p : ℝ) :
    HasDerivAt headTurnPass (360*p^7*(1-p)^2) p := by
  unfold headTurnPass
  convert (((((hasDerivAt_pow 8 p).const_mul 45).mul
    (((hasDerivAt_const p 1).sub (hasDerivAt_id p)).pow 2)).add
    (((hasDerivAt_pow 9 p).const_mul 10).mul
      ((hasDerivAt_const p 1).sub (hasDerivAt_id p)))).add (hasDerivAt_pow 10 p)) using 1
  · funext x
    dsimp
  · dsimp
    ring

theorem headTurnPass_strict : StrictMonoOn headTurnPass (Icc 0 1) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc (0:ℝ) 1)
    (fun p _ ↦ (headTurnPass_derivative p).continuousAt.continuousWithinAt)
  intro p hp
  rw [interior_Icc] at hp
  rw [(headTurnPass_derivative p).deriv]
  exact mul_pos (mul_pos (by norm_num) (pow_pos hp.1 _)) (sq_pos_of_pos (sub_pos.mpr hp.2))

/-- IL2's two additions retain the intermediate count twice. -/
theorem hierarchy_additions (s m d : ℝ) :
    ((s+m)-s)-((s+m+d)-(s+m))=m-d := by ring

/-- Four finite count errors pay exactly four vocabulary allowances. -/
theorem listing_addition_bound {cs cb cd s m d V ε : ℝ}
    (hs : |cs-s|≤V*ε) (hb : |cb-(s+m)|≤V*ε) (hd : |cd-(s+m+d)|≤V*ε) :
    m-d-4*V*ε ≤ (cb-cs)-(cd-cb) := by
  have hs' := (abs_le.mp hs).2
  have hb' := (abs_le.mp hb).1
  have hd' := (abs_le.mp hd).2
  linarith

end
end MindFormal.Concepts
