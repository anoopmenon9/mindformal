import MindFormal.Tools.GroupsWorld.FiniteCalculus
set_option linter.style.header false

/-! The finite-state pathwise Itô argument. All analytical limits are kept
explicit here; the original-row stochastic and bracket limits discharge
them in the following adapter. -/

namespace MindFormal.GroupsWorld
noncomputable section
open Filter Set
open scoped NNReal Topology
open MathFin.QuadraticVariationL2 MathFin.ItoIntegralBrownian

variable {I : Type*} [Fintype I] [DecidableEq I]

def finiteFirstSum (F : (I → ℝ) → ℝ) (X Y : ℝ≥0 → I → ℝ) (T : ℝ≥0) (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range n, ∑ i, stateFirst F (X (unifPart T n k)) i *
    (Y (unifPart T n (k + 1)) i - Y (unifPart T n k) i)

def finiteSecondSum (F : (I → ℝ) → ℝ) (X : ℝ≥0 → I → ℝ) (T : ℝ≥0) (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range n, ∑ i, ∑ j, stateSecond F (X (unifPart T n k)) i j *
    (X (unifPart T n (k + 1)) i - X (unifPart T n k) i) *
      (X (unifPart T n (k + 1)) j - X (unifPart T n k) j)

omit [DecidableEq I] in
def finiteSquareSum (X : ℝ≥0 → I → ℝ) (T : ℝ≥0) (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range n, ∑ i,
    (X (unifPart T n (k + 1)) i - X (unifPart T n k) i) ^ 2

theorem finiteSecondTaylorSum (F : (I → ℝ) → ℝ) (X A M : ℝ≥0 → I → ℝ)
    (c : I → ℝ) (hX : ∀ s, X s = c + A s + M s) (T : ℝ≥0) (n : ℕ) :
    F (X (unifPart T n n)) - F (X 0) =
      finiteFirstSum F X A T n + finiteFirstSum F X M T n +
        (1 / 2 : ℝ) * finiteSecondSum F X T n +
          ∑ k ∈ Finset.range n, secondTaylorRemainder F
            (X (unifPart T n k)) (X (unifPart T n (k + 1))) := by
  have ht := discrete_secondTaylor F (fun k ↦ X (unifPart T n k)) n
  simp only [show unifPart T n 0 = 0 by simp [unifPart]] at ht
  rw [ht]
  unfold finiteFirstSum finiteSecondSum
  conv_rhs =>
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  have hfirst : (∑ i, stateFirst F (X (unifPart T n k)) i *
      (X (unifPart T n (k + 1)) i - X (unifPart T n k) i)) =
      (∑ i, stateFirst F (X (unifPart T n k)) i *
        (A (unifPart T n (k + 1)) i - A (unifPart T n k) i)) +
        ∑ i, stateFirst F (X (unifPart T n k)) i *
          (M (unifPart T n (k + 1)) i - M (unifPart T n k) i) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    have hnext := congrFun (hX (unifPart T n (k + 1))) i
    have hprev := congrFun (hX (unifPart T n k)) i
    simp only [Pi.add_apply] at hnext hprev
    rw [hnext, hprev]
    ring
  rw [hfirst]

theorem finiteIto_of_partition_limits {F : (I → ℝ) → ℝ} (hF : ContDiff ℝ 2 F)
    (T : ℝ≥0) {X A M : ℝ≥0 → I → ℝ} {c : I → ℝ}
    (hX : ∀ s, X s = c + A s + M s) (hc : ContinuousOn X (Icc 0 T))
    {ν : ℕ → ℕ} (hν : Tendsto ν atTop atTop) {D Z W Q : ℝ}
    (hD : Tendsto (fun n ↦ finiteFirstSum F X A T (ν n)) atTop (𝓝 D))
    (hZ : Tendsto (fun n ↦ finiteFirstSum F X M T (ν n)) atTop (𝓝 Z))
    (hW : Tendsto (fun n ↦ finiteSecondSum F X T (ν n)) atTop (𝓝 W))
    (hQ : ∀ᶠ n in atTop, finiteSquareSum X T (ν n) ≤ Q) :
    F (X T) - F (X 0) = D + Z + (1 / 2 : ℝ) * W := by
  have hQ' : ∀ᶠ n in atTop, ∑ k ∈ Finset.range (ν n),
      ‖X (unifPart T (ν n) (k + 1)) - X (unifPart T (ν n) k)‖ ^ 2 ≤ Q := by
    filter_upwards [hQ] with n hn
    exact (Finset.sum_le_sum fun k _ ↦ state_norm_sq_le_sum _).trans hn
  have hlim := ((hD.add hZ).add (hW.const_mul (1 / 2 : ℝ))).add
    (secondTaylor_partition_tendsto_zero hF T hc hν hQ')
  rw [add_zero] at hlim
  refine tendsto_nhds_unique (tendsto_const_nhds.congr' ?_) hlim
  filter_upwards [hν.eventually (eventually_ne_atTop 0)] with n hn
  have h := finiteSecondTaylorSum F X A M c hX T (ν n)
  simpa only [show unifPart T (ν n) (ν n) = T by simp [unifPart, hn]] using h

end
end MindFormal.GroupsWorld
