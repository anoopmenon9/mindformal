import MindFormal.Equations.A881AcquiredRoutes.HeldBranches
import MindFormal.Tools.A881AcquiredRoutes.LinearIdentification
set_option linter.style.header false

/-! Identification from the held comparison's physical-time equation.
The original entering path is not assumed to equal a projective path.
The time change and that equality are conclusions on the declared branch. -/
set_option backward.isDefEq.respectTransparency false
namespace MindFormal.A881AcquiredRoutes
noncomputable section
open Set MeasureTheory Matrix
open scoped BigOperators NNReal

variable {I : Type*} [Fintype I] [DecidableEq I]

def Branch.poolAt (b : Branch I) (x : I → ℝ) : ℝ :=
  pool b.σ (fun i => max (rawInput b.e 0 b.G x i) 0)

def Branch.targetAt (b : Branch I) (x : I → ℝ) (i : I) : ℝ :=
  normalizedTarget b.σ b.g (fun i => max (rawInput b.e 0 b.G x i) 0) i

structure Branch.PhysicalSigns (b : Branch I) (x : I → ℝ) : Prop where
  raw_on : ∀ i ∈ b.K, 0 ≤ rawInput b.e 0 b.G x i
  raw_off : ∀ i ∉ b.K, rawInput b.e 0 b.G x i ≤ 0
  target_on : ∀ i ∈ b.J, 0 ≤ rawInput b.e 0 b.G x i - b.g * b.poolAt x
  target_off : ∀ i ∉ b.J, rawInput b.e 0 b.G x i - b.g * b.poolAt x ≤ 0

def augment (x : I → ℝ) (v : ℝ) : Option I → ℝ
  | some i => v * x i
  | none => v

omit [DecidableEq I] in
theorem Branch.physical_pool (b : Branch I) (x : I → ℝ) (hs : b.PhysicalSigns x) :
    b.poolAt x = b.p₀ + ∑ j, b.c j * x j := by
  classical
  have hr (i : I) : max (rawInput b.e 0 b.G x i) 0 =
      if i ∈ b.K then rawInput b.e 0 b.G x i else 0 := by
    split_ifs with hi
    · exact max_eq_left (hs.raw_on i hi)
    · exact max_eq_right (hs.raw_off i hi)
  simp only [Branch.poolAt, pool, hr, ← Finset.sum_filter]
  have he : Finset.univ.filter (fun i => i ∈ b.K) = b.K := by ext; simp
  rw [he]
  simp only [rawInput, Pi.zero_apply, add_zero, Finset.sum_add_distrib,
    Branch.p₀, Branch.c, Finset.sum_mul]
  rw [Finset.sum_comm]
  ring

theorem Branch.physical_target (b : Branch I) (x : I → ℝ)
    (hσ : 0 < b.σ) (hg : 0 ≤ b.g) (hJK : b.J ⊆ b.K) (hs : b.PhysicalSigns x) (i : I) :
    b.targetAt x i = b.indicator i * (rawInput b.e 0 b.G x i / b.poolAt x - b.g) := by
  have hp : 0 < b.poolAt x := pool_pos _ _ hσ (fun _ => le_max_right _ _)
  unfold Branch.targetAt normalizedTarget
  change max (max (rawInput b.e 0 b.G x i) 0 / b.poolAt x - b.g) 0 = _
  by_cases hi : i ∈ b.J
  · rw [Branch.indicator, ite_eq_left hi, one_mul,
      max_eq_left (hs.raw_on i (hJK hi))]
    exact max_eq_left (by rw [sub_nonneg, le_div_iff₀ hp]; linarith [hs.target_on i hi])
  · rw [Branch.indicator, ite_eq_right hi, zero_mul]
    apply max_eq_right
    by_cases hk : i ∈ b.K
    · rw [max_eq_left (hs.raw_on i hk), sub_nonpos, div_le_iff₀ hp]
      linarith [hs.target_off i hi]
    · rw [max_eq_right (hs.raw_off i hk), zero_div, zero_sub]
      exact neg_nonpos.mpr hg

theorem Branch.matrix_augment (b : Branch I) (x : I → ℝ) (v : ℝ)
    (hs : b.PhysicalSigns x) :
    (b.matrix *ᵥ augment x v) none = v * b.poolAt x ∧
      ∀ i, (b.matrix *ᵥ augment x v) (some i) =
        v * b.indicator i * (rawInput b.e 0 b.G x i - b.g * b.poolAt x) := by
  rw [b.physical_pool x hs]
  constructor
  · simp only [mulVec, dotProduct, Fintype.sum_option, Branch.matrix, augment]
    simp only [mul_add, Finset.mul_sum]
    ring_nf
  · intro i
    simp only [mulVec, dotProduct, Fintype.sum_option, Branch.matrix, augment,
      rawInput, Pi.zero_apply, add_zero, sub_mul, Finset.sum_sub_distrib]
    simp only [mul_sub, mul_add, Finset.mul_sum]
    ring_nf

/-- Every physical-time solution of the full held comparison is R2,
with the source clock integral ν/P.  The positive denominator, logarithmic
time, and entering state are identified, rather than postulated. -/
theorem Branch.identify_physical (b : Branch I) (hσ : 0 < b.σ) (hν : 0 < b.ν)
    (hg : 0 ≤ b.g) (hJK : b.J ⊆ b.K) {H : ℝ} (hH : 0 ≤ H)
    (x : ℝ → I → ℝ) (hx : Continuous x) (h0 : x 0 = b.entering)
    (hs : ∀ t ∈ Icc (0 : ℝ) H, b.PhysicalSigns (x t))
    (hd : ∀ t ∈ Ico (0 : ℝ) H, ∀ i,
      HasDerivWithinAt (fun s => x s i) (b.ν * (b.targetAt (x t) i - x t i)) (Ici t) t) :
    let ℓ := accumulatedClock (fun s => b.ν / b.poolAt (x s))
    StrictMonoOn ℓ (Icc (0 : ℝ) H) ∧
      ∀ t ∈ Icc (0 : ℝ) H,
        b.V (ℓ t) = Real.exp (b.ν * t) ∧ b.x (ℓ t) = x t ∧ b.time (ℓ t) = t := by
  let a := fun s => b.ν / b.poolAt (x s)
  have hp (s : ℝ) : 0 < b.poolAt (x s) := pool_pos _ _ hσ (fun _ => le_max_right _ _)
  have hpσ (s : ℝ) : b.σ ≤ b.poolAt (x s) :=
    le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => le_max_right _ _)
  have hac : Continuous a := by
    apply Continuous.div continuous_const _ (fun s => (hp s).ne')
    unfold Branch.poolAt pool rawInput
    fun_prop
  have hab (s : ℝ) : |a s| ≤ b.ν / b.σ := by
    rw [abs_of_pos (div_pos hν (hp s))]
    exact div_le_div_of_nonneg_left hν.le hσ (hpσ s)
  let y := fun s => augment (x s) (Real.exp (b.ν * s))
  have hy : Continuous y := by
    apply continuous_pi
    intro k
    cases k <;> dsimp [y, augment] <;> fun_prop
  have hyd (s : ℝ) (ht : s ∈ Ico (0 : ℝ) H) (k : Option I) :
      HasDerivWithinAt (fun t => y t k) (a s * (b.matrix *ᵥ y s) k) (Ici s) s := by
    have hsign := hs s ⟨ht.1, ht.2.le⟩
    have he := (((hasDerivAt_id s).const_mul b.ν).exp)
    simp only [id_eq, mul_one] at he
    cases k with
    | none =>
      apply he.hasDerivWithinAt.congr_deriv
      rw [(b.matrix_augment (x s) (Real.exp (b.ν * s)) hsign).1]
      dsimp only [a]
      field_simp [(hp s).ne']
    | some i =>
      apply (he.hasDerivWithinAt.mul (hd s ht i)).congr_deriv
      rw [(b.matrix_augment (x s) (Real.exp (b.ν * s)) hsign).2 i,
        b.physical_target (x s) hσ hg hJK hsign]
      dsimp only [a]
      field_simp [(hp s).ne']
      ring
  have hi := matrix_time_change b.matrix a hac ⟨b.ν / b.σ, (div_pos hν hσ).le⟩
    hab hH y hy.continuousOn hyd
  refine ⟨?_, ?_⟩
  · apply strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc _ _)
      (fun s _ => (accumulatedClock_derivative a hac s).continuousAt.continuousWithinAt)
      (fun s _ => (accumulatedClock_derivative a hac s).hasDerivWithinAt)
    intro s _
    exact div_pos hν (hp s)
  · intro t ht
    have hy0 : y 0 = b.initial := by
      ext k
      cases k <;> simp [y, augment, Branch.initial, h0]
    have he : b.lift (accumulatedClock a t) = y t := by
      rw [b.lift_matrix_exp, ← hy0]
      exact (hi t ht).symm
    have hv : b.V (accumulatedClock a t) = Real.exp (b.ν * t) := congrFun he none
    refine ⟨hv, ?_, ?_⟩
    · ext i
      change b.lift _ (some i) / b.V _ = x t i
      rw [he, hv]
      dsimp [y, augment]
      exact mul_div_cancel_left₀ _ (Real.exp_ne_zero _)
    · change Real.log (b.V _) / b.ν = t
      rw [hv, Real.log_exp, mul_div_cancel_left₀ _ hν.ne']

end
end MindFormal.A881AcquiredRoutes
