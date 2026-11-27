import MindFormal.Equations.Basic
import MindFormal.Tools.A881AcquiredRoutes.ProjectiveBranches
set_option linter.style.header false

/-! Identification of R2 with Equation I, using all raw inputs in the
pool.  These are held-coefficient comparisons, not noisy native paths. -/
namespace MindFormal.A881AcquiredRoutes
noncomputable section
open Set
open scoped BigOperators

variable {I : Type*} [Fintype I] [DecidableEq I]

structure Branch.Signs (b : Branch I) (ℓ : ℝ) : Prop where
  raw_on : ∀ i ∈ b.K, 0 ≤ b.raw ℓ i
  raw_off : ∀ i ∉ b.K, b.raw ℓ i ≤ 0
  target_on : ∀ i ∈ b.J, 0 ≤ b.raw ℓ i - b.g * b.total ℓ
  target_off : ∀ i ∉ b.J, b.raw ℓ i - b.g * b.total ℓ ≤ 0

def Branch.transformed (b : Branch I) (ℓ : ℝ) (i : I) : ℝ :=
  max (rawInput b.e 0 b.G (b.x ℓ) i) 0

def Branch.target (b : Branch I) (ℓ : ℝ) (i : I) : ℝ :=
  normalizedTarget b.σ b.g (b.transformed ℓ) i

theorem Branch.raw_div (b : Branch I) {ℓ : ℝ} (hV : b.V ℓ ≠ 0) (i : I) :
    b.raw ℓ i / b.V ℓ = rawInput b.e 0 b.G (b.x ℓ) i := by
  simp only [Branch.raw, rawInput, Pi.zero_apply, add_zero, Branch.x, add_div,
    Finset.sum_div, mul_div_assoc, mul_div_cancel_right₀ _ hV]

theorem Branch.transformed_eq (b : Branch I) {ℓ : ℝ} (hV : 0 < b.V ℓ)
    (hs : b.Signs ℓ) (i : I) :
    b.transformed ℓ i = if i ∈ b.K then b.raw ℓ i / b.V ℓ else 0 := by
  rw [Branch.transformed, ← b.raw_div hV.ne']
  split_ifs with hi
  · exact max_eq_left (div_nonneg (hs.raw_on i hi) hV.le)
  · exact max_eq_right (div_nonpos_of_nonpos_of_nonneg (hs.raw_off i hi) hV.le)

theorem Branch.pool_eq (b : Branch I) {ℓ : ℝ} (hV : 0 < b.V ℓ)
    (hs : b.Signs ℓ) : pool b.σ (b.transformed ℓ) = b.P ℓ := by
  rw [← b.total_div hV.ne', b.total_split, add_div, Finset.sum_div,
    mul_div_cancel_right₀ _ hV.ne']
  simp only [pool, b.transformed_eq hV hs, ← Finset.sum_filter]
  congr 1
  congr 1
  ext i
  simp

theorem Branch.P_lower (b : Branch I) {ℓ : ℝ} (hV : 0 < b.V ℓ)
    (hs : b.Signs ℓ) : b.σ ≤ b.P ℓ := by
  rw [← b.pool_eq hV hs]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => le_max_right _ _)

theorem Branch.target_eq (b : Branch I) {ℓ : ℝ} (hV : 0 < b.V ℓ)
    (hσ : 0 < b.σ) (hg : 0 ≤ b.g) (hJK : b.J ⊆ b.K) (hs : b.Signs ℓ) (i : I) :
    b.target ℓ i = b.indicator i *
      ((rawInput b.e 0 b.G (b.x ℓ) i) / b.P ℓ - b.g) := by
  have hp : 0 < b.P ℓ := hσ.trans_le (b.P_lower hV hs)
  have ht : b.total ℓ / b.V ℓ = b.P ℓ := b.total_div hV.ne'
  have htv : b.total ℓ = b.P ℓ * b.V ℓ := (div_eq_iff hV.ne').mp ht
  unfold Branch.target normalizedTarget
  rw [b.pool_eq hV hs, b.transformed_eq hV hs]
  by_cases hi : i ∈ b.J
  · rw [ite_eq_left (hJK hi), Branch.indicator, ite_eq_left hi, one_mul,
      ← b.raw_div hV.ne']
    apply max_eq_left
    have hh := hs.target_on i hi
    rw [htv] at hh
    rw [sub_nonneg, le_div_iff₀ hp, le_div_iff₀ hV]
    nlinarith
  · rw [Branch.indicator, ite_eq_right hi, zero_mul]
    apply max_eq_right
    by_cases hk : i ∈ b.K
    · rw [ite_eq_left hk]
      have hh := hs.target_off i hi
      rw [htv] at hh
      rw [sub_nonpos, div_le_iff₀ hp, div_le_iff₀ hV]
      nlinarith
    · simp only [ite_eq_right hk, zero_div, zero_sub, neg_nonpos]
      exact hg

/-- On the whole closed valid branch, R2 solves the complete clipped I
with physical time log(V)/ν.  The two derivatives are synchronized; dividing
them gives ν(target-x).  An inactive target retains its entering activity. -/
theorem Branch.solves_full_I (b : Branch I) {H : ℝ} (hH : 0 ≤ H)
    (hσ : 0 < b.σ) (hν : 0 < b.ν) (hg : 0 ≤ b.g) (hJK : b.J ⊆ b.K)
    (hs : ∀ ℓ ∈ Icc (0 : ℝ) H, b.Signs ℓ) :
    b.x 0 = b.entering ∧ b.time 0 = 0 ∧
      (∀ ℓ ∈ Icc (0 : ℝ) H, 0 < b.V ℓ ∧ b.σ ≤ b.P ℓ ∧
        HasDerivAt b.time (b.P ℓ / b.ν) ℓ ∧
        ∀ i, HasDerivAt (fun s => b.x s i)
          ((b.P ℓ / b.ν) * (b.ν * (b.target ℓ i - b.x ℓ i))) ℓ) ∧
      StrictMonoOn b.time (Icc (0 : ℝ) H) := by
  have hv := b.V_positive hH (fun ℓ hℓ => (hs ℓ hℓ).raw_on)
  have hp (ℓ : ℝ) (hℓ : ℓ ∈ Icc (0 : ℝ) H) : 0 < b.P ℓ :=
    hσ.trans_le (b.P_lower (hv ℓ hℓ) (hs ℓ hℓ))
  refine ⟨b.entering_state.2.1, b.entering_state.2.2, ?_, ?_⟩
  · intro ℓ hℓ
    refine ⟨hv ℓ hℓ, b.P_lower (hv ℓ hℓ) (hs ℓ hℓ),
      b.time_derivative (hv ℓ hℓ), ?_⟩
    intro i
    apply (b.x_derivative (hv ℓ hℓ).ne' i).congr_deriv
    rw [b.target_eq (hv ℓ hℓ) hσ hg hJK (hs ℓ hℓ)]
    simp only [rawInput, Pi.zero_apply, add_zero]
    field_simp [hν.ne', (hp ℓ hℓ).ne']
  · apply strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc _ _)
      (fun ℓ hℓ => (b.time_derivative (hv ℓ hℓ)).continuousAt.continuousWithinAt)
      (fun ℓ hℓ => (b.time_derivative (hv ℓ (interior_subset hℓ))).hasDerivWithinAt)
    intro ℓ hℓ
    exact div_pos (hp ℓ (interior_subset hℓ)) hν

end
end MindFormal.A881AcquiredRoutes
