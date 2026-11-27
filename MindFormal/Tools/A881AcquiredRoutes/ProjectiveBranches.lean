import MindFormal.Tools.A617Judgment.MatrixEvolution
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic
set_option linter.style.header false

/-! R2, with the complete moving pool.  A branch is specified by its
coefficients and sign sets; its solution is constructed by the augmented
matrix exponential.  Sign hypotheses are required on the entire interval,
including its endpoints.  They are not a certificate for a later branch. -/
set_option backward.isDefEq.respectTransparency false
namespace MindFormal.A881AcquiredRoutes
noncomputable section
open Set Matrix NormedSpace
open scoped BigOperators Norms.Operator

variable {I : Type*} [Fintype I] [DecidableEq I]

structure Branch (I : Type*) [Fintype I] where
  G : Matrix I I ℝ
  e : I → ℝ
  K : Finset I
  J : Finset I
  σ : ℝ
  g : ℝ
  ν : ℝ
  entering : I → ℝ

def Branch.c (b : Branch I) (j : I) : ℝ := ∑ k ∈ b.K, b.G k j
def Branch.p₀ (b : Branch I) : ℝ := b.σ + ∑ k ∈ b.K, b.e k
def Branch.indicator (b : Branch I) (i : I) : ℝ := if i ∈ b.J then 1 else 0

/-- The last row is the moving denominator, including every self-link. -/
def Branch.matrix (b : Branch I) : Matrix (Option I) (Option I) ℝ
  | some i, some j => b.indicator i * b.G i j - b.g * b.indicator i * b.c j
  | some i, none => b.indicator i * b.e i - b.g * b.p₀ * b.indicator i
  | none, some j => b.c j
  | none, none => b.p₀

def Branch.initial (b : Branch I) : Option I → ℝ
  | some i => b.entering i
  | none => 1

def Branch.lift (b : Branch I) (ℓ : ℝ) : Option I → ℝ :=
  WithLp.ofLp ((exp (ℓ • A617Judgment.matrixOperator b.matrix))
    (WithLp.toLp 2 b.initial))

def Branch.U (b : Branch I) (ℓ : ℝ) (i : I) : ℝ := b.lift ℓ (some i)
def Branch.V (b : Branch I) (ℓ : ℝ) : ℝ := b.lift ℓ none
def Branch.x (b : Branch I) (ℓ : ℝ) (i : I) : ℝ := b.U ℓ i / b.V ℓ
def Branch.raw (b : Branch I) (ℓ : ℝ) (i : I) : ℝ :=
  b.e i * b.V ℓ + ∑ j, b.G i j * b.U ℓ j
def Branch.total (b : Branch I) (ℓ : ℝ) : ℝ :=
  b.p₀ * b.V ℓ + ∑ j, b.c j * b.U ℓ j
def Branch.P (b : Branch I) (ℓ : ℝ) : ℝ :=
  b.p₀ + ∑ j, b.c j * b.x ℓ j
def Branch.time (b : Branch I) (ℓ : ℝ) : ℝ := Real.log (b.V ℓ) / b.ν

theorem Branch.lift_matrix_exp (b : Branch I) (ℓ : ℝ) :
    b.lift ℓ = exp (ℓ • b.matrix) *ᵥ b.initial := by
  rw [Branch.lift, ← A617Judgment.matrixOperator_smul,
    ← A617Judgment.matrixOperator_exp]
  rfl

theorem Branch.lift_initial (b : Branch I) : b.lift 0 = b.initial := by
  simp [Branch.lift]

theorem Branch.lift_derivative (b : Branch I) (ℓ : ℝ) (k : Option I) :
    HasDerivAt (fun s => b.lift s k) ((b.matrix *ᵥ b.lift ℓ) k) ℓ := by
  have hd := (hasDerivAt_exp_smul_const' (A617Judgment.matrixOperator b.matrix) ℓ).clm_apply
    (hasDerivAt_const ℓ (WithLp.toLp 2 b.initial))
  have hp := (PiLp.proj 2 (fun _ : Option I => ℝ) k).hasFDerivAt.comp_hasDerivAt ℓ hd
  simpa [Branch.lift, Function.comp_def, mul_apply_eq_comp,
    A617Judgment.matrixOperator_apply] using hp

theorem Branch.V_derivative (b : Branch I) (ℓ : ℝ) :
    HasDerivAt b.V (b.total ℓ) ℓ := by
  apply (b.lift_derivative ℓ none).congr_deriv
  simp [Branch.total, Matrix.mulVec, dotProduct, Fintype.sum_option,
    Branch.matrix, Branch.V, Branch.U]

theorem Branch.U_derivative (b : Branch I) (ℓ : ℝ) (i : I) :
    HasDerivAt (fun s => b.U s i)
      (b.indicator i * (b.raw ℓ i - b.g * b.total ℓ)) ℓ := by
  apply (b.lift_derivative ℓ (some i)).congr_deriv
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_option, Branch.matrix,
    Branch.total, Branch.raw, Branch.U, Branch.V, sub_mul, Finset.sum_sub_distrib]
  simp only [mul_assoc, ← Finset.mul_sum]
  ring

theorem Branch.total_split (b : Branch I) (ℓ : ℝ) :
    b.total ℓ = b.σ * b.V ℓ + ∑ k ∈ b.K, b.raw ℓ k := by
  simp only [Branch.total, Branch.p₀, Branch.raw, Branch.c, add_mul,
    Finset.sum_add_distrib, Finset.sum_mul]
  rw [Finset.sum_comm]
  ring

/-- Positive raw signs imply positivity of the constructed denominator;
it is not assumed as an extra solution or success hypothesis. -/
theorem Branch.V_positive (b : Branch I) {H : ℝ} (hH : 0 ≤ H)
    (hraw : ∀ s ∈ Icc (0 : ℝ) H, ∀ i ∈ b.K, 0 ≤ b.raw s i) :
    ∀ ℓ ∈ Icc (0 : ℝ) H, 0 < b.V ℓ := by
  let f := fun s => Real.exp (-b.σ * s) * b.V s
  have hd (s : ℝ) : HasDerivAt f
      (Real.exp (-b.σ * s) * (b.total s - b.σ * b.V s)) s := by
    convert ((((hasDerivAt_id s).const_mul (-b.σ)).exp).mul (b.V_derivative s)) using 1
    · rfl
    · dsimp
      ring
  have hm : MonotoneOn f (Icc (0 : ℝ) H) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
      (fun s _ => (hd s).continuousAt.continuousWithinAt)
      (fun s _ => (hd s).hasDerivWithinAt)
    intro s hs
    apply mul_nonneg (Real.exp_pos _).le
    rw [b.total_split]
    simp only [add_sub_cancel_left]
    exact Finset.sum_nonneg fun i hi => hraw s (interior_subset hs) i hi
  intro ℓ hℓ
  have hh := hm ⟨le_rfl, hH⟩ hℓ hℓ.1
  have hzero : f 0 = 1 := by
    have hz := congrFun b.lift_initial none
    simpa [f, Branch.V, Branch.initial] using hz
  rw [hzero] at hh
  have hprod : 0 < Real.exp (-b.σ * ℓ) * b.V ℓ := lt_of_lt_of_le zero_lt_one hh
  exact (mul_pos_iff_of_pos_left (Real.exp_pos _)).mp hprod

theorem Branch.total_div (b : Branch I) {ℓ : ℝ} (hV : b.V ℓ ≠ 0) :
    b.total ℓ / b.V ℓ = b.P ℓ := by
  simp only [Branch.total, Branch.P, Branch.x, add_div, Finset.sum_div,
    mul_div_assoc, mul_div_cancel_right₀ _ hV]

theorem Branch.x_derivative (b : Branch I) {ℓ : ℝ} (hV : b.V ℓ ≠ 0) (i : I) :
    HasDerivAt (fun s => b.x s i)
      (b.indicator i * (b.e i + ∑ j, b.G i j * b.x ℓ j - b.g * b.P ℓ) -
        b.P ℓ * b.x ℓ i) ℓ := by
  have hd := (b.U_derivative ℓ i).div (b.V_derivative ℓ) hV
  have hr : b.raw ℓ i / b.V ℓ = b.e i + ∑ j, b.G i j * b.x ℓ j := by
    simp only [Branch.raw, Branch.x, add_div, Finset.sum_div,
      mul_div_assoc, mul_div_cancel_right₀ _ hV]
  convert hd using 1
  · rfl
  · rw [← hr, ← b.total_div hV]
    dsimp only [Branch.x]
    field_simp

theorem Branch.time_derivative (b : Branch I) {ℓ : ℝ} (hV : 0 < b.V ℓ) :
    HasDerivAt b.time (b.P ℓ / b.ν) ℓ := by
  convert ((b.V_derivative ℓ).log hV.ne').div_const b.ν using 1
  · rfl
  · rw [b.total_div hV.ne']

theorem Branch.entering_state (b : Branch I) :
    b.V 0 = 1 ∧ b.x 0 = b.entering ∧ b.time 0 = 0 := by
  have hz := b.lift_initial
  refine ⟨congrFun hz none, ?_, ?_⟩
  · funext i
    simp only [Branch.x, Branch.U, Branch.V, hz, Branch.initial, div_one]
  · simp only [Branch.time, Branch.V, hz, Branch.initial, Real.log_one, zero_div]

theorem Branch.inactive_coordinate (b : Branch I) (i : I) (hi : i ∉ b.J) :
    ∀ ℓ : ℝ, b.x ℓ i = b.entering i / b.V ℓ := by
  have hd (s : ℝ) : HasDerivAt (fun t => b.U t i) 0 s := by
    simpa only [Branch.indicator, ite_eq_right hi, zero_mul] using b.U_derivative s i
  have hc := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt)
    (fun s => (hd s).deriv)
  intro ℓ
  have hz : b.U ℓ i = b.entering i := by
    have h0 := congrFun b.lift_initial (some i)
    exact (hc ℓ 0).trans h0
  simp only [Branch.x, hz]

end
end MindFormal.A881AcquiredRoutes
