import Mathlib

set_option linter.style.header false

/-! TM2.9's nonsymmetric rank-one row. Activity, presence, drive and gain
are held; innovations are absent. This comparison makes no claim that a
native feedback trajectory has these holds. The initial row is arbitrary.
-/
namespace MindFormal.A630PaperPrograms
noncomputable section
open scoped BigOperators
variable {C : Type*} [Fintype C]

def dot (x w : C → ℝ) : ℝ := ∑ j, x j * w j
def load (presence x : C → ℝ) : ℝ := dot x presence
def project (presence x w : C → ℝ) : C → ℝ :=
  fun j ↦ presence j * dot x w / load presence x
def damping (β receiver : ℝ) (presence x : C → ℝ) : ℝ :=
  β * receiver + (1 - β) * load presence x
def rowBalance (β receiver input : ℝ) (presence x : C → ℝ) : C → ℝ :=
  fun j ↦ presence j * ((1 - β) * input + β * receiver) / damping β receiver presence x
def rowRhs (β receiver input : ℝ) (presence x w : C → ℝ) : C → ℝ :=
  fun j ↦ presence j * ((1 - β) * (input - dot x w) + β * receiver) - β * receiver * w j

theorem dot_add (x u v : C → ℝ) : dot x (u + v) = dot x u + dot x v := by
  simp [dot, mul_add, Finset.sum_add_distrib]
theorem dot_sub (x u v : C → ℝ) : dot x (u - v) = dot x u - dot x v := by
  simp [dot, mul_sub, Finset.sum_sub_distrib]
theorem dot_smul (x w : C → ℝ) (a : ℝ) : dot x (a • w) = a * dot x w := by
  simp only [dot, Pi.smul_apply, smul_eq_mul]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem project_dot (presence x w : C → ℝ) (hS : load presence x ≠ 0) :
    dot x (project presence x w) = dot x w := by
  have hp : project presence x w = (dot x w / load presence x) • presence := by
    funext j
    dsimp [project]
    ring
  rw [hp, dot_smul]
  change (dot x w / load presence x) * load presence x = dot x w
  exact div_mul_cancel₀ _ hS

theorem project_idempotent (presence x w : C → ℝ) (hS : load presence x ≠ 0) :
    project presence x (project presence x w) = project presence x w := by
  funext j
  simp only [project, project_dot presence x w hS]

def heldRow (m β receiver input : ℝ) (presence x w₀ : C → ℝ) (t : ℝ) : C → ℝ :=
  let b := rowBalance β receiver input presence x
  let z := w₀ - b
  let p := project presence x z
  b + Real.exp (-m * β * receiver * t) • (z - p) +
    Real.exp (-m * damping β receiver presence x * t) • p

theorem rowBalance_dot (β receiver input : ℝ) (presence x : C → ℝ) :
    dot x (rowBalance β receiver input presence x) =
      load presence x * ((1 - β) * input + β * receiver) /
        damping β receiver presence x := by
  have hp : rowBalance β receiver input presence x =
      (((1 - β) * input + β * receiver) / damping β receiver presence x) • presence := by
    funext j
    dsimp [rowBalance]
    ring
  rw [hp, dot_smul]
  change (((1 - β) * input + β * receiver) / damping β receiver presence x) *
    load presence x = _
  ring

theorem heldRow_dot (m β receiver input : ℝ) (presence x w₀ : C → ℝ) (t : ℝ)
    (hS : load presence x ≠ 0) :
    dot x (heldRow m β receiver input presence x w₀ t) =
      dot x (rowBalance β receiver input presence x) +
        Real.exp (-m * damping β receiver presence x * t) *
          dot x (w₀ - rowBalance β receiver input presence x) := by
  simp only [heldRow, dot_add, dot_sub, dot_smul, project_dot presence x _ hS]
  ring

theorem heldRow_zero (m β receiver input : ℝ) (presence x w₀ : C → ℝ) :
    heldRow m β receiver input presence x w₀ 0 = w₀ := by
  funext j
  simp [heldRow]
  ring

/-- Direct differentiation of the two projector modes solves the complete
two-writer row, with the full prediction sum and arbitrary initial row. -/
theorem heldRow_hasDerivAt (m β receiver input : ℝ) (presence x w₀ : C → ℝ)
    (hS : load presence x ≠ 0) (hd : damping β receiver presence x ≠ 0) (t : ℝ) :
    HasDerivAt (heldRow m β receiver input presence x w₀)
      (m • rowRhs β receiver input presence x (heldRow m β receiver input presence x w₀ t)) t := by
  rw [hasDerivAt_pi]
  intro j
  let b := rowBalance β receiver input presence x
  let z := w₀ - b
  let p := project presence x z
  have h₁ := (((hasDerivAt_id t).const_mul (-m * β * receiver)).exp).mul_const (z j - p j)
  have h₂ := (((hasDerivAt_id t).const_mul (-m * damping β receiver presence x)).exp).mul_const
    (p j)
  have hf : (fun t ↦ heldRow m β receiver input presence x w₀ t j) =
      fun t ↦ b j + Real.exp (-m * β * receiver * t) * (z j - p j) +
        Real.exp (-m * damping β receiver presence x * t) * p j := rfl
  rw [hf]
  apply ((h₁.const_add (b j)).add h₂).congr_deriv
  simp only [Pi.smul_apply, smul_eq_mul, rowRhs, heldRow_dot m β receiver input presence x w₀ t hS]
  dsimp only [b, z, p, heldRow, rowBalance, project, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
    smul_eq_mul]
  rw [rowBalance_dot]
  simp only [id_eq]
  field_simp
  simp only [damping]
  ring

end
end MindFormal.A630PaperPrograms
