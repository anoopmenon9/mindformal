import MindFormal.Equations.AssembledDrift
import MindFormal.Tools.A641Practice.Inputs

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A641Practice
noncomputable section
open scoped BigOperators
open Set

theorem transform_positive_iff (ψ : InputTransform) (x : ℝ) : 0 < ψ.ψ x ↔ 0 < x := by
  constructor
  · intro h
    by_contra hn
    rw [ψ.zero_of_nonpos x (le_of_not_gt hn)] at h
    exact (lt_irrefl 0 h)
  · intro h
    exact (ψ.nonneg (x/2)).trans_lt (ψ.increasing (by change 0 < x/2; linarith)
      h (by linarith))

theorem transform_order_at_positive (ψ : InputTransform) {r x : ℝ} (hr : 0 < r) :
    ψ.ψ r ≤ ψ.ψ x ↔ r ≤ x := by
  constructor
  · intro h
    have hx : 0 < x := (transform_positive_iff ψ x).mp
      (((transform_positive_iff ψ r).mpr hr).trans_le h)
    exact (ψ.increasing.le_iff_le hr hx).mp h
  · intro h
    exact ψ.increasing.monotoneOn hr (hr.trans_le h) h

theorem transform_monotone (ψ : InputTransform) : Monotone ψ.ψ := by
  intro x y hxy
  by_cases hx : x ≤ 0
  · rw [ψ.zero_of_nonpos x hx]
    exact ψ.nonneg y
  · exact ψ.increasing.monotoneOn (lt_of_not_ge hx)
      ((lt_of_not_ge hx).trans_le hxy) hxy

/-- A positive inverse is used only at an attained input requirement.
This record gives no carrier event, winner or successful response. -/
structure RequiredRaw (ψ : InputTransform) (g z Q : ℝ) where
  raw : ℝ
  positive : 0 < raw
  attained : ψ.ψ raw = (g+z)/(1-g-z)*Q

theorem required_raw_mono {ψ : InputTransform} {g z Q Q' : ℝ}
    (r : RequiredRaw ψ g z Q) (r' : RequiredRaw ψ g z Q')
    (hθ : 0 ≤ (g+z)/(1-g-z)) (hQ : Q ≤ Q') : r.raw ≤ r'.raw := by
  apply (transform_order_at_positive ψ r.positive).mp
  rw [r.attained,r'.attained]
  exact mul_le_mul_of_nonneg_left hQ hθ

theorem required_raw_strict {ψ : InputTransform} {g z Q Q' : ℝ}
    (r : RequiredRaw ψ g z Q) (r' : RequiredRaw ψ g z Q')
    (hθ : 0 < (g+z)/(1-g-z)) (hQ : Q < Q') : r.raw < r'.raw := by
  have hp : ψ.ψ r.raw < ψ.ψ r'.raw := by
    rw [r.attained,r'.attained]
    exact mul_lt_mul_of_pos_left hQ hθ
  exact (ψ.increasing.lt_iff_lt r.positive r'.positive).mp hp

variable {C T Λ : Type*} {n : ℕ} [Fintype C]

def rivalPool (d : MindDriftData C n T Λ) (u q : C → ℝ)
    (s : MindState C n T Λ) (i : C) : ℝ :=
  pool d.activity.σ (assembledInputs d u q s) - assembledInputs d u q s i

theorem rival_pool_positive (d : MindDriftData C n T Λ) (u q : C → ℝ)
    (s : MindState C n T Λ) (i : C) : 0 < rivalPool d u q s i := by
  have hj (j : C) : 0 ≤ assembledInputs d u q s j := d.transform.nonneg _
  have he := Finset.single_le_sum (fun j _ ↦ hj j) (Finset.mem_univ i)
  unfold rivalPool pool
  linarith [d.activity.σ_pos]

/-- AS4.1 at a positive attained inverse value. Every transformed rival,
including below-bar contents, remains in the pool. The z=0 clipped branch
is deliberately excluded from this equivalence. -/
theorem actual_required_input (d : MindDriftData C n T Λ) (u q : C → ℝ)
    (s : MindState C n T Λ) (i : C) {z r : ℝ} (hz : 0 < z)
    (hz1 : z < 1-d.activity.g)
    (hrange : d.transform.ψ r = (d.activity.g+z)/(1-d.activity.g-z)*rivalPool d u q s i) :
    z ≤ normalizedTarget d.activity.σ d.activity.g (assembledInputs d u q s) i ↔
      r ≤ rawInput (fun j ↦ d.drive (u j) (q j) (mindValue s j))
        (fun j ↦ d.residue (mindTrace s j)) (mindRelation s) (mindActivity s) i := by
  have hQ := rival_pool_positive d u q s i
  have hden : 0 < 1-d.activity.g-z := by linarith
  have hθ : 0 < d.activity.g+z := add_pos d.activity.g_pos hz
  have hψr : 0 < d.transform.ψ r := by rw [hrange]; positivity
  have hr := (transform_positive_iff d.transform r).mp hψr
  rw [← transform_order_at_positive d.transform hr, hrange]
  have hP := pool_pos _ (assembledInputs d u q s) d.activity.σ_pos
    (fun _ ↦ d.transform.nonneg _)
  change z ≤ max (_-_) 0 ↔ _ ≤ assembledInputs d u q s i
  rw [le_max_iff]
  have hn : ¬z ≤ 0 := not_le_of_gt hz
  rw [or_iff_left hn, le_sub_iff_add_le, le_div_iff₀ hP]
  rw [div_mul_eq_mul_div, div_le_iff₀ hden]
  unfold rivalPool
  constructor <;> intro h <;> nlinarith

end
end MindFormal.A641Practice
