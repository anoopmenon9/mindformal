import MindFormal.Run.A641Practice.Inputs
import MindFormal.Run.A595Carried.Trace

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A641Practice
noncomputable section
open scoped BigOperators
open Set MeasureTheory
variable {C T Λ : Type*} {n : ℕ} [Fintype C]

/-- All raw support other than this carrier's own residue. -/
def restInput (d : MindDriftData C n T Λ) (u q : C → ℝ)
    (s : MindState C n T Λ) (i : C) : ℝ :=
  d.drive (u i) (q i) (mindValue s i)+∑ j, mindRelation s i j*mindActivity s j

/-- A counterfactual changes only the indicated residue. All transformed
rivals, including below-bar rivals and the floor, remain in rivalPool. -/
def residueTarget (d : MindDriftData C n T Λ) (u q : C → ℝ)
    (s : MindState C n T Λ) (i : C) (ρ : ℝ) : ℝ :=
  max (d.transform.ψ (restInput d u q s i+ρ)/
    (rivalPool d u q s i+d.transform.ψ (restInput d u q s i+ρ))-d.activity.g) 0

def residueDebt (d : MindDriftData C n T Λ) (u q : C → ℝ)
    (s : MindState C n T Λ) (i : C) {z : ℝ}
    (r : RequiredRaw d.transform d.activity.g z (rivalPool d u q s i)) (ρ : ℝ) : ℝ :=
  r.raw-restInput d u q s i-ρ

theorem residueTarget_actual (d : MindDriftData C n T Λ) (u q : C → ℝ)
    (s : MindState C n T Λ) (i : C) :
    residueTarget d u q s i (d.residue (mindTrace s i)) =
      normalizedTarget d.activity.σ d.activity.g (assembledInputs d u q s) i := by
  have he : restInput d u q s i+d.residue (mindTrace s i) =
      rawInput (fun j ↦ d.drive (u j) (q j) (mindValue s j))
        (fun j ↦ d.residue (mindTrace s j)) (mindRelation s) (mindActivity s) i := by
    dsimp [restInput, rawInput]
    ring
  simp only [residueTarget, he, rivalPool, normalizedTarget, assembledInputs]
  congr 2; ring

theorem residue_target_requirement (d : MindDriftData C n T Λ) (u q : C → ℝ)
    (s : MindState C n T Λ) (i : C) {z : ℝ} (hz : 0 < z)
    (hz1 : z < 1-d.activity.g)
    (r : RequiredRaw d.transform d.activity.g z (rivalPool d u q s i)) (ρ : ℝ) :
    z ≤ residueTarget d u q s i ρ ↔ residueDebt d u q s i r ρ ≤ 0 := by
  have hQ := rival_pool_positive d u q s i
  have hJ := d.transform.nonneg (restInput d u q s i+ρ)
  have hP : 0 < rivalPool d u q s i+d.transform.ψ (restInput d u q s i+ρ) := by linarith
  have hden : 0 < 1-d.activity.g-z := by linarith
  rw [residueTarget, le_max_iff, or_iff_left (not_le_of_gt hz),
    le_sub_iff_add_le, le_div_iff₀ hP]
  have he : (d.activity.g+z)/(1-d.activity.g-z)*rivalPool d u q s i ≤
      d.transform.ψ (restInput d u q s i+ρ) ↔
      r.raw ≤ restInput d u q s i+ρ := by
    rw [← r.attained, transform_order_at_positive d.transform r.positive]
  have hd : residueDebt d u q s i r ρ ≤ 0 ↔ r.raw ≤ restInput d u q s i+ρ := by
    dsimp only [residueDebt]
    constructor <;> intro h <;> linarith
  rw [hd, ← he, div_mul_eq_mul_div, div_le_iff₀ hden]
  constructor <;> intro h <;> nlinarith

/-- Replace one old rival's transformed input, retaining every other
actual transformed input in the fresh carrier's complete pool. -/
def freshPool (d : MindDriftData C n T Λ) (u q : C → ℝ)
    (s : MindState C n T Λ) (fresh old : C) (ρ : ℝ) : ℝ :=
  rivalPool d u q s fresh-assembledInputs d u q s old+
    d.transform.ψ (restInput d u q s old+ρ)

theorem fresh_pool_mono (d : MindDriftData C n T Λ) (u q : C → ℝ)
    (s : MindState C n T Λ) (fresh old : C) {ρ ρ' : ℝ} (hρ : ρ ≤ ρ') :
    freshPool d u q s fresh old ρ ≤ freshPool d u q s fresh old ρ' := by
  have h := (transform_monotone d.transform)
    (show restInput d u q s old+ρ ≤ restInput d u q s old+ρ' by linarith)
  dsimp only [freshPool]
  linarith

theorem fresh_pool_gap (d : MindDriftData C n T Λ) (u q : C → ℝ)
    (s : MindState C n T Λ) (fresh old : C) (R : ℝ) :
    freshPool d u q s fresh old R-freshPool d u q s fresh old (-R) =
      d.transform.ψ (restInput d u q s old+R)-d.transform.ψ (restInput d u q s old-R) := by
  dsimp only [freshPool]
  rw [show restInput d u q s old+-R = restInput d u q s old-R by ring]
  ring

theorem fresh_requirement_mono (d : MindDriftData C n T Λ) (u q : C → ℝ)
    (s : MindState C n T Λ) (fresh old : C) {z ρ ρ' : ℝ}
    (hz : 0 < z) (hz1 : z < 1-d.activity.g) (hρ : ρ ≤ ρ')
    (r : RequiredRaw d.transform d.activity.g z (freshPool d u q s fresh old ρ))
    (r' : RequiredRaw d.transform d.activity.g z (freshPool d u q s fresh old ρ')) :
    r.raw ≤ r'.raw := by
  apply required_raw_mono r r' _ (fresh_pool_mono d u q s fresh old hρ)
  exact (div_pos (add_pos d.activity.g_pos hz) (by linarith)).le

end
end MindFormal.A641Practice
