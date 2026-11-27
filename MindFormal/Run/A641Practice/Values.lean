import MindFormal.Run.A641Practice.Residue

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A641Practice
noncomputable section
open Set
open scoped BigOperators
variable {C T Λ : Type*} {n : ℕ} [Fintype C]

def valueRoute (d : MindDriftData C n T Λ) (s : MindState C n T Λ) (i : C) : ℝ :=
  d.residue (mindTrace s i)+∑ j, mindRelation s i j*mindActivity s j

/-- AS4.9's matched-background comparison. Only this carrier's bank is
varied; every other transformed numerator remains in the rival pool. -/
def valueTarget (d : MindDriftData C n T Λ) (u q : C → ℝ)
    (s : MindState C n T Λ) (i : C) (v : Fin n → T → ℝ) : ℝ :=
  residueTarget d u q s i
    (d.residue (mindTrace s i)+d.drive (u i) (q i) v-d.drive (u i) (q i) (mindValue s i))

theorem value_target_formula (d : MindDriftData C n T Λ) (u q : C → ℝ)
    (s : MindState C n T Λ) (i : C) (v : Fin n → T → ℝ) :
    valueTarget d u q s i v =
      max (d.transform.ψ (valueRoute d s i+d.drive (u i) (q i) v)/
        (rivalPool d u q s i+d.transform.ψ (valueRoute d s i+d.drive (u i) (q i) v))-
          d.activity.g) 0 := by
  have he : restInput d u q s i+(d.residue (mindTrace s i)+d.drive (u i) (q i) v-
      d.drive (u i) (q i) (mindValue s i))=valueRoute d s i+d.drive (u i) (q i) v := by
    dsimp only [restInput,valueRoute]
    ring
  simp only [valueTarget,residueTarget,he]

theorem value_target_actual (d : MindDriftData C n T Λ) (u q : C → ℝ)
    (s : MindState C n T Λ) (i : C) :
    valueTarget d u q s i (mindValue s i) =
      normalizedTarget d.activity.σ d.activity.g (assembledInputs d u q s) i := by
  unfold valueTarget
  rw [add_sub_cancel_right, residueTarget_actual]

theorem value_target_requirement (d : MindDriftData C n T Λ) (u q : C → ℝ)
    (s : MindState C n T Λ) (i : C) {z : ℝ} (hz : 0 < z) (hz1 : z < 1-d.activity.g)
    (r : RequiredRaw d.transform d.activity.g z (rivalPool d u q s i))
    (v : Fin n → T → ℝ) :
    z ≤ valueTarget d u q s i v ↔ r.raw-valueRoute d s i ≤ d.drive (u i) (q i) v := by
  rw [valueTarget, residue_target_requirement d u q s i hz hz1 r]
  dsimp only [residueDebt, restInput, valueRoute]
  constructor <;> intro h <;> linarith

theorem value_gap_saturates (d : MindDriftData C n T Λ) (u q : C → ℝ)
    (s : MindState C n T Λ) (i : C) (v w : Fin n → T → ℝ)
    (he : d.drive (u i) (q i) v=d.drive (u i) (q i) w) :
    valueTarget d u q s i v=valueTarget d u q s i w := by
  simp only [value_target_formula,he]

variable [Fintype T]

def bankMagnitude (v : Fin n → T → ℝ) : ℝ := ∑ b, ∑ a, |v b a|

def saturatedDrive (u q : ℝ) (v : Fin n → T → ℝ) : ℝ :=
  (u+q)*(1+min 1 (u+q+bankMagnitude v))

theorem saturated_drive_flat {u q : ℝ} (h : 1 ≤ u+q) (v : Fin n → T → ℝ) :
    saturatedDrive u q v=2*(u+q) := by
  have hv : 0 ≤ bankMagnitude v :=
    Finset.sum_nonneg (fun b _ ↦ Finset.sum_nonneg (fun a _ ↦ abs_nonneg (v b a)))
  unfold saturatedDrive
  rw [min_eq_left (by linarith)]
  ring

/-- A one-parameter matched drive family with an actual nonzero magnitude
response, retaining an arbitrary neutral drive B and declared response f. -/
def responsiveDrive (B : ℝ → ℝ → ℝ)
    (f : ℝ → ℝ → (Fin n → T → ℝ) → ℝ) (a u q : ℝ) (v : Fin n → T → ℝ) : ℝ :=
  B u q+a*f u q v

omit [Fintype T] in
theorem responsive_gap_change (B : ℝ → ℝ → ℝ)
    (f : ℝ → ℝ → (Fin n → T → ℝ) → ℝ) (a a' u q : ℝ) (v : Fin n → T → ℝ)
    (hf0 : f u q 0=0) :
    (responsiveDrive B f a' u q v-responsiveDrive B f a' u q 0)-
      (responsiveDrive B f a u q v-responsiveDrive B f a u q 0)=(a'-a)*f u q v := by
  simp only [responsiveDrive,hf0,mul_zero,add_zero]
  ring

end
end MindFormal.A641Practice
