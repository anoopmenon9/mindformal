import MindFormal.Run.A630MenuSearch.InputRate
import MindFormal.Tools.A630MenuSearch.ProductIntegral
set_option linter.style.header false
namespace MindFormal.A630MenuSearch
noncomputable section
open GroupsWorld
open scoped BigOperators
variable {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]
attribute [local instance] Classical.decEq

abbrev AugCoord (N n : ℕ) (T Λ : Type*) := Option (CoordinateIndex (Fin N) n T Λ)
abbrev DriveCoord (n : ℕ) (T : Type*) := Option (Fin n × T)

def driveProjection (i : Fin N) :
    (AugCoord N n T Λ → ℝ) →L[ℝ] (DriveCoord n T → ℝ) :=
  ContinuousLinearMap.pi fun z ↦ match z with
    | none => ContinuousLinearMap.proj none
    | some (b,a) => ContinuousLinearMap.proj (some (.inr (.inr (.inl (i,b,a)))))

def driveBranch (d : MindDriftData (Fin N) n T Λ) (q : ℝ)
    (z : DriveCoord n T → ℝ) : ℝ := d.drive (z none) q (fun b a ↦ z (some (b,a)))

def relationCoord (i j : Fin N) : AugCoord N n T Λ := some (.inl (i,j))
def activityCoord (j : Fin N) : AugCoord N n T Λ := some (.inr (.inl j))

def smoothInput (d : MindDriftData (Fin N) n T Λ) (q : ℝ) (i : Fin N) :
    (AugCoord N n T Λ → ℝ) → ℝ :=
  composedProduct (driveBranch d q) (driveProjection i) (relationCoord i) activityCoord

/-- Full smooth drive plus full incoming prediction; residue is kept as
its actual finite-variation increment, so no C² residue is imposed. -/
theorem smoothInput_smooth {d : MindDriftData (Fin N) n T Λ} {q : ℝ}
    (hD : ContDiff ℝ 2 (driveBranch d q)) (i : Fin N) :
    ContDiff ℝ 2 (smoothInput d q i) := composedProduct_smooth hD _ _ _

theorem smoothInput_first {d : MindDriftData (Fin N) n T Λ} {q : ℝ}
    (hD : ContDiff ℝ 2 (driveBranch d q)) (i : Fin N)
    (s h : AugCoord N n T Λ → ℝ) :
    fderiv ℝ (smoothInput d q i) s h =
      fderiv ℝ (driveBranch d q) (driveProjection i s) (driveProjection i h)+
        ∑ j, (s (relationCoord i j)*h (activityCoord j)+
          s (activityCoord j)*h (relationCoord i j)) := composedProduct_first hD _ _ _ _ _

theorem smoothInput_second {d : MindDriftData (Fin N) n T Λ} {q : ℝ}
    (hD : ContDiff ℝ 2 (driveBranch d q)) (i : Fin N)
    (s h k : AugCoord N n T Λ → ℝ) :
    secondFDeriv (smoothInput d q i) s h k =
      secondFDeriv (driveBranch d q) (driveProjection i s)
        (driveProjection i h) (driveProjection i k)+
        ∑ j, (h (relationCoord i j)*k (activityCoord j)+
          h (activityCoord j)*k (relationCoord i j)) := composedProduct_second hD _ _ _ _ _ _

def ordinaryPush (K : Fin N → ℝ) : AugCoord N n T Λ → ℝ
  | some (.inr (.inl j)) => K j
  | _ => 0

/-- The ordinary zero-floor contribution is exactly sum W_id dK_d.
World, relation, value and trace directions receive no physical regulator. -/
theorem smoothInput_floor {d : MindDriftData (Fin N) n T Λ} {q : ℝ}
    (hD : ContDiff ℝ 2 (driveBranch d q)) (i : Fin N)
    (s : AugCoord N n T Λ → ℝ) (K : Fin N → ℝ) :
    fderiv ℝ (smoothInput d q i) s (ordinaryPush K) =
      ∑ j, s (relationCoord i j)*K j := by
  rw [smoothInput_first hD]
  have hz : driveProjection (n := n) (T := T) (Λ := Λ) i (ordinaryPush K) = 0 := by
    ext z
    cases z with
    | none => rfl
    | some z => rcases z with ⟨b,a⟩; rfl
  rw [hz, map_zero, zero_add]
  simp only [ordinaryPush, activityCoord, relationCoord, mul_zero, add_zero]

end
end MindFormal.A630MenuSearch
