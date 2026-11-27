import MindFormal.Run.A630MenuSearch.NativeRead
import MindFormal.Tools.A630MenuSearch.SourceContraction
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
namespace MindFormal.A630MenuSearch
noncomputable section
open GroupsWorld
open scoped BigOperators
attribute [local instance] Classical.decEq
variable {N n : ℕ} {T Λ J : Type*} [Fintype T] [Fintype Λ] [Fintype J]

theorem drive_first_no_world (F : (DriveCoord n T → ℝ) → ℝ)
    (z v : DriveCoord n T → ℝ) (hv : v none = 0) :
    fderiv ℝ F z v = ∑ b, ∑ τ, stateFirst F z (some (b,τ))*v (some (b,τ)) := by
  rw [stateFirst_expansion]
  simp [Fintype.sum_option, hv, Fintype.sum_prod_type]

theorem drive_second_no_world (F : (DriveCoord n T → ℝ) → ℝ)
    (z v : DriveCoord n T → ℝ) (hv : v none = 0) :
    secondFDeriv F z v v = ∑ b, ∑ τ, ∑ b', ∑ τ',
      stateSecond F z (some (b,τ)) (some (b',τ'))*v (some (b,τ))*v (some (b',τ')) := by
  rw [stateSecond_expansion]
  simp [Fintype.sum_option, hv, Fintype.sum_prod_type]

theorem smoothInput_martingale {d : MindDriftData (Fin N) n T Λ} {q : ℝ}
    (hD : ContDiff ℝ 2 (driveBranch d q)) (i : Fin N)
    (s v : AugCoord N n T Λ → ℝ) (hv : v none = 0) :
    fderiv ℝ (smoothInput d q i) s v =
      (∑ b, ∑ τ, stateFirst (driveBranch d q) (driveProjection i s) (some (b,τ))*
        v (some (.inr (.inr (.inl (i,b,τ))))))+
      ∑ j, (s (relationCoord i j)*v (activityCoord j)+
        s (activityCoord j)*v (relationCoord i j)) := by
  rw [smoothInput_first hD,
    drive_first_no_world _ _ (driveProjection i v) hv]
  rfl

/-- Half the full original-source Hessian is the value covariance
correction plus the relation/activity cross covariance. -/
theorem smoothInput_covariance {d : MindDriftData (Fin N) n T Λ} {q : ℝ}
    (hD : ContDiff ℝ 2 (driveBranch d q)) (i : Fin N)
    (s : AugCoord N n T Λ → ℝ) (v : J → AugCoord N n T Λ → ℝ)
    (hv : ∀ j, v j none = 0) :
    (1/2:ℝ)*(∑ a, ∑ b, stateSecond (smoothInput d q i) s a b *
      (∑ j, v j a*v j b)) =
      (1/2:ℝ)*(∑ j, ∑ b, ∑ τ, ∑ b', ∑ τ',
        stateSecond (driveBranch d q) (driveProjection i s) (some (b,τ)) (some (b',τ'))*
          v j (some (.inr (.inr (.inl (i,b,τ)))))*
          v j (some (.inr (.inr (.inl (i,b',τ'))))))+
      ∑ d, ∑ j, v j (relationCoord i d)*v j (activityCoord d) := by
  calc
    _ = (1/2:ℝ)*(∑ j, secondFDeriv (smoothInput d q i) s (v j) (v j)) :=
      congrArg (fun z : ℝ ↦ (1/2:ℝ)*z) (source_contraction (smoothInput d q i) s v)
    _ = _ := ?_
  simp_rw [smoothInput_second hD,
    drive_second_no_world _ _ (driveProjection i (v _)) (hv _)]
  rw [Finset.sum_add_distrib, mul_add]
  congr 1
  have he j : (∑ d, (v j (relationCoord i d)*v j (activityCoord d)+
      v j (activityCoord d)*v j (relationCoord i d))) =
      2*∑ d, v j (relationCoord i d)*v j (activityCoord d) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro d _
    ring
  simp_rw [he, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  ring

end
end MindFormal.A630MenuSearch
