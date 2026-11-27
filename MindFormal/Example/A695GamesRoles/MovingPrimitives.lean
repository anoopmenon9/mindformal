import MindFormal.Example.A695GamesRoles.LearnerNoise

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A695GamesRoles.Learner
noncomputable section
open Set

def requiredCoordinate : Coord→Prop
  | .inr (.inr (.inr _)) => False
  | _ => True

/-- All required original innovations are strictly positive. Trace
coordinates retain their stated deterministic equation. -/
theorem positive_original_rows (a : Fin 2) (K : ℕ) {epsilon : ℝ} (he : 0<epsilon)
    (z : InstanceArguments 7 2 Unit Unit) (c : Coord) (hc : requiredCoordinate c) :
    (mind a K epsilon he).amplitude z c (a,originalSource c)=epsilon^12 ∧ 0<epsilon^12 := by
  rw [native_loading]
  rcases c with ij | (i | (iba | il))
  all_goals simp only [requiredCoordinate] at hc
  all_goals first
    | exact hc.elim
    | exact ⟨by simp [coordinateRow],pow_pos he 12⟩

structure MovingPrimitives (a : Fin 2) (K : ℕ) (epsilon : ℝ) (he : 0<epsilon) : Prop where
  admission : InstanceAdmission (mind a K epsilon he)
  gain : (mind a K epsilon he).gain 0 < (mind a K epsilon he).gain (fun _ _ ↦ 1)
  rates : 0<(mind a K epsilon he).η 0 ∧ (mind a K epsilon he).η 0<(mind a K epsilon he).η 1
  valueDrive : (mind a K epsilon he).drive 1 0 0 <
    (mind a K epsilon he).drive 1 0 (fun _ _ ↦ 1)
  pulseDrive : (mind a K epsilon he).drive 1 0 0 < (mind a K epsilon he).drive 1 1 0
  rows : ∀ z c,requiredCoordinate c →
    (mind a K epsilon he).amplitude z c (a,originalSource c)=epsilon^12 ∧ 0<epsilon^12

theorem moving_primitives (a : Fin 2) (K : ℕ) {epsilon : ℝ} (he : 0<epsilon) :
    MovingPrimitives a K epsilon he := by
  refine ⟨admitted a K he,?_,unequal_rates a K he,?_,?_,positive_original_rows a K he⟩
  · exact A630GameLearning.Source.gain_nonconstant (pow_pos he 6)
  · change A630GameLearning.Source.drive (epsilon^6) 1 0 0<
      A630GameLearning.Source.drive (epsilon^6) 1 0 (fun _ _ ↦ 1)
    norm_num [A630GameLearning.Source.drive,Saturation.ratio,Saturation.magnitude]
    positivity
  · exact (A630GameLearning.Source.drive_order (pow_pos he 6)).2.1 1 0

end
end MindFormal.A695GamesRoles.Learner
