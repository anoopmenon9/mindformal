import MindFormal.Example.A695LearningValue.HelperBank

set_option linter.style.header false
set_option linter.style.longLine false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695LearningValue
noncomputable section
open Set MeasureTheory OverlapSource

def helperReference (dual : Bool) : ActivityReference helperBank (helperInput dual) :=
  heldReference helperBank _ (helper_input_measurable dual)

def helperCut : HorizonTime H := ⟨2, by norm_num [H]⟩
def helperPost (dual : Bool) : C(HorizonTime (H - (helperCut : ℝ)), Fin 18 → ℝ) :=
  shiftPath helperCut (helperReference dual).path

theorem helper_at_two (dual : Bool) (i : Fin 18) :
    (helperReference dual).path helperCut i = (constantReference helperBank helperCue).path helperCut i := by
  have hh := activity_prefix_constant helperBank (helperInput dual) (helperReference dual)
    helperCue helperCut (fun s hs ↦ helper_input_cue dual hs)
  exact congrArg (fun p : C(HorizonTime (helperCut : ℝ), Fin 18 → ℝ) ↦
    p ⟨helperCut, helperCut.property.1, le_rfl⟩ i) hh

theorem helper_cue_quiet_target (x : Fin 18 → ℝ) (i : Fin 18) (hi : 2 ≤ i.val) :
    heldTarget helperBank helperCue x i = 0 := by
  have hni : ¬i.val < 2 := not_lt.mpr hi
  norm_num [heldTarget, normalizedTarget, helper_raw, helperCue, hni, gate]

theorem helper_cue_quiet (t : HorizonTime H) (i : Fin 18) (hi : 2 ≤ i.val) :
    (constantReference helperBank helperCue).path t i = 0 := by
  rw [constant_reference_response]
  have hq : (fun s ↦ heldTarget helperBank helperCue
      ((constantReference helperBank helperCue).path.IccExtend (by norm_num [H]) s) i) =
      fun _ ↦ (0 : ℝ) := funext (fun _ ↦ helper_cue_quiet_target _ i hi)
  rw [hq]
  simp [ReflectedLinear.response]

theorem helper_cue_target (x : Fin 18 → ℝ) (hx2 : x 2 = 0) (hx3 : x 3 = 0)
    (i : Fin 18) (hi : i.val < 2) :
    heldTarget helperBank helperCue x i = 91 / 300 := by
  norm_num [heldTarget, normalizedTarget, helper_raw, helperCue, hx2, hx3, pool,
    Fin.sum_univ_succ, hi, gate]

theorem helper_cue_active (t : HorizonTime H) (i : Fin 18) (hi : i.val < 2) :
    (constantReference helperBank helperCue).path t i = (91 / 300) * (1 - Real.exp (-(t : ℝ))) := by
  rw [constant_reference_response]
  have hq : (fun s ↦ heldTarget helperBank helperCue
      ((constantReference helperBank helperCue).path.IccExtend (by norm_num [H]) s) i) =
      fun _ ↦ (91 / 300 : ℝ) := by
    funext s
    apply helper_cue_target _ ?_ ?_ i hi
    · exact helper_cue_quiet (projIcc 0 H (by norm_num [H]) s) 2 (by decide)
    · exact helper_cue_quiet (projIcc 0 H (by norm_num [H]) s) 3 (by decide)
  rw [hq]
  unfold ReflectedLinear.response
  rw [intervalIntegral.integral_mul_const, integral_exp]
  have he : Real.exp (-(t : ℝ)) * Real.exp (t : ℝ) = 1 := by rw [← Real.exp_add]; simp
  norm_num only [Real.exp_zero]
  nlinarith

theorem helper_post_initial (dual : Bool) (i : Fin 18) :
    helperPost dual ⟨0, by norm_num [helperCut, H]⟩ i =
      if i.val < 2 then (91 / 300) * (1 - Real.exp (-2)) else 0 := by
  have he : shiftTime helperCut ⟨0, by norm_num [helperCut, H]⟩ = helperCut := by
    apply Subtype.ext
    exact add_zero _
  change (helperReference dual).path (shiftTime helperCut _) i = _
  rw [he, helper_at_two]
  split_ifs with hi
  · exact helper_cue_active helperCut i hi
  · exact helper_cue_quiet helperCut i (le_of_not_gt hi)

theorem helper_post_dynamics (dual : Bool) (i : Fin 18) :
    ScalarDynamics (by norm_num [helperCut, H]) (pathCoordinate (helperPost dual) i) 0
      (fun s ↦ heldTarget helperBank (helperRetention dual)
        ((helperPost dual).IccExtend (by norm_num [helperCut, H]) s) i -
        (pathCoordinate (helperPost dual) i).IccExtend (by norm_num [helperCut, H]) s) := by
  have hd := (reference_scalar_dynamics helperBank (helperInput dual)
    (helperReference dual) i).shift helperCut
  have hz : shiftPath helperCut (0 : C(HorizonTime H, ℝ)) = 0 := by ext; rfl
  rw [hz] at hd
  apply hd.congr_forcing
  intro s hs
  have hi : (helperCut : ℝ) + s ∈ Ioo (2 : ℝ) H := by
    dsimp [helperCut] at *
    constructor <;> linarith [hs.1, hs.2]
  change heldTarget helperBank (helperInput dual (helperCut + s))
    ((helperReference dual).path.IccExtend (by norm_num [H]) (helperCut + s)) i -
    (pathCoordinate (helperReference dual).path i).IccExtend (by norm_num [H]) (helperCut + s) = _
  rw [helper_input_retention dual hi]
  have hv := shift_extend_eq (by norm_num [H]) helperCut (helperReference dual).path
    ⟨hs.1.le, hs.2.le⟩
  have hc := shift_extend_eq (by norm_num [H]) helperCut
    (pathCoordinate (helperReference dual).path i) ⟨hs.1.le, hs.2.le⟩
  change heldTarget helperBank (helperRetention dual)
      ((helperReference dual).path.IccExtend (by norm_num [H]) (helperCut + s)) i -
      (pathCoordinate (helperReference dual).path i).IccExtend (by norm_num [H]) (helperCut + s) = _
  rw [← hv, ← hc]
  rfl

theorem helper_post_response (dual : Bool) (i : Fin 18)
    (t : HorizonTime (H - (helperCut : ℝ))) :
    helperPost dual t i = ReflectedLinear.response
      (fun s ↦ heldTarget helperBank (helperRetention dual)
        ((helperPost dual).IccExtend (by norm_num [helperCut, H]) s) i)
      (helperPost dual ⟨0, by norm_num [helperCut, H]⟩ i) t := by
  apply ReflectedLinear.deterministic_identity (by norm_num [helperCut, H])
    (x := pathCoordinate (helperPost dual) i) ?_ (fun _ _ ↦ le_max_right _ _)
    (helper_post_dynamics dual i)
  exact (continuous_apply i).comp ((held_target_continuous helperBank).comp
    (continuous_const.prodMk ((helperPost dual).IccExtend (by norm_num [helperCut, H])).continuous))

end
end MindFormal.A695LearningValue
