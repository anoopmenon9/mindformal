import MindFormal.Example.A699Shared.SupportConstruction
import MindFormal.Example.PageReductions.PreparationSymmetry
import MindFormal.Run.NativeHeldFocus
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A699Shared.SameSupport
noncomputable section
open Set MeasureTheory ProbabilityTheory ContentPermutation
open scoped NNReal
attribute [local instance] Classical.decEq Classical.propDecidable
variable {Ω : Type*} [MeasurableSpace Ω]

theorem focus_search_none (joint : Bool) (e : Scale) (G : EquationGround Ω Coord)
    (hG : CompletedEquationGround G) (ω : Ω) (H : ℝ) :
    ∀ j, (((global joint e G hG ω).native H true).search j).event = none := by
  apply native_schedule_quiet
  intro t _ _ i
  change min (_ - bar) ((0 : ℝ) - 1) < 0
  exact lt_of_le_of_lt (min_le_right _ _) (by norm_num)

theorem pulse_zero (joint : Bool) (e : Scale) (G : EquationGround Ω Coord)
    (hG : CompletedEquationGround G) (ω : Ω) (t : ℝ) :
    (global joint e G hG ω).pulse t = 0 :=
  native_schedule_quiet_pulse _ (focus_search_none joint e G hG ω t) t

theorem start_permutation (p : Equiv.Perm (Fin 2)) : state p startValue = startValue := by
  funext c
  rcases c with c | (c | (c | c)) <;> rfl

theorem joint_driver_permutation (e : Scale) (G : EquationGround Ω Coord)
    (p : Equiv.Perm (Fin 2)) (t : ℝ≥0) (ω : Ω) :
    state p (((noise true e).noise G).driver.path t ω) =
      ((noise true e).noise G).driver.path t ω := by
  funext c
  rcases c with ⟨i,j⟩ | (i | (⟨i,b,a⟩ | ⟨i,l⟩)) <;>
    simp [state, coord, loading_formula, source]

/-- Fixed-history uniqueness gives the exact common-noise symmetry of
the complete learning state. Native focus is proved unqualified, so no
externally supplied attention schedule or tie symmetry is used. -/
theorem joint_symmetry (e : Scale) (G : EquationGround Ω Coord)
    (hG : CompletedEquationGround G) (p : Equiv.Perm (Fin 2)) :
    ∀ᵐ ω ∂G.μ, ∀ t : ℝ, 0 ≤ t →
      state p ((global true e G hG ω).state t) = (global true e G hG ω).state t := by
  filter_upwards [ae_fields true e G hG] with ω hω t ht
  apply PageReductions.Preparation.global_symmetry (global true e G hG ω) ⟨t,ht⟩ p
    (start_permutation p) (fun s _ ↦ by
      rw [hω.1 s]
      exact joint_driver_permutation e G p s ω)
    (by
      intro s _ i
      unfold PhysicalGlobalData.input
      rw [hω.2]
      rfl)
    (fun s _ ↦ pulse_zero true e G hG ω s) t ⟨ht,le_rfl⟩

theorem joint_activity_equal (e : Scale) (G : EquationGround Ω Coord)
    (hG : CompletedEquationGround G) :
    ∀ᵐ ω ∂G.μ, ∀ t : ℝ, 0 ≤ t →
      mindActivity ((global true e G hG ω).state t) 0 =
        mindActivity ((global true e G hG ω).state t) 1 := by
  filter_upwards [joint_symmetry e G hG (Equiv.swap 0 1)] with ω hω t ht
  have h := congrArg (fun z ↦ mindActivity z 0) (hω t ht)
  simpa only [activity, Equiv.swap_apply_left] using h.symm

/-- Every actual first label of the joint model is the declared priority
label. This includes deferral, rather than conditioning on an arrival. -/
theorem joint_first_priority (e : Scale) (G : EquationGround Ω Coord)
    (hG : CompletedEquationGround G) :
    ∀ᵐ ω ∂G.μ, ∀ H : ℝ≥0, ∀ t i,
      (((global true e G hG ω).native H false).search 0).event = some (t,i) → i = 0 := by
  filter_upwards [joint_activity_equal e G hG] with ω hs H t i he
  let R := global true e G hG ω
  let S := R.native H false
  have ha := (S.search 0).attained t i he
  have ht : 0 ≤ t := by simpa only [S.initial_release] using ha.1
  have hx : mindActivity (R.state t) 0 = mindActivity (R.state t) i := by
    fin_cases i
    · rfl
    · exact hs t ht
  have hq : 0 ≤ R.reads.guards false (R.realPath t) 0 := by
    change 0 ≤ mindActivity (R.state t) 0 - bar
    rw [hx]
    exact ha.2.2
  have hscore : R.reads.scores false (R.realPath t) 0 =
      R.reads.scores false (R.realPath t) i := hx
  exact le_antisymm ((S.search 0).priority t i he 0 hq hscore) (Fin.zero_le i)

end
end MindFormal.A699Shared.SameSupport
