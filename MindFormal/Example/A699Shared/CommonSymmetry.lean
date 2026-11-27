import MindFormal.Example.A699Shared.CommonConstruction
import MindFormal.Example.PageReductions.PreparationSymmetry
import MindFormal.Run.NativeHeldFocus
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A699Shared.CommonNoise
noncomputable section
open Set MeasureTheory ProbabilityTheory ContentPermutation
open scoped NNReal
attribute [local instance] Classical.decEq Classical.propDecidable
variable {Ω : Type*} [MeasurableSpace Ω]

theorem focus_search_none (P : Parameters) (G : EquationGround Ω Coord)
    (hG : CompletedEquationGround G) (ω : Ω) (H : ℝ) :
    ∀ j, (((global P G hG ω).native H true).search j).event = none := by
  apply native_schedule_quiet
  intro t _ _ i
  change min (_-0) ((0 : ℝ)-1) < 0
  exact lt_of_le_of_lt (min_le_right _ _) (by norm_num)

theorem focus_none (P : Parameters) (G : EquationGround Ω Coord)
    (hG : CompletedEquationGround G) (ω : Ω) (j : ℕ) :
    (global P G hG ω).event true j = none := by
  cases he : (global P G hG ω).event true j with
  | none => rfl
  | some p =>
    have hp := physicalGlobal_event_nonneg (global P G hG ω) true j p he
    let H : ℝ≥0 := ⟨p.1,hp⟩
    have hn := focus_search_none P G hG ω H j
    rw [physicalGlobal_native_event,physicalGlobal_event_eq,he] at hn
    have hh : p.1 ≤ (H : ℝ) := le_rfl
    simp [censorNativeEvent,hh] at hn

theorem pulse_zero (P : Parameters) (G : EquationGround Ω Coord)
    (hG : CompletedEquationGround G) (ω : Ω) (t : ℝ) :
    (global P G hG ω).pulse t = 0 :=
  native_schedule_quiet_pulse _ (focus_search_none P G hG ω t) t

theorem start_permutation (P : Parameters) (e : Equiv.Perm (Fin 2)) :
    state e (startValue P) = startValue P := by
  funext c
  rcases c with c | (c | (c | c)) <;> rfl

theorem driver_permutation (P : Parameters) (G : EquationGround Ω Coord)
    (e : Equiv.Perm (Fin 2)) (t : ℝ≥0) (ω : Ω) :
    state e (((constantNoise P).noise G).driver.path t ω) =
      ((constantNoise P).noise G).driver.path t ω := by
  funext c
  rcases c with ⟨i,j⟩ | (i | (⟨i,b,a⟩ | ⟨i,l⟩)) <;>
    simp [state,coord,loading_formula,mindFloor,loading,source]

/-- Fixed-history uniqueness on each compact horizon proves the permutation
symmetry of the actual native state. Focus quietness is derived above. -/
theorem ae_permutation (P : Parameters) (G : EquationGround Ω Coord)
    (hG : CompletedEquationGround G) (e : Equiv.Perm (Fin 2)) :
    ∀ᵐ ω ∂G.μ, ∀ t : ℝ, 0 ≤ t →
      state e ((global P G hG ω).state t) = (global P G hG ω).state t := by
  filter_upwards [ae_fields P G hG] with ω hω t ht
  apply PageReductions.Preparation.global_symmetry (global P G hG ω) ⟨t,ht⟩ e
    (start_permutation P e) (fun s _ ↦ by
      rw [hω.1 s]
      exact driver_permutation P G e s ω)
    (by
      intro s _ i
      unfold PhysicalGlobalData.input
      rw [hω.2])
    (fun s _ ↦ pulse_zero P G hG ω s) t ⟨ht,le_rfl⟩

/-- RP19's activity, trace and value equalities are conclusions on the original
common run, before any scalar endpoint law is applied. -/
theorem ae_content_symmetry (P : Parameters) (G : EquationGround Ω Coord)
    (hG : CompletedEquationGround G) :
    ∀ᵐ ω ∂G.μ, ∀ t : ℝ, 0 ≤ t →
      mindActivity ((global P G hG ω).state t) 0 =
        mindActivity ((global P G hG ω).state t) 1 ∧
      mindTrace ((global P G hG ω).state t) 0 =
        mindTrace ((global P G hG ω).state t) 1 ∧
      mindValue ((global P G hG ω).state t) 0 =
        mindValue ((global P G hG ω).state t) 1 ∧
      mindRelation ((global P G hG ω).state t) 0 0 =
        mindRelation ((global P G hG ω).state t) 1 1 ∧
      mindRelation ((global P G hG ω).state t) 0 1 =
        mindRelation ((global P G hG ω).state t) 1 0 := by
  filter_upwards [ae_permutation P G hG (Equiv.swap 0 1)] with ω hω t ht
  have he := hω t ht
  have ha := congrArg (fun s ↦ mindActivity s 0) he
  have hr := congrArg (fun s ↦ mindTrace s 0) he
  have hv := congrArg (fun s ↦ mindValue s 0) he
  have hW := congrArg (fun s ↦ mindRelation s 0 0) he
  have hW' := congrArg (fun s ↦ mindRelation s 0 1) he
  simp only [activity,trace,value,relation,Equiv.swap_apply_left,Equiv.swap_apply_right]
    at ha hr hv hW hW'
  exact ⟨ha.symm,hr.symm,hv.symm,hW.symm,hW'.symm⟩

end
end MindFormal.A699Shared.CommonNoise
