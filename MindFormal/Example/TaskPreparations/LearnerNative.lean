import MindFormal.Example.TaskPreparations.LearnerMargins
import MindFormal.Example.TaskPreparations.NativeActs
import MindFormal.Run.ScalarHitMeasurability
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

/-! First passage of the trained forecast uses the existing native scalar
search. The next act uses the existing V schedule and its actual initial release. -/
namespace MindFormal.TaskPreparations
noncomputable section
open Set MeasureTheory
open scoped NNReal

variable {Ω : Type*} [MeasurableSpace Ω]

theorem learner_first_criterion
    (E : StateExperiment Ω 5 2 Unit Unit (Coord 5)) (ω : Ω)
    {speed L U : ℝ} (hspeed : 0 ≤ speed) (hL : 0 < L) (hLU : L ≤ U) (hU : U ≤ 2)
    (hscaleL : speed * L = 19081 / 100000) (hscaleU : speed * U = 19109 / 100000)
    (herror : ∀ t ∈ Icc (0 : ℝ) 2,
      |(mindValue ((E.supportHistory ω).state t) 1 0 () -
        mindValue ((E.supportHistory ω).state t) 1 1 ()) - signedForecast speed t| < 1 / 1000000) :
    ∃ τ ∈ Icc L U,
      mindValue ((E.supportHistory ω).state τ) 1 0 () -
        mindValue ((E.supportHistory ω).state τ) 1 1 () = 3 / 10 ∧
      ∀ t ∈ Ico (0 : ℝ) τ,
        mindValue ((E.supportHistory ω).state t) 1 0 () -
          mindValue ((E.supportHistory ω).state t) 1 1 () < 3 / 10 := by
  let F := E.supportHistory ω
  let v : ℝ → ℝ := fun t ↦ mindValue (F.state t) 1 0 () - mindValue (F.state t) 1 1 ()
  have hv : Continuous v := ((continuous_apply _).comp F.state.continuous).sub
    ((continuous_apply _).comp F.state.continuous)
  let x : C(HorizonTime (2 : ℝ), ℝ) := ⟨fun t ↦ v t, hv.comp continuous_subtype_val⟩
  let S := scalarNativeSearch (by norm_num : (0 : ℝ) ≤ 2) (3 / 10) x
  have hx (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 2) :
      x.IccExtend (by norm_num : (0 : ℝ) ≤ 2) t = v t :=
    Set.IccExtend_val (by norm_num) x ⟨t, ht⟩
  have hbefore (t : ℝ) (ht : t ∈ Icc (0 : ℝ) L) : v t < 3 / 10 := by
    have hb := learner_criterion_lower hspeed ht.1
      (by nlinarith [mul_le_mul_of_nonneg_left ht.2 hspeed] : speed * t ≤ 19081 / 100000)
    have he := (abs_lt.mp (herror t ⟨ht.1, ht.2.trans (hLU.trans hU)⟩)).2
    change v t - signedForecast speed t < _ at he
    linarith
  have hqual : 3 / 10 ≤ v U := by
    have hb := learner_criterion_upper hscaleU
    have he := (abs_lt.mp (herror U ⟨hL.le.trans hLU, hU⟩)).1
    change -(1 / 1000000) < v U - signedForecast speed U at he
    linarith
  obtain ⟨τ, hτ, hevent⟩ := native_first_certificate S 0
    (L := L) (U := U) (hL.le.trans hLU) hU
    (fun t ht hlt _ ↦ by
      rw [hx t ⟨ht, hlt.le.trans (hLU.trans hU)⟩]
      linarith [hbefore t ⟨ht, hlt.le⟩])
    (by rw [hx U ⟨hL.le.trans hLU, hU⟩]; linarith)
    (fun _ _ j hj _ ↦ False.elim (hj (Subsingleton.elim _ _)))
  have hearly : ∀ t ∈ Ico (0 : ℝ) τ, v t < 3 / 10 := by
    intro t ht
    have hh := S.earliest τ 0 hevent t ht.1 ht.2 0
    change x.IccExtend _ t - 3 / 10 < 0 at hh
    rw [hx t ⟨ht.1, ht.2.le.trans (hτ.2.trans hU)⟩] at hh
    linarith
  have hatt : 3 / 10 ≤ v τ := by
    have hh := (S.attained τ 0 hevent).2.2
    change 0 ≤ x.IccExtend _ τ - 3 / 10 at hh
    rw [hx τ ⟨hL.le.trans hτ.1, hτ.2.trans hU⟩] at hh
    linarith
  obtain ⟨s, hs, heq⟩ := intermediate_value_Icc (hL.le.trans hτ.1) hv.continuousOn
    ⟨(hbefore 0 ⟨le_rfl, hL.le⟩).le, hatt⟩
  have hst : s = τ := by
    apply le_antisymm hs.2
    by_contra hn
    have hh := hearly s ⟨hs.1, lt_of_not_ge hn⟩
    linarith
  subst s
  exact ⟨τ, hτ, heq, hearly⟩

theorem learner_initial_act (speed : ℚ) (hspeed : 0 < speed)
    (G : EquationGround Ω (Coord 5)) (hG : CompletedEquationGround G) (ω : Ω) :
    (learnerExperiment speed hspeed G hG).supportRecord 2 false 0 ω = (0, Sum.inl 1) := by
  let E := learnerExperiment speed hspeed G hG
  let F := E.supportHistory ω
  have hstart : F.state 0 = (E.start.state ω).val := physicalGlobal_state_zero F
  have hscore (i : Fin 5) : F.reads.scores false (F.realPath 0) i =
      (![9 / 20, 9 / 10, 1 / 5, 0, 0] : Fin 5 → ℝ) i := by
    change (mind (learnerData speed) (learner_admissible speed hspeed)).reads.scores false _ i = _
    unfold learnerData
    rw [table_output]
    change mindActivity (F.state 0) i + mindValue (F.state 0) i 0 () -
      mindValue (F.state 0) i 1 () = _
    rw [hstart]
    change ((learnerStart i : ℚ) : ℝ) + ((learnerValues i 0 : ℚ) : ℝ) -
      ((learnerValues i 1 : ℚ) : ℝ) = _
    fin_cases i <;> norm_num [learnerStart, learnerValues]
  have hbar : E.mind.reads.actionBar = (1 / 5 : ℝ) := by
    change ((1 / 5 : ℚ) : ℝ) = _
    norm_num
  apply act_at_release E ω 2 0 0 1 (F.native 2 false |>.initial_release) (by norm_num) rfl
  · rw [hscore, hbar]
    norm_num
  · intro j hj ho
    rw [hscore, hscore]
    change (j == 0 || j == 1) = true at ho
    have hj0 : j = 0 := by simpa [hj] using ho
    subst j
    norm_num

theorem learner_release_on_event (speed : ℚ) (hspeed : 0 < speed)
    (G : EquationGround Ω (Coord 5)) (hG : CompletedEquationGround G) (ω : Ω)
    (w : Fin 5) (hw : w = 0 ∨ w = 1)
    (herror : ∀ i,
      |((learnerExperiment speed hspeed G hG).supportHistory ω).reads.scores false
        (((learnerExperiment speed hspeed G hG).supportHistory ω).realPath 1) i -
          learnerScore speed 1 i| < 1 / 1000000)
    (hqual : 1 / 5 + 1 / 1000000 < learnerScore speed 1 w)
    (hmax : ∀ j, j ≠ w → (j = 0 ∨ j = 1) →
      learnerScore speed 1 j + 2 / 1000000 < learnerScore speed 1 w) :
    (learnerExperiment speed hspeed G hG).supportRecord 2 false 1 ω = (1, Sum.inl w) := by
  let E := learnerExperiment speed hspeed G hG
  have hr := next_release_of_record E ω 2 0 0 1 (learner_initial_act speed hspeed G hG ω)
  have hrelease : ((E.supportHistory ω).native 2 false).release 1 = 1 := by
    change _ = 0 + ((1 : ℚ) : ℝ) at hr
    simpa using hr
  have hbar : E.mind.reads.actionBar = (1 / 5 : ℝ) := by
    change ((1 / 5 : ℚ) : ℝ) = _
    norm_num
  apply act_at_release E ω 2 1 1 w hrelease (by norm_num)
    (by rcases hw with rfl | rfl <;> rfl)
  · rw [hbar]
    have hh := (abs_lt.mp (herror w)).1
    linarith
  · intro j hj ho
    have hout : j = 0 ∨ j = 1 := by
      change (j == 0 || j == 1) = true at ho
      simpa using ho
    have hh := hmax j hj hout
    have h1 := (abs_lt.mp (herror w)).1
    have h2 := (abs_lt.mp (herror j)).2
    linarith

end
end MindFormal.TaskPreparations
