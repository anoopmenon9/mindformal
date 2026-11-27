import MindFormal.Example.A699Shared.CommonRecurrence
import MindFormal.Example.A699Shared.CommonRelations
import MindFormal.Equations.NativeCompletion
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A699Shared.CommonNoise
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal
variable {Ω : Type*} [MeasurableSpace Ω]

/-- The fully constructed RP19 run has a positive finite first actual action,
and its label is almost surely the first fixed-priority content. Common noise
does not remove either II writer or III. The activity crossing and the native
record are derived, including positive time from the strictly subthreshold
start; neither a successful path nor a chosen internal label is supplied. -/
theorem ae_first_act (P : Parameters) (G : EquationGround Ω Coord)
    (hG : CompletedEquationGround G) :
    ∀ᵐ ω ∂G.μ, ∃ t : ℝ, 0 < t ∧ (global P G hG ω).event false 0 = some (t, 0) := by
  filter_upwards [ae_activity_upcross P G hG 0 P.level,
    ae_content_symmetry P G hG] with ω hx hs
  obtain ⟨H, _, hH⟩ := hx 0
  let R := global P G hG ω
  let S := R.native H false
  have hq : 0 ≤ R.reads.guards false (R.realPath H) 0 := by
    change 0 ≤ mindActivity (R.state H) 0 - P.level
    exact sub_nonneg.mpr hH.le
  obtain ⟨t, j, he, htH⟩ := native_qualified_by (S.search 0)
    (show (H : ℝ) ∈ Icc (S.release 0) H by rw [S.initial_release]; exact ⟨H.coe_nonneg, le_rfl⟩)
    0 hq
  have ha := (S.search 0).attained t j he
  have ht0 : 0 ≤ t := by simpa only [S.initial_release] using ha.1
  have heq : R.reads.scores false (R.realPath t) 0 =
      R.reads.scores false (R.realPath t) j := by
    change mindActivity (R.state t) 0 = mindActivity (R.state t) j
    fin_cases j
    · rfl
    · exact (hs t ht0).1
  have hq0 : 0 ≤ R.reads.guards false (R.realPath t) 0 := by
    change 0 ≤ mindActivity (R.state t) 0 - P.level
    have haq := ha.2.2
    change 0 ≤ mindActivity (R.state t) j - P.level at haq
    change mindActivity (R.state t) 0 = mindActivity (R.state t) j at heq
    rw [heq]
    exact haq
  have hj : j = 0 := le_antisymm ((S.search 0).priority t j he 0 hq0 heq) (Fin.zero_le j)
  subst j
  have hpos : 0 < t := by
    apply lt_of_le_of_ne ht0
    intro hz
    have hbad := ha.2.2
    rw [← hz] at hbad
    change 0 ≤ mindActivity (R.state 0) 0 - P.level at hbad
    rw [global_start P G hG ω] at hbad
    change 0 ≤ 0 - P.level at hbad
    linarith [P.level_pos]
  refine ⟨t, hpos, ?_⟩
  change ((R.native H false).search 0).event = some (t, 0) at he
  rw [physicalGlobal_native_event, physicalGlobal_event_eq] at he
  cases hglobal : R.event false 0 with
  | none => simp [hglobal, censorNativeEvent] at he
  | some p =>
    rw [hglobal] at he
    simp only [censorNativeEvent] at he
    split_ifs at he
    · exact he

end
end MindFormal.A699Shared.CommonNoise
