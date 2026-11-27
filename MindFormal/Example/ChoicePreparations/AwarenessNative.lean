import MindFormal.Example.ChoicePreparations.AwarenessExperiment
import MindFormal.Equations.NativeComparison

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.ChoicePreparations.Awareness
noncomputable section
open Set MeasureTheory
open scoped NNReal
variable {Ω : Type*} [MeasurableSpace Ω]

/-- The source's unscaled value contrast on its original ground. -/
def contrast (G : EquationGround Ω Coord) (i : Fin 2) (t : ℝ≥0) (z : Ω) : ℝ :=
  G.brownian (.inr (.inr (.inl (i,0,())))) t z -
    G.brownian (.inr (.inr (.inl (i,1,())))) t z

set_option maxHeartbeats 1600000 in
-- Reduction follows the complete own-run adapter to its two primitive value rows.
/-- Subtracting the two complete III equations leaves only the two
independent innovations. No value or gain path is held. -/
theorem value_contrast (ε : ℝ) (hε : 0 < ε) (G : EquationGround Ω Coord)
    (hG : CompletedEquationGround G) (H : ℝ≥0) :
    ∀ᵐ z ∂G.μ, ∀ t ∈ Icc (0 : ℝ) H, ∀ i,
      ((experiment ε hε G hG H).supportHistory z).v t i 0 () -
        ((experiment ε hε G hG H).supportHistory z).v t i 1 () =
          contrast G i t.toNNReal z := by
  let E := experiment ε hε G hG H
  filter_upwards [own_innovations ε hε G hG H,
    physicalBrownian_good_ae E.own.data.toPhysicalNoiseData] with z hz hgood t ht i
  let R := E.supportHistory z
  have he0 := E.support_history_equation z t ht.1 (.inr (.inr (.inl (i,0,()))))
  have he1 := E.support_history_equation z t ht.1 (.inr (.inr (.inl (i,1,()))))
  have hd (s : ℝ) :
      assembledDrift R.data (R.input s) (R.pulse s) (R.state s)
        (.inr (.inr (.inl (i,0,())))) =
      assembledDrift R.data (R.input s) (R.pulse s) (R.state s)
        (.inr (.inr (.inl (i,1,())))) :=
    value_drift_eq ε _ _ _ i
  have hint := intervalIntegral.integral_congr (μ := volume)
    (a := (0 : ℝ)) (b := t) (fun s _ ↦ hd s)
  have hs : R.state 0 = 0 := physicalGlobal_state_zero R
  have htime : t.toNNReal ≤ H := Real.toNNReal_le_iff_le_coe.mpr ht.2
  have hv0 := (hz t.toNNReal htime).2.1 i 0
  have hv1 := (hz t.toNNReal htime).2.1 i 1
  change R.state t _ = R.state 0 _ + _ + R.driver t.toNNReal _ + 0 at he0 he1
  rw [hs, E.own_driver_eq hgood, hv0] at he0
  rw [hs, E.own_driver_eq hgood, hv1] at he1
  change R.state t _ - R.state t _ = _
  dsimp only [contrast]
  rw [he0, he1, hint]
  simp only [Pi.zero_apply, zero_add, add_zero]
  ring

/-- The only eligible output is content 0 and its native guard is the
complete value contrast minus the action bar one. -/
theorem native_guard (ε : ℝ) (hε : 0 < ε) (G : EquationGround Ω Coord)
    (hG : CompletedEquationGround G) (H : ℝ≥0) (z : Ω) (t : ℝ) (i : Fin 2) :
    let R := (experiment ε hε G hG H).supportHistory z
    R.reads.guards false (R.realPath t) i =
      if i = 0 then R.v t i 0 () - R.v t i 1 () - 1 else -1 := by
  intro R
  change (if data.outputs i then (mind ε).reads.output
    (physicalReadState i (R.realPath t)) - (data.actionBar : ℝ) else -1) = _
  rw [(reads ε _).1]
  simp only [data, Rat.cast_one, decide_eq_true_eq]
  rfl

set_option maxHeartbeats 1600000 in
-- Native search types carry the complete constructed experiment.
/-- The first retained native act exists by H exactly when the original
variance-two contrast reaches one. The event concerns the full own run. -/
theorem first_action_iff (ε : ℝ) (hε : 0 < ε) (G : EquationGround Ω Coord)
    (hG : CompletedEquationGround G) (H : ℝ≥0) :
    ∀ᵐ z ∂G.μ,
      (∃ t, (experiment ε hε G hG H).supportRecord H false 0 z = (t, Sum.inl 0)) ↔
        ∃ t ≤ H, 1 ≤ contrast G 0 t z := by
  let E := experiment ε hε G hG H
  filter_upwards [value_contrast ε hε G hG H] with z hz
  let R := E.supportHistory z
  let S := R.native H false
  have hr : S.release 0 = 0 := S.initial_release
  constructor
  · rintro ⟨t, ht⟩
    have he := (E.support_record_event_iff H false 0 z t 0).mp ht
    have ha := (S.search 0).attained t 0 he
    rw [hr] at ha
    have hh := ha.2.2
    rw [native_guard, ite_eq_left rfl, hz t ⟨ha.1,ha.2.1⟩ 0] at hh
    exact ⟨t.toNNReal, Real.toNNReal_le_iff_le_coe.mpr ha.2.1, by linarith⟩
  · rintro ⟨t, ht, hh⟩
    have hq : 0 ≤ R.reads.guards false (R.realPath t) 0 := by
      rw [native_guard, ite_eq_left rfl, hz t ⟨t.coe_nonneg,ht⟩ 0, Real.toNNReal_coe]
      linarith
    obtain ⟨s, j, he, _⟩ := native_qualified_by (S.search 0)
      (show (t : ℝ) ∈ Icc (S.release 0) H by rw [hr]; exact ⟨t.coe_nonneg,ht⟩) 0 hq
    have hj : j = 0 := by
      have ha := (S.search 0).attained s j he |>.2.2
      rw [native_guard] at ha
      split_ifs at ha with hj
      · exact hj
      · norm_num at ha
    subst j
    exact ⟨s, (E.support_record_event_iff H false 0 z s 0).mpr he⟩

end
end MindFormal.ChoicePreparations.Awareness
