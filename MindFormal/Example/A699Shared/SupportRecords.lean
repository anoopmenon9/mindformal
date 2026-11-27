import MindFormal.Example.A699Shared.SupportSymmetry
import MindFormal.Example.A699Shared.SupportBounds
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A699Shared.SameSupport
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal
attribute [local instance] Classical.decEq Classical.propDecidable
variable {Ω : Type*} [MeasurableSpace Ω]

/-- First actual action label by the stated deadline, with no conditioning
on action. It is read from the constructed complete native record. -/
def firstBy (joint : Bool) (e : Scale) (G : EquationGround Ω Coord)
    (hG : CompletedEquationGround G) (H : ℝ≥0) (i : Fin 2) : Set Ω :=
  {ω | ((((global joint e G hG ω).toFinite H).coupledHistory false).val.val 0).2 = Sum.inl i}

theorem firstBy_measurable (joint : Bool) (e : Scale) (G : EquationGround Ω Coord)
    (hG : CompletedEquationGround G) (H : ℝ≥0) (i : Fin 2) :
    MeasurableSet (firstBy joint e G hG H i) := by
  have hm := (physicalBrownian_adapted_stopping
    (data joint e G hG).toPhysicalNoiseData).2.1 H
  have hh := hm.mono (G.filtration.le H) le_rfl
  exact measurableSet_eq_fun
    (((measurable_pi_apply 0).comp (measurable_subtype_coe.comp
      (measurable_subtype_coe.comp ((measurable_pi_apply false).comp hh)))).snd)
    measurable_const

theorem firstBy_iff (joint : Bool) (e : Scale) (G : EquationGround Ω Coord)
    (hG : CompletedEquationGround G) (H : ℝ≥0) (i : Fin 2) (ω : Ω) :
    ω ∈ firstBy joint e G hG H i ↔
      ∃ t, (((global joint e G hG ω).native H false).search 0).event = some (t,i) := by
  let R := global joint e G hG ω
  change (((R.toFinite H).coupledHistory false).val.val 0).2 = Sum.inl i ↔ _
  rw [(physical_coupled_solution (R.toFinite H)).2 false]
  simp only [nativeActionHistory]
  have he := physicalGlobal_native_event R H false 0
  change ((R.native H false).search 0).event =
    (((R.toFinite H).observe (R.toFinite H).coupledPath false).search 0).event at he
  rw [← he]
  cases hx : ((R.native H false).search 0).event with
  | none => simp [emptyActionSlot]
  | some p =>
    simp only [Sum.inl.injEq, Option.some.injEq]
    constructor
    · intro h
      exact ⟨p.1, Prod.ext rfl h⟩
    · rintro ⟨t, h⟩
      exact congrArg Prod.snd h

theorem joint_other_zero (e : Scale) (G : EquationGround Ω Coord)
    (hG : CompletedEquationGround G) (H : ℝ≥0) :
    G.μ.real (firstBy true e G hG H 1) = 0 := by
  have hz : G.μ (firstBy true e G hG H 1) = 0 := by
    apply measure_mono_null (t := {ω | ¬ ∀ H : ℝ≥0, ∀ t i,
      (((global true e G hG ω).native H false).search 0).event = some (t,i) → i = 0})
    · intro ω hω hs
      obtain ⟨t, ht⟩ := (firstBy_iff true e G hG H 1 ω).mp hω
      have hbad := hs H t 1 ht
      exact (by decide : (1 : Fin 2) ≠ 0) hbad
    · exact ae_iff.mp (joint_first_priority e G hG)
  exact congrArg ENNReal.toReal hz

/-- An actual arrival of one label while every rival remains below the
bar is its actual native first record. This is a pathwise IV/V consequence,
not a supplied probability or a replacement first-hit rule. -/
theorem firstBy_of_isolated_arrival (joint : Bool) (e : Scale)
    (G : EquationGround Ω Coord) (hG : CompletedEquationGround G)
    (H : ℝ≥0) (i : Fin 2) (ω : Ω) (ha : ω ∈ arrival joint e G hG H i)
    (ho : ∀ j, j ≠ i → ∀ t : HorizonTime (H : ℝ), path joint e G hG H j ω t < bar) :
    ω ∈ firstBy joint e G hG H i := by
  let R := global joint e G hG ω
  let S := R.native H false
  obtain ⟨u, hu⟩ := ha
  have hq : 0 ≤ R.reads.guards false (R.realPath u) i := sub_nonneg.mpr hu
  obtain ⟨t, j, he, _⟩ := native_qualified_by (S.search 0)
    (show (u : ℝ) ∈ Icc (S.release 0) H by rw [S.initial_release]; exact u.property) i hq
  have ht := (S.search 0).attained t j he
  have ht0 : 0 ≤ t := by simpa only [S.initial_release] using ht.1
  have hj : j = i := by
    by_contra hji
    have hb := ho j hji ⟨t, ht0, ht.2.1⟩
    change mindActivity (R.state t) j < bar at hb
    have hh := ht.2.2
    change 0 ≤ mindActivity (R.state t) j - bar at hh
    linarith
  exact (firstBy_iff joint e G hG H i ω).mpr ⟨t, hj ▸ he⟩

/-- A concrete positive joint Brownian tube forces either selected label
to win in the independent model. Rival targets and all II/III/D4 paths
continue; their actual target bound pays for the short deadline. -/
theorem independent_first_positive (G : EquationGround Ω Coord)
    (hG : CompletedEquationGround G) (i : Fin 2) :
    0 < G.μ.real (firstBy false unitScale G hG deadline i) := by
  let := G.probability
  let a : Coord → ℝ := fun j ↦ if j = .inr (.inl i) then 100 else 0
  have hp := BrownianTube.joint_brownian_linearTube G.isBrownian G.joint_independent
    (T := deadline) (by norm_num [deadline]) a (fun _ ↦ radius)
    (fun _ ↦ by norm_num [radius])
  have hs : {ω | ∀ j t, t ≤ deadline → |G.brownian j t ω - a j * t| < radius}
      ≤ᵐ[G.μ] firstBy false unitScale G hG deadline i := by
    filter_upwards [driver_original false unitScale G hG] with ω hw htube
    apply firstBy_of_isolated_arrival false unitScale G hG deadline i ω
    · apply path_upcross false unitScale G hG ω deadline i
      rw [hw]
      have h := (abs_lt.mp (htube (.inr (.inl i)) deadline le_rfl)).1
      simp only [a, ite_true] at h
      change bar * (1 + (deadline : ℝ)) < (1 : ℝ) * G.brownian (.inr (.inl i)) deadline ω
      norm_num [deadline, radius, bar] at h ⊢
      linarith
    · intro j hji t
      have hu := path_short_bound false unitScale G hG ω deadline j
        (b := radius) (by norm_num [radius]) (fun s ↦ ?_) t
      · have htd : (t : ℝ) ≤ deadline := t.property.2
        norm_num [deadline, radius, bar] at hu htd ⊢
        linarith
      · rw [hw]
        have hh := htube (.inr (.inl j)) ⟨s, s.property.1⟩ s.property.2
        simpa only [a, Sum.inr.injEq, Sum.inl.injEq, hji, ite_false, zero_mul,
          sub_zero, source, Bool.false_eq_true, ite_false, unitScale, one_mul] using hh.le
  exact ENNReal.toReal_pos (hp.trans_le (measure_mono_ae hs)).ne' (measure_ne_top _ _)

end
end MindFormal.A699Shared.SameSupport
