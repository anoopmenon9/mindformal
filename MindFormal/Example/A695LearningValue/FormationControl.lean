import MindFormal.Example.A695LearningValue.FormationInput

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695LearningValue.Formation
noncomputable section
open Set MeasureTheory AccessibleOutcome
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

def path (pass : Bool) (H : ℝ≥0) : ControlledPath drift H where
  start := start
  input := input
  mode := fun _ ↦ heldMode (some 3)
  input_measurable := input_measurable
  mode_measurable := measurable_const
  input_nonnegative := fun t _ i ↦ (input_bounds t i).1
  mode_binary := by
    intro t ht i
    simp only [heldMode]
    split_ifs <;> simp
  input_bound := ⟨1 / 10,by norm_num,fun t _ ↦ input_norm t⟩
  path := ⟨fun t ↦ state pass t,
    (continuous_pi fun c ↦ (state_smooth pass c).continuous).comp continuous_subtype_val⟩
  initial := state_zero pass
  physical := fun t ↦ state_physical pass t.property.1

theorem path_extended (pass : Bool) (H : ℝ≥0) {t : ℝ}
    (ht : t ∈ Icc 0 (H : ℝ)) :
    (path pass H).path.IccExtend H.coe_nonneg t = state pass t :=
  Set.IccExtend_val H.coe_nonneg (path pass H).path ⟨t,ht⟩

/-- D4 is integrated, rather than included among the controlled noisy
coordinates. Every noisy derivative subtracts the full I--III drift. -/
theorem control_exists (pass : Bool) (H : ℝ≥0) :
    ∃ f : Sources → Lp ℝ 2 (volume.restrict (Ioc (0 : ℝ) (H : ℝ))),
      (∀ j, Continuous (DeterministicBrownianShift.Joint.primitive H f j)) ∧
      (∀ j, DeterministicBrownianShift.Joint.primitive H f j 0=0) ∧
      ∀ t : ℝ≥0, ∀ ht : t ≤ H, ∀ c,
        (path pass H).requiredDriver regular ⟨t,t.coe_nonneg,ht⟩ c =
          ∑ j, constant.matrix c j * DeterministicBrownianShift.Joint.primitive H f j t := by
  obtain ⟨f,hc,hz,hload⟩ := (path pass H).energy_control regular (state pass)
    (fun _ ↦ rfl) (state_smooth pass)
    (ContinuousLinearEquiv.refl ℝ (Sources → ℝ)) (by
      intro i l
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      have hs := (state_trace_derivative pass i t).deriv
      change deriv (fun s ↦ mindTrace (state pass s) i l) t = _
      rw [hs]
      unfold learningForcing
      rw [path_extended pass H ⟨ht.1.le,ht.2⟩]
      change _ = drift.rate l *
        (mindActivity (state pass t) i - mindTrace (state pass t) i l)
      have hr : drift.rate l=1 := by
        norm_num [drift,canonicalPresenceData,EquationInstance.drift,mind,
          A595Carried.Source.withGain,Concept.withResidue,Concept.withDrive,
          RationalMind.toInstance,data]
      rw [hr,one_mul])
  refine ⟨f,hc,hz,fun t ht c ↦ ?_⟩
  have he := (congrFun (hload ⟨t,t.coe_nonneg,ht⟩) c).symm
  rw [← loading_identity] at he
  exact he

variable {Ω : Type*} [MeasurableSpace Ω]

/-- On every finite horizon either prescribed complete path has positive
mass for the same global admitted experiment and the same received stream.
Both native records are proved, with no outcome supplied as a premise. -/
theorem path_positive (G : EquationGround Ω Sources) (hG : CompletedEquationGround G)
    (pass : Bool) (H : ℝ≥0) {δ : ℝ} (hd : 0 < δ) (hsmall : δ ≤ 1 / 10) :
    ∃ good : Set Ω, MeasurableSet good ∧ 0<G.μ good ∧
      ∀ ω ∈ good,
        (∀ t, 0 ≤ t → (global G hG ω).input t=input t) ∧
        (∀ t ∈ Icc 0 (H : ℝ), ‖(global G hG ω).state t-state pass t‖ ≤ δ/2 ∧
          (global G hG ω).pulse t=heldMode (some 3)) ∧
        ∀ c m, (((global G hG ω).native H c).search m).event=
          if (m : ℝ) * (global G hG ω).pause c ≤ H then
            some ((m : ℝ) * (global G hG ω).pause c,3) else none := by
  obtain ⟨f,hc,hz,hl⟩ := control_exists pass H
  have hp := admitted_controlled_path_positive (experiment G hG) H (path pass H)
    (DeterministicBrownianShift.Joint.primitive H f) hc hz hl
    (U := 1 / 10) (B := 2) (δ := δ) (by norm_num) (by norm_num) hd
    (fun t ↦ state_bound pass t.property.1) (fun t _ ↦ input_norm t)
    (fun _ ↦ rfl) (fun ω hg t ht ↦ actual_input G hG ω hg ht.1)
    3 (fun _ _ ↦ rfl) (by
      intro t ht y hy c i
      rw [path_extended pass H ht] at hy
      exact guard_margin pass y (hy.trans hsmall) c i)
  obtain ⟨good,hm,hp,hall⟩ := hp
  refine ⟨good,hm,hp,fun ω hω ↦ ?_⟩
  obtain ⟨hg,hstate,hr⟩ := hall ω hω
  refine ⟨fun t ht ↦ actual_input G hG ω hg ht,fun t ht ↦ ?_,hr⟩
  have h := hstate t ht
  rw [path_extended pass H ht] at h
  exact ⟨h.1,h.2.2⟩

end
end MindFormal.A695LearningValue.Formation
