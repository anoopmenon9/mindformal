import MindFormal.Example.TaskPreparations.LearnerNative
import MindFormal.Example.TaskPreparations.CheckingLaw
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

/-! The complete learner certificate, with individual error Q and the
explicit two-query union bill for a simultaneous comparison. -/
namespace MindFormal.TaskPreparations
noncomputable section
open Set MeasureTheory

variable {Ω : Type*} [MeasurableSpace Ω]

/-- A source-specific first-passage event on the existing value bank;
no new record, run or threshold-search interface is introduced. -/
def learnerAcquired (E : StateExperiment Ω 5 2 Unit Unit (Coord 5))
    (lo hi : ℝ) (ω : Ω) : Prop :=
  ∃ τ ∈ Ioo lo hi,
    mindValue ((E.supportHistory ω).state τ) 1 0 () -
      mindValue ((E.supportHistory ω).state τ) 1 1 () = 3 / 10 ∧
    ∀ t ∈ Ico (0 : ℝ) τ,
      mindValue ((E.supportHistory ω).state t) 1 0 () -
        mindValue ((E.supportHistory ω).state t) 1 1 () < 3 / 10

theorem learner_signed_error (speed : ℝ)
    (E : StateExperiment Ω 5 2 Unit Unit (Coord 5)) (ω : Ω) (t : ℝ)
    (hv : ∀ b, |mindValue ((E.supportHistory ω).state t) 1 b () -
      learnerValueRef speed t 1 b| < 10000 * tiny) :
    |(mindValue ((E.supportHistory ω).state t) 1 0 () -
      mindValue ((E.supportHistory ω).state t) 1 1 ()) - signedForecast speed t| < 1 / 1000000 := by
  rw [← signedForecast_eq]
  have hid (a b c d : ℝ) : (a - b) - (c - d) = (a - c) - (b - d) := by ring
  rw [hid]
  have hh := abs_sub
    (mindValue ((E.supportHistory ω).state t) 1 0 () - learnerValueRef speed t 1 0)
    (mindValue ((E.supportHistory ω).state t) 1 1 () - learnerValueRef speed t 1 1)
  have hsmall : 2 * (10000 * tiny) < 1 / 1000000 := by norm_num [tiny]
  linarith [hv 0, hv 1]

variable (G : EquationGround Ω (Coord 5)) (hG : CompletedEquationGround G)

theorem fast_learner_certificate :
    let E := learnerExperiment 1 (by norm_num) G hG
    ∃ good : Set Ω, MeasurableSet good ∧ 1 - fullFailure 5 ≤ G.μ.real good ∧
      ∀ ω ∈ good, learnerAcquired E (1908 / 10000) (1911 / 10000) ω ∧
        E.supportRecord 2 false 0 ω = (0, Sum.inl 1) ∧
        E.supportRecord 2 false 1 ω = (1, Sum.inl 1) := by
  let E := learnerExperiment 1 (by norm_num) G hG
  obtain ⟨good, hm, hp, hc⟩ := learner_event 1 (by norm_num) (by norm_num) G hG
  refine ⟨good, hm, hp, fun ω hω ↦ ⟨?_, learner_initial_act 1 (by norm_num) G hG ω, ?_⟩⟩
  · obtain ⟨τ, hτ, hhit⟩ := learner_first_criterion E ω
      (speed := 1) (L := 19081 / 100000) (U := 19109 / 100000)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (fun t ht ↦ learner_signed_error 1 E ω t (fun b ↦ by
        simpa only [E, Rat.cast_one] using ((hc ω hω).2 t ht).1 1 b))
    exact ⟨τ, ⟨by linarith [hτ.1], by linarith [hτ.2]⟩, hhit⟩
  · apply learner_release_on_event 1 (by norm_num) G hG ω 1 (Or.inr rfl)
      (fun i ↦ by simpa only [Rat.cast_one] using ((hc ω hω).2 1 (by norm_num)).2 i)
      (by simpa only [Rat.cast_one] using learner_release_margins.1)
    intro j hj ho
    have hj0 : j = 0 := ho.resolve_right hj
    subst j
    simpa only [Rat.cast_one] using learner_release_margins.2.1

theorem slow_learner_certificate :
    let E := learnerExperiment (1 / 10) (by norm_num) G hG
    ∃ good : Set Ω, MeasurableSet good ∧ 1 - fullFailure 5 ≤ G.μ.real good ∧
      ∀ ω ∈ good, learnerAcquired E (1908 / 1000) (1911 / 1000) ω ∧
        E.supportRecord 2 false 0 ω = (0, Sum.inl 1) ∧
        E.supportRecord 2 false 1 ω = (1, Sum.inl 0) := by
  let E := learnerExperiment (1 / 10) (by norm_num) G hG
  obtain ⟨good, hm, hp, hc⟩ := learner_event (1 / 10) (by norm_num) (by norm_num) G hG
  refine ⟨good, hm, hp, fun ω hω ↦ ⟨?_, learner_initial_act (1 / 10) (by norm_num) G hG ω, ?_⟩⟩
  · obtain ⟨τ, hτ, hhit⟩ := learner_first_criterion E ω
      (speed := 1 / 10) (L := 19081 / 10000) (U := 19109 / 10000)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (fun t ht ↦ learner_signed_error (1 / 10) E ω t (fun b ↦ by
        simpa only [E, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using
          ((hc ω hω).2 t ht).1 1 b))
    exact ⟨τ, ⟨by linarith [hτ.1], by linarith [hτ.2]⟩, hhit⟩
  · apply learner_release_on_event (1 / 10) (by norm_num) G hG ω 0 (Or.inl rfl)
      (fun i ↦ ((hc ω hω).2 1 (by norm_num)).2 i)
      (by convert learner_release_margins.2.2.1 using 1 ; norm_num)
    intro j hj ho
    have hj1 : j = 1 := ho.resolve_left hj
    subst j
    convert learner_release_margins.2.2.2 using 1 <;> norm_num

theorem fast_learner_acquires :
    1 - fullFailure 5 ≤ G.μ.real {ω |
      learnerAcquired (learnerExperiment 1 (by norm_num) G hG)
        (1908 / 10000) (1911 / 10000) ω} := by
  let := G.probability
  obtain ⟨good, _, hp, hc⟩ := fast_learner_certificate G hG
  exact hp.trans (measureReal_mono (fun ω hω ↦ (hc ω hω).1))

theorem fast_learner_next_act :
    1 - fullFailure 5 ≤ G.μ.real {ω |
      (learnerExperiment 1 (by norm_num) G hG).supportRecord 2 false 0 ω = (0, Sum.inl 1) ∧
      (learnerExperiment 1 (by norm_num) G hG).supportRecord 2 false 1 ω = (1, Sum.inl 1)} := by
  let := G.probability
  obtain ⟨good, _, hp, hc⟩ := fast_learner_certificate G hG
  exact hp.trans (measureReal_mono (fun ω hω ↦ (hc ω hω).2))

theorem slow_learner_acquires :
    1 - fullFailure 5 ≤ G.μ.real {ω |
      learnerAcquired (learnerExperiment (1 / 10) (by norm_num) G hG)
        (1908 / 1000) (1911 / 1000) ω} := by
  let := G.probability
  obtain ⟨good, _, hp, hc⟩ := slow_learner_certificate G hG
  exact hp.trans (measureReal_mono (fun ω hω ↦ (hc ω hω).1))

theorem slow_learner_next_act :
    1 - fullFailure 5 ≤ G.μ.real {ω |
      (learnerExperiment (1 / 10) (by norm_num) G hG).supportRecord 2 false 0 ω = (0, Sum.inl 1) ∧
      (learnerExperiment (1 / 10) (by norm_num) G hG).supportRecord 2 false 1 ω =
        (1, Sum.inl 0)} := by
  let := G.probability
  obtain ⟨good, _, hp, hc⟩ := slow_learner_certificate G hG
  exact hp.trans (measureReal_mono (fun ω hω ↦ (hc ω hω).2))

theorem learner_disjoint_intervals :
    Disjoint (Ioo (1908 / 10000 : ℝ) (1911 / 10000)) (Ioo (1908 / 1000) (1911 / 1000)) ∧
    2 * fullFailure 5 < 1 / 1000000 ∧
    1 - 2 * fullFailure 5 ≤ G.μ.real {ω |
      learnerAcquired (learnerExperiment 1 (by norm_num) G hG)
        (1908 / 10000) (1911 / 10000) ω ∧
      learnerAcquired (learnerExperiment (1 / 10) (by norm_num) G hG)
        (1908 / 1000) (1911 / 1000) ω} := by
  let := G.probability
  refine ⟨Set.disjoint_left.mpr (fun t ht hs ↦ by linarith [ht.2, hs.1]), ?_, ?_⟩
  · have hh := fullFailure_le 5
    have hb : 2 * errorBudget 5 < 1 / 1000000 := by norm_num [errorBudget, tiny]
    linarith
  · obtain ⟨gf, hfm, hfp, hf⟩ := fast_learner_certificate G hG
    obtain ⟨gs, _, hsp, hs⟩ := slow_learner_certificate G hG
    have hh := mass_from_good_inter G.μ hfm hfp
      (rfl : G.μ.real gs = G.μ.real gs)
      (answer := {ω |
        learnerAcquired (learnerExperiment 1 (by norm_num) G hG)
          (1908 / 10000) (1911 / 10000) ω ∧
        learnerAcquired (learnerExperiment (1 / 10) (by norm_num) G hG)
          (1908 / 1000) (1911 / 1000) ω})
      (fun ω hω ↦ ⟨(hf ω hω.1).1, (hs ω hω.2).1⟩)
    linarith

end
end MindFormal.TaskPreparations
