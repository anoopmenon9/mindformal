import MindFormal.Example.TaskPreparations.CheckingRun
import MindFormal.Example.TaskPreparations.CheckingMargins
import MindFormal.Example.TaskPreparations.CheckingLaw
import MindFormal.Example.TaskPreparations.NativeActs
import MindFormal.Chapters.Ch18.FourReads
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

/-! The separate D7 bits and native first-answer law of MT18.3,
using the chapter's existing finite instruments. -/
namespace MindFormal.TaskPreparations
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal

variable {Ω : Type*} [MeasurableSpace Ω]
variable (strength : ℚ) (G : EquationGround Ω (Coord 8)) (hG : CompletedEquationGround G)
  (χ : Ω → ℝ) (hχ : ∀ ω, χ ω ∈ Icc (0 : ℝ) (1 / 7))
  (hF0 : Measurable[G.filtration 0] χ)

theorem checking_correct_on_event (ω : Ω) (hγ : 21 / 200 ≤ (strength : ℝ) * χ ω)
    (he : ∀ t ∈ Icc (0 : ℝ) 10,
      ‖mindActivity (((checkingExperiment strength G hG χ hχ hF0).supportHistory ω).state t) -
        checkingRef strength (χ ω) t‖ < 1 / 10 ^ 55 ∧
      ∀ i, |((checkingExperiment strength G hG χ hχ hF0).supportHistory ω).reads.scores false
          (((checkingExperiment strength G hG χ hχ hF0).supportHistory ω).realPath t) i -
        checkingRef strength (χ ω) t i| < 1 / 1000000) :
    let E := checkingExperiment strength G hG χ hχ hF0
    FourReads.awareness (E.supportHistory ω).x (12 / 100) 10 4 ∧
      ¬ FourReads.awareness (E.supportHistory ω).x (12 / 100) 10 3 ∧
      (E.supportRecord 10 false 0 ω).2 = Sum.inl 4 := by
  let E := checkingExperiment strength G hG χ hχ hF0
  have ha (i : Fin 8) :
      |(E.supportHistory ω).x 10 i - checkingRef strength (χ ω) 10 i| < 1 / 1000000 := by
    have hh := (norm_le_pi_norm
      (mindActivity ((E.supportHistory ω).state 10) - checkingRef strength (χ ω) 10) i).trans_lt
      ((he 10 (by norm_num)).1.trans (by norm_num : (1 / 10 ^ 55 : ℝ) < 1 / 1000000))
    simpa only [Pi.sub_apply, Real.norm_eq_abs, PhysicalGlobalData.x] using hh
  have hm := checking_good_margins hγ
  have hd := abs_lt.mp (ha 4)
  have hl := abs_lt.mp (ha 3)
  have hdref : checkingRef strength (χ ω) 10 4 = conclusion ((strength : ℝ) * χ ω) 10 := rfl
  have hlref : checkingRef strength (χ ω) 10 3 = lure ((strength : ℝ) * χ ω) 10 := rfl
  rw [hdref] at hd
  rw [hlref] at hl
  refine ⟨by dsimp [FourReads.awareness]; linarith [hm.1],
    by dsimp [FourReads.awareness]; linarith [hm.2.1], ?_⟩
  have hbar : E.mind.reads.actionBar = (16 / 100 : ℝ) := by
    norm_num [E, checkingExperiment, experiment, mind, RationalMind.toInstance, checkingData, data]
  obtain ⟨t, _, ht⟩ := first_act_from_margins E ω 10 4 (checkingRef strength (χ ω)) rfl
    (fun t ht ↦ (he t ht).2) (by rw [hbar]; exact hm.1)
    (by
      intro t ht j hj ho
      have hj3 : j = 3 := by
        change (j == 3 || j == 4) = true at ho
        simp only [Bool.or_eq_true, beq_iff_eq] at ho
        exact ho.resolve_right hj
      subst j
      rw [hbar]
      exact hm.2.2 t ht)
  exact congrArg Prod.snd ht

theorem checking_wrong_on_event (ω : Ω) (hγ : (strength : ℝ) * χ ω = 9 / 100)
    (he : ∀ t ∈ Icc (0 : ℝ) 10,
      ‖mindActivity (((checkingExperiment strength G hG χ hχ hF0).supportHistory ω).state t) -
        checkingRef strength (χ ω) t‖ < 1 / 10 ^ 55 ∧
      ∀ i, |((checkingExperiment strength G hG χ hχ hF0).supportHistory ω).reads.scores false
          (((checkingExperiment strength G hG χ hχ hF0).supportHistory ω).realPath t) i -
        checkingRef strength (χ ω) t i| < 1 / 1000000) :
    let E := checkingExperiment strength G hG χ hχ hF0
    FourReads.awareness (E.supportHistory ω).x (12 / 100) 10 3 ∧
      (E.supportRecord 10 false 0 ω).2 = Sum.inl 3 := by
  let E := checkingExperiment strength G hG χ hχ hF0
  have ha : |(E.supportHistory ω).x 10 3 - lure (9 / 100) 10| < 1 / 1000000 := by
    have hh := (norm_le_pi_norm
      (mindActivity ((E.supportHistory ω).state 10) - checkingRef strength (χ ω) 10) 3).trans_lt
      ((he 10 (by norm_num)).1.trans (by norm_num : (1 / 10 ^ 55 : ℝ) < 1 / 1000000))
    change |(E.supportHistory ω).x 10 3 - lure ((strength : ℝ) * χ ω) 10| < _ at hh
    simpa only [hγ] using hh
  have hm := checking_weak_low_margins
  refine ⟨by dsimp [FourReads.awareness]; linarith [(abs_lt.mp ha).1, hm.1], ?_⟩
  have hbar : E.mind.reads.actionBar = (16 / 100 : ℝ) := by
    norm_num [E, checkingExperiment, experiment, mind, RationalMind.toInstance, checkingData, data]
  obtain ⟨t, _, ht⟩ := first_act_by_margins E ω 10 (11 / 5) (by norm_num) 3
    (checkingRef strength (χ ω)) rfl
    (fun t ht ↦ (he t ⟨ht.1, ht.2.trans (by norm_num)⟩).2)
    (by rw [hbar]; change _ < lure ((strength : ℝ) * χ ω) (11 / 5); rw [hγ]; exact hm.2.1)
    (by
      intro t ht j hj ho
      have hj4 : j = 4 := by
        change (j == 3 || j == 4) = true at ho
        simp only [Bool.or_eq_true, beq_iff_eq] at ho
        exact ho.resolve_left hj
      subst j
      rw [hbar]
      change conclusion ((strength : ℝ) * χ ω) t < _
      rw [hγ]
      exact hm.2.2 t ⟨ht.1, ht.2.trans (by norm_num)⟩)
  exact congrArg Prod.snd ht

theorem checking_correct_probabilities
    (hs : (strength : ℝ) ∈ Icc (0 : ℝ) (3 / 2))
    (hγ : ∀ᵐ ω ∂G.μ, 21 / 200 ≤ (strength : ℝ) * χ ω) :
    let E := checkingExperiment strength G hG χ hχ hF0
    1 - fullFailure 8 ≤ G.μ.real {ω |
      FourReads.awareness (E.supportHistory ω).x (12 / 100) 10 4} ∧
    G.μ.real {ω | FourReads.awareness (E.supportHistory ω).x (12 / 100) 10 3} ≤ fullFailure 8 ∧
    1 - fullFailure 8 ≤ G.μ.real {ω | (E.supportRecord 10 false 0 ω).2 = Sum.inl 4} := by
  let := G.probability
  let E := checkingExperiment strength G hG χ hχ hF0
  obtain ⟨good, _, hp, hc⟩ := checking_event strength hs G hG χ hχ hF0
  have hh ω hω hgam := checking_correct_on_event strength G hG χ hχ hF0 ω hgam
    (hc ω hω).2
  refine ⟨mass_from_good_ae G.μ hp hγ (fun ω hω hgam ↦ (hh ω hω hgam).1), ?_,
    mass_from_good_ae G.μ hp hγ (fun ω hω hgam ↦ (hh ω hω hgam).2.2)⟩
  have hn := mass_from_good_ae G.μ hp hγ (answer := {ω |
    FourReads.awareness (E.supportHistory ω).x (12 / 100) 10 3}ᶜ)
    (fun ω hω hgam ↦ (hh ω hω hgam).2.1)
  have hsum := probReal_add_probReal_compl (μ := G.μ)
    (FourReads.awareness_measurable E (12 / 100) 10 3)
  simp only [NNReal.coe_ofNat] at hsum
  linarith

theorem checking_weak_uncertain
    (hlaw : HasLaw χ uncertainLaw G.μ) :
    let E := checkingExperiment (21 / 20) G hG χ hχ hF0
    3 / 4 - fullFailure 8 ≤ G.μ.real {ω |
      FourReads.awareness (E.supportHistory ω).x (12 / 100) 10 3} ∧
    3 / 4 - fullFailure 8 ≤ G.μ.real {ω | (E.supportRecord 10 false 0 ω).2 = Sum.inl 3} := by
  let := G.probability
  obtain ⟨good, hm, hp, hc⟩ := checking_event (21 / 20) (by norm_num) G hG χ hχ hF0
  have hh (ω : Ω) (hω : ω ∈ good) (hlo : χ ω = 3 / 35) :=
    checking_wrong_on_event (21 / 20) G hG χ hχ hF0 ω (by rw [hlo]; norm_num) (hc ω hω).2
  constructor
  · exact mass_from_good_inter G.μ hm hp (uncertain_low_mass hlaw)
      (fun ω hω ↦ (hh ω hω.1 hω.2).1)
  · exact mass_from_good_inter G.μ hm hp (uncertain_low_mass hlaw)
      (fun ω hω ↦ (hh ω hω.1 hω.2).2)

end
end MindFormal.TaskPreparations
