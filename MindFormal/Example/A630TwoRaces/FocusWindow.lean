import MindFormal.Example.A630TwoRaces.NativeEstimates
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A630TwoRaces
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld CountableContinuationRepair
open scoped NNReal
attribute [local instance] Classical.decEq Classical.propDecidable

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  [ℱ.IsRightContinuous] {B : RaceCoord → ℝ≥0 → Ω → ℝ}
  {hB : BrownianFiltration μ ℱ B}
  {hnull : ∀ s : Set Ω, μ s = 0 → MeasurableSet[ℱ 0] s}
  {noise f : ℝ} {hn : 0 < noise} {hf : 0 < f} {hf100 : f ≤ 100}
  {bar : ℝ} {ω : Ω}
  (G : RacePath hB hnull hn hf hf100 bar false ω)

include G in
theorem race_constant_before_focus (t : ℝ) (ht : t ∈ Icc 0 1)
    (hfirst : (t.toNNReal : WithTop ℝ≥0) ≤
      firstQualification (raceExperiment hB hnull hn hf bar false).observed () true ω)
    (i : Fin 3) :
    |mindActivity ((raceExperiment hB hnull hn hf bar false).observed.path () t.toNNReal ω) i -
      raceTargets i * (1-Real.exp (-t))| ≤ raceError f false := by
  simpa only [Bool.false_eq_true, ite_false, twoStage, sub_self, zero_mul, add_zero,
    neg_one_mul] using race_before_focus G t ht hfirst i

include G in
theorem race_other_focus_negative (t : ℝ) (ht : t ∈ Icc 0 1)
    (hfirst : (t.toNNReal : WithTop ℝ≥0) ≤
      firstQualification (raceExperiment hB hnull hn hf bar false).observed () true ω)
    (hbar : 2 / 5 + raceError f false + raceEv < bar)
    (i : Fin 3) (hi : i ≠ 1) :
    (raceExperiment hB hnull hn hf bar false).observed.nativeGuard 1 ω () true t i < 0 := by
  have hx := (abs_le.mp (race_constant_before_focus G t ht hfirst i)).2
  have hv := (abs_le.mp (race_attention_offset G t ht i)).2
  rw [race_focus_guard G t ht i]
  refine lt_of_le_of_lt (min_le_right _ _) ?_
  fin_cases i
  · norm_num [raceTargets] at hx hv ⊢
    nlinarith [Real.exp_pos (-t)]
  · exact False.elim (hi rfl)
  · norm_num [raceTargets] at hx hv ⊢
    linarith

include G in
/-- The printed focus-window inequalities are checked on the hypothetical
no-focus prefix and at the attained native focus. No schedule is an input. -/
theorem race_focus_window {L U : ℝ} (hL : 0 ≤ L) (hLU : L ≤ U) (hU : U ≤ 1)
    (haw : 1 / 100 + raceError f false ≤ (3 / 10) * (1 - Real.exp (-U)))
    (hqual : bar < 1 + (3 / 10) * (1 - Real.exp (-U)) - raceError f false - raceEv)
    (hbefore : 1 + (3 / 10) * (1 - Real.exp (-L)) + raceError f false + raceEv < bar)
    (hother : 2 / 5 + raceError f false + raceEv < bar) :
    ∃ F, L < F ∧ F ≤ U ∧
      (firstSearch (raceExperiment hB hnull hn hf bar false).observed 1 ω () true rfl).event =
        some (F,1) := by
  apply prefix_first_window _ () true 1 ω rfl 1 hL hLU hU
  · intro hfirst
    have ht : U ∈ Icc (0:ℝ) 1 := ⟨hL.trans hLU,hU⟩
    have hx := abs_le.mp (race_constant_before_focus G U ht hfirst 1)
    have hv := abs_le.mp (race_attention_offset G U ht 1)
    rw [race_focus_guard G U ht 1, le_min_iff]
    norm_num [raceTargets] at hx hv
    constructor <;> linarith
  · intro t ht hfirst i
    have ht1 : t ∈ Icc (0:ℝ) 1 := ⟨ht.1,ht.2.trans (hLU.trans hU)⟩
    by_cases hi : i = 1
    · subst i
      have hx := (abs_le.mp (race_constant_before_focus G t ht1 hfirst 1)).2
      have hv := (abs_le.mp (race_attention_offset G t ht1 1)).2
      have he : Real.exp (-L) ≤ Real.exp (-t) := Real.exp_le_exp.mpr (by linarith [ht.2])
      rw [race_focus_guard G t ht1 1]
      apply lt_of_le_of_lt (min_le_right _ _) _
      norm_num [raceTargets] at hx hv
      linarith
    · exact race_other_focus_negative G t ht1 hfirst hother i hi
  · intro t ht hfirst i hi
    exact race_other_focus_negative G t ⟨ht.1,ht.2.trans hU⟩ hfirst hother i hi

theorem race_pulse_after {F s : ℝ} (hF : 0 < F)
    (hit : (firstSearch (raceExperiment hB hnull hn hf bar false).observed 1 ω () true rfl).event =
      some (F, 1)) (hs : s ∈ Icc F 1) :
    G.realization.path.pulse s = (fun i ↦ if i = 1 then 1 else 0) := by
  rw [race_path_pulse G]
  apply rawMode_first_pulse _ () 1 ω rfl (fun _ ↦ rfl) hit
    (Real.toNNReal_le_iff_le_coe.mpr hs.2)
  · rw [Real.coe_toNNReal _ (hF.le.trans hs.1)]
    exact hs.1
  · have hρ : ((raceExperiment hB hnull hn hf bar false).observed.member ()).pause true = 1 := by
      rw [raceExperiment_member]
      norm_num [raceMind, A595Carried.Source.withGain, withRaceDrive,
        RationalMind.toInstance, raceData]
    rw [hρ]
    rw [Real.coe_toNNReal _ (hF.le.trans hs.1)]
    linarith [hs.2]

include G in
/-- The actual first focus and its refractory separation force one pulse
on this horizon. Both complete writer displacements have already been paid
by raceError; only the auxiliary constant targets are calculated here. -/
theorem race_constant_pulse_estimate {F t : ℝ} (hF : 0 < F)
    (hit : (firstSearch (raceExperiment hB hnull hn hf bar false).observed 1 ω () true rfl).event =
      some (F, 1)) (ht : t ∈ Icc 0 1) (a b : Fin 3 → ℝ)
    (ha : a = raceTargets)
    (hb : ∀ i, normalizedTarget 1 (1 / 10)
      (fun j ↦ (![10, 8, 1] : Fin 3 → ℝ) j + f * (if j = 1 then 1 else 0)) i = b i)
    (i : Fin 3) :
    |mindActivity ((raceExperiment hB hnull hn hf bar false).observed.path () t.toNNReal ω) i -
      twoStage 1 (a i) (b i) F t| ≤ raceError f false := by
  have hfirst := firstQualification_of_event _ () true 1 ω rfl hit
  apply race_activity_twoStage G hF.le ht i
  · intro s hs
    have hz : G.realization.path.pulse s = 0 := by
      rw [race_path_pulse G]
      apply rawMode_zero_before_first _ () ω rfl (fun _ ↦ rfl)
      rw [hfirst]
      apply WithTop.coe_lt_coe.mpr
      apply NNReal.coe_lt_coe.mp
      rw [Real.coe_toNNReal _ hs.1.le, Real.coe_toNNReal _ hF.le]
      exact hs.2.trans_le (min_le_right _ _)
    rw [hz,ha]
    simpa only [raceInput, Bool.false_eq_true, false_and, ite_false,
      Pi.zero_apply, mul_zero, add_zero] using race_targets i
  · intro s hs
    have hFs : F < s := by
      rcases le_total t F with h | h
      · rw [min_eq_left h] at hs
        linarith [hs.1,hs.2]
      · simpa only [min_eq_right h] using hs.1
    rw [race_pulse_after G hF hit ⟨hFs.le,hs.2.le.trans ht.2⟩]
    simpa only [raceInput, Bool.false_eq_true, false_and, ite_false] using hb i

end
end MindFormal.A630TwoRaces
