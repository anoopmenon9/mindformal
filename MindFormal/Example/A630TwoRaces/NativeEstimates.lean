import MindFormal.Example.A630TwoRaces.Estimates
import MindFormal.Run.A630TwoRaces.Window
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A630TwoRaces
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld CountableContinuationRepair
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

def raceTargets : Fin 3 → ℝ := ![2/5, 3/10, 0]
def raceSwitchedTargets : Fin 3 → ℝ := ![899/1010, 0, 0]

theorem race_targets (i : Fin 3) :
    normalizedTarget 1 (1/10) (![10,8,1] : Fin 3 → ℝ) i = raceTargets i := by
  fin_cases i <;> norm_num [normalizedTarget, pool, Fin.sum_univ_succ, raceTargets]

theorem race_switched_targets (i : Fin 3) :
    normalizedTarget 1 (1/10) (![1000,8,1] : Fin 3 → ℝ) i = raceSwitchedTargets i := by
  fin_cases i <;> norm_num [normalizedTarget, pool, Fin.sum_univ_succ, raceSwitchedTargets]

theorem race_reads (noise f bar : ℝ) :
    (raceMind noise f bar).reads.awarenessBar = 1/100 ∧
      (raceMind noise f bar).reads.attentionBar = bar ∧
      (raceMind noise f bar).reads.actionBar = 1/5 ∧
      (raceMind noise f bar).reads.outputs = (fun i ↦ decide (i ≠ 2)) := by
  norm_num [raceMind, A595Carried.Source.withGain, withRaceDrive,
    RationalMind.toInstance, raceData]

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  [ℱ.IsRightContinuous] {B : RaceCoord → ℝ≥0 → Ω → ℝ}
  {hB : BrownianFiltration μ ℱ B}
  {hnull : ∀ s : Set Ω, μ s = 0 → MeasurableSet[ℱ 0] s}
  {noise f : ℝ} {hn : 0 < noise} {hf : 0 < f} {hf100 : f ≤ 100}
  {bar : ℝ} {switched : Bool} {ω : Ω}
  (G : RacePath hB hnull hn hf hf100 bar switched ω)

include G in
theorem race_focus_guard (t : ℝ) (ht : t ∈ Icc 0 1) (i : Fin 3) :
    (raceExperiment hB hnull hn hf bar switched).observed.nativeGuard 1 ω () true t i =
      min (mindActivity ((raceExperiment hB hnull hn hf bar switched).observed.path ()
        t.toNNReal ω) i - 1/100)
        (mindActivity ((raceExperiment hB hnull hn hf bar switched).observed.path ()
          t.toNNReal ω) i +
            mindValue ((raceExperiment hB hnull hn hf bar switched).observed.path ()
              t.toNNReal ω) i 1 () - bar) := by
  rw [FiniteData.focus_guard G t ht i, raceExperiment_member]
  rw [(race_reads noise f bar).1, (race_reads noise f bar).2.1]
  have hx := (G.box t.toNNReal (Real.toNNReal_le_iff_le_coe.mpr ht.2) le_top).1 i |>.1
  change min _ ((raceMind noise f bar).reads.attention _ - bar) = _
  rw [race_attention]
  simp only [Real.coe_toNNReal _ hx]

include G in
theorem race_action_guard (t : ℝ) (ht : t ∈ Icc 0 1) (i : Fin 3) :
    (raceExperiment hB hnull hn hf bar switched).observed.nativeGuard 1 ω () false t i =
      if i = 2 then -1 else
        mindActivity ((raceExperiment hB hnull hn hf bar switched).observed.path ()
          t.toNNReal ω) i + (raceSmall : ℝ) *
            (mindValue ((raceExperiment hB hnull hn hf bar switched).observed.path ()
              t.toNNReal ω) i 0 () -
            mindValue ((raceExperiment hB hnull hn hf bar switched).observed.path ()
              t.toNNReal ω) i 1 ()) - 1/5 := by
  rw [FiniteData.action_guard G t ht i, raceExperiment_member]
  rw [(race_reads noise f bar).2.2.1, (race_reads noise f bar).2.2.2]
  have hx := (G.box t.toNNReal (Real.toNNReal_le_iff_le_coe.mpr ht.2) le_top).1 i |>.1
  change (if decide (i ≠ 2) then (raceMind noise f bar).reads.output _ - 1/5 else -1) = _
  rw [race_output]
  simp only [Real.coe_toNNReal _ hx, decide_eq_true_eq]
  by_cases hi : i = 2 <;> simp [hi]

include G in
theorem race_attention_offset (t : ℝ) (ht : t ∈ Icc 0 1) (i : Fin 3) :
    |mindValue ((raceExperiment hB hnull hn hf bar switched).observed.path ()
      t.toNNReal ω) i 1 () - (if i = 1 then 1 else 0)| ≤ raceEv := by
  have hh := race_value G t.toNNReal (Real.toNNReal_le_iff_le_coe.mpr ht.2) i 1
  fin_cases i <;> simpa [raceInitial, mindValue] using hh

include G in
theorem race_output_offset (t : ℝ) (ht : t ∈ Icc 0 1) (i : Fin 3) :
    |(raceSmall : ℝ) *
      (mindValue ((raceExperiment hB hnull hn hf bar switched).observed.path ()
        t.toNNReal ω) i 0 () -
      mindValue ((raceExperiment hB hnull hn hf bar switched).observed.path ()
        t.toNNReal ω) i 1 ())| ≤ 6 * (raceSmall : ℝ) := by
  have hb := G.box t.toNNReal (Real.toNNReal_le_iff_le_coe.mpr ht.2) le_top
  have h0 := race_box_value race_initial_value hb i 0 ()
  have h1 := race_box_value race_initial_value hb i 1 ()
  rw [abs_mul, abs_of_nonneg (by norm_num [raceSmall] : (0 : ℝ) ≤ (raceSmall : ℝ))]
  have hh := (abs_sub _ _).trans (add_le_add h0 h1)
  nlinarith [show (0 : ℝ) ≤ (raceSmall : ℝ) by norm_num [raceSmall]]

theorem race_pulse_before {t s : ℝ} (hs : 0 ≤ s) (hst : s < t)
    (hfirst : (t.toNNReal : WithTop ℝ≥0) ≤
      firstQualification (raceExperiment hB hnull hn hf bar switched).observed () true ω) :
    G.realization.path.pulse s = 0 := by
  rw [race_path_pulse G]
  apply rawMode_zero_before_first _ () ω rfl (fun _ ↦ rfl)
  apply (WithTop.coe_lt_coe.mpr ?_).trans_le hfirst
  apply NNReal.coe_lt_coe.mp
  rw [Real.coe_toNNReal _ hs, Real.coe_toNNReal _ (hs.trans hst.le)]
  exact hst

include G in
theorem race_before_focus (t : ℝ) (ht : t ∈ Icc 0 1)
    (hfirst : (t.toNNReal : WithTop ℝ≥0) ≤
      firstQualification (raceExperiment hB hnull hn hf bar switched).observed () true ω)
    (i : Fin 3) :
    |mindActivity ((raceExperiment hB hnull hn hf bar switched).observed.path ()
      t.toNNReal ω) i -
        twoStage 1 (raceTargets i) (if switched then raceSwitchedTargets i else raceTargets i)
          (1/100) t| ≤ raceError f switched := by
  apply race_activity_twoStage G (by norm_num) ht i
  · intro s hs
    rw [race_pulse_before G hs.1.le (hs.2.trans_le (min_le_left _ _)) hfirst]
    simp only [Pi.zero_apply, mul_zero, add_zero]
    have hδ : ¬ (1/100 : ℝ) < (s.toNNReal : ℝ) := by
      rw [Real.coe_toNNReal _ hs.1.le]
      exact not_lt_of_ge (hs.2.trans_le (min_le_right _ _)).le
    simpa only [raceInput, hδ, and_false, ite_false] using race_targets i
  · intro s hs
    have hs0 : 0 ≤ s := (le_min ht.1 (by norm_num)).trans hs.1.le
    rw [race_pulse_before G hs0 hs.2 hfirst]
    simp only [Pi.zero_apply, mul_zero, add_zero]
    have hδ : (1/100 : ℝ) < (s.toNNReal : ℝ) := by
      rw [Real.coe_toNNReal _ hs0]
      rcases le_total t (1/100 : ℝ) with h | h
      · rw [min_eq_left h] at hs
        linarith [hs.1,hs.2]
      · simpa only [min_eq_right h] using hs.1
    cases switched <;>
      simpa only [raceInput, Bool.false_eq_true, false_and, ite_false,
        hδ, true_and, ite_true] using (by
          first | exact race_targets i | exact race_switched_targets i)

end
end MindFormal.A630TwoRaces
