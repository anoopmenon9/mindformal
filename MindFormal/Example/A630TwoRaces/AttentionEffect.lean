import MindFormal.Example.A630TwoRaces.StreamObstruction
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A630TwoRaces
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld
open scoped NNReal
attribute [local instance] Classical.decEq Classical.propDecidable

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  [ℱ.IsRightContinuous] {B : RaceCoord → ℝ≥0 → Ω → ℝ}
  (hB : BrownianFiltration μ ℱ B)
  (hnull : ∀ s : Set Ω, μ s = 0 → MeasurableSet[ℱ 0] s)

abbrev raceSuppressed := raceExperiment hB hnull
  (by norm_num [raceSmall] : (0 : ℝ) < (raceSmall : ℝ))
  (by norm_num : (0 : ℝ) < 100) 2 false

def raceUtility (s : MindState (Fin 3) 2 Unit Unit) (i : Fin 3) : ℝ :=
  mindValue s i 0 () - mindValue s i 1 ()

/-- Only the native attention bar is raised in the second experiment.
The primitive receipt, initial state, activity and all writer data,
action read, original noises and action bar remain exactly the same. -/
theorem race_attention_effect :
    ∃ good : Set Ω, MeasurableSet good ∧ 1 - 2 * racePrice ≤ μ.real good ∧
      0 < μ.real good ∧ ∀ ω ∈ good, ∃ F T Q,
      0 < F ∧ F < T ∧ T ≤ 1 ∧ 0 < Q ∧ Q ≤ 1 ∧
      (firstSearch (raceOriginal hB hnull false).observed 1 ω () true rfl).event =
        some (F, 1) ∧
      (firstSearch (raceOriginal hB hnull false).observed 1 ω () false rfl).event =
        some (T, 1) ∧
      (firstSearch (raceSuppressed hB hnull).observed 1 ω () false rfl).event =
        some (Q, 0) ∧
      (1 : WithTop ℝ≥0) < firstQualification (raceSuppressed hB hnull).observed () true ω ∧
      raceUtility ((raceOriginal hB hnull false).observed.path () T.toNNReal ω) 1 <
        raceUtility ((raceSuppressed hB hnull).observed.path () Q.toNNReal ω) 0 := by
  obtain ⟨g0,hm0,hp0,hg0⟩ := race_good hB hnull
    (by norm_num : (0 : ℝ) < 100) (by norm_num) (21 / 20) false
  obtain ⟨g1,hm1,hp1,hg1⟩ := race_good hB hnull
    (by norm_num : (0 : ℝ) < 100) (by norm_num) 2 false
  have hp : 1 - 2 * racePrice ≤ μ.real (g0 ∩ g1) := by
    have hh := measureReal_union_add_inter (μ := μ) (s := g0) hm1
    have hu : μ.real (g0 ∪ g1) ≤ 1 := by
      simp
    linarith
  refine ⟨g0 ∩ g1,hm0.inter hm1,hp,by linarith [racePrice_small],?_⟩
  intro ω hω
  let G0 := Classical.choice (hg0 ω hω.1)
  let G1 := Classical.choice (hg1 ω hω.2)
  obtain ⟨F,T,hFL,hFU,hTL,hTU,hfocus,hact⟩ := race_strong_native G0
  obtain ⟨quiet,Q,hQ,hQU,hquiet⟩ := race_high_bar_native G1
  have hF : 0 < F := (Real.log_pos (by norm_num : (1 : ℝ) < 20 / 17)).trans hFL
  have hT : T ≤ 1 := hTU.trans
    (log_le_one_of_le_nine_fourths (by norm_num) (by norm_num))
  have hQ1 : Q ≤ 1 := hQU.trans
    (log_le_one_of_le_nine_fourths (by norm_num) le_rfl)
  refine ⟨F,T,Q,hF,hFU.trans_lt hTL,hT,hQ,hQ1,hfocus,hact,hquiet,quiet,?_⟩
  have hL0 := abs_le.mp (race_value G0 T.toNNReal
    (Real.toNNReal_le_iff_le_coe.mpr hT) 1 0)
  have hL1 := abs_le.mp (race_value G0 T.toNNReal
    (Real.toNNReal_le_iff_le_coe.mpr hT) 1 1)
  have hH0 := abs_le.mp (race_value G1 Q.toNNReal
    (Real.toNNReal_le_iff_le_coe.mpr hQ1) 0 0)
  have hH1 := abs_le.mp (race_value G1 Q.toNNReal
    (Real.toNNReal_le_iff_le_coe.mpr hQ1) 0 1)
  rw [show mindValue raceInitial.val 1 0 () = 0 by norm_num [raceInitial,mindValue]] at hL0
  rw [show mindValue raceInitial.val 1 1 () = 1 by norm_num [raceInitial,mindValue]] at hL1
  rw [show mindValue raceInitial.val 0 0 () = 2 by norm_num [raceInitial,mindValue]] at hH0
  rw [show mindValue raceInitial.val 0 1 () = 0 by norm_num [raceInitial,mindValue]] at hH1
  have hEv : raceEv < 1 / 10 := by norm_num [raceEv,raceSmall]
  unfold raceUtility
  linarith!

theorem race_weak_target_reversal {noise : ℝ} {hn : 0 < noise} {ω : Ω}
    (G : RacePath hB hnull hn (by norm_num : (0 : ℝ) < 10) (by norm_num)
      (1 + 297 / 1990) false ω)
    {F : ℝ} (hF : 0 < F)
    (hit : (firstSearch (raceExperiment hB hnull hn (by norm_num : (0 : ℝ) < 10)
      (1 + 297 / 1990) false).observed 1 ω () true rfl).event = some (F, 1))
    {s : ℝ} (hs : s ∈ Icc F 1) :
    G.realization.path.target 0 s < G.realization.path.target 1 s := by
  have hh (i : Fin 3) := race_target_error G s ⟨hF.le.trans hs.1,hs.2⟩ i
  have hm := race_pulse_after G hF hit hs
  simp only [hm,raceInput,Bool.false_eq_true,false_and,ite_false] at hh
  simp only [race_weak_targets] at hh
  have h0 := (abs_le.mp (hh 0)).2
  have h1 := (abs_le.mp (hh 1)).1
  norm_num [raceWeakTargets,raceQ,raceEW,raceWriterBudget,raceInputCap,raceSmall] at h0 h1
  linarith

end
end MindFormal.A630TwoRaces
