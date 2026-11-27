import MindFormal.Example.A630TwoRaces.RouteTargets
import MindFormal.Tools.A630TwoRaces.Depth
import MindFormal.Tools.A617Judgment.EpisodeCalendarConvolution
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A630TwoRaces
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld CountableContinuationRepair
  CountableScopeRepair
open scoped NNReal
attribute [local instance] Classical.decEq Classical.propDecidable

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  [ℱ.IsRightContinuous] {B : RaceCoord → ℝ≥0 → Ω → ℝ}
  {hB : BrownianFiltration μ ℱ B}
  {hnull : ∀ s : Set Ω, μ s = 0 → MeasurableSet[ℱ 0] s}
  {noise : ℝ} {hn : 0 < noise} {ω : Ω}
  (G : CertifiedPath (raceRouteParameters hB hnull hn) ω)

include G in
theorem raceRoute_focus :
    (firstSearch (raceRouteExperiment hB hnull hn).observed
      (1 / 100) ω () true rfl).event = some (0,1) := by
  have hg (i : Fin 3) := FiniteData.focus_guard G 0 (by norm_num) i
  have hs : (raceRouteExperiment hB hnull hn).observed.path () 0 ω =
      raceRouteInitial.val := G.stream
  have hm : (raceRouteExperiment hB hnull hn).observed.member () = raceRouteMind noise := rfl
  simp only [Real.toNNReal_zero, hs, hm] at hg
  apply RetellingSeparation.event_at_release _ rfl (by norm_num) 1
  · rw [hg 1]
    norm_num [raceRouteMind, raceMind, A595Carried.Source.withGain, withRaceDrive,
      RationalMind.toInstance, raceData, raceRouteInitial, raceInitial,
      physicalReadState, readAtValue, mindActivity, mindValue,
      A595Carried.Nonidentification.data,RationalMind.readMap,linearRead_apply,Fin.sum_univ_two]
  · intro j hj hq
    rw [hg j] at hq
    fin_cases j <;> norm_num [raceRouteMind, raceMind, A595Carried.Source.withGain,
      withRaceDrive, RationalMind.toInstance, raceData, raceRouteInitial, raceInitial,
      physicalReadState, readAtValue, mindActivity, mindValue,
      A595Carried.Nonidentification.data,RationalMind.readMap,
      linearRead_apply,Fin.sum_univ_two] at hq
    all_goals norm_num at hj

include G in
theorem raceRoute_pulse {t : ℝ} (ht : t ∈ Icc 0 (1 / 100 : ℝ)) :
    G.realization.path.pulse t = fun i ↦ if i = 1 then 1 else 0 := by
  rw [G.realization.mode]
  apply rawMode_first_pulse _ () (1 / 100) ω rfl (fun _ ↦ rfl)
    (raceRoute_focus G) (Real.toNNReal_le_iff_le_coe.mpr ht.2)
  · exact t.toNNReal.coe_nonneg
  · have hp : ((raceRouteExperiment hB hnull hn).observed.member ()).pause true = 1 := by
      rw [show (raceRouteExperiment hB hnull hn).observed.member () = raceRouteMind noise from rfl]
      norm_num [raceRouteMind,raceMind,A595Carried.Source.withGain,withRaceDrive,
        RationalMind.toInstance,raceData]
    rw [hp,Real.coe_toNNReal _ ht.1]
    linarith [ht.2]

include G in
theorem raceRoute_actual_targets {t : ℝ} (ht : t ∈ Icc 0 (1 / 100 : ℝ)) :
    G.realization.path.target 0 t = 0 ∧ 3 / 5 ≤ G.realization.path.target 1 t := by
  have hh := raceRoute_targets noise (G.box_real (t := 1 / 100) le_rfl le_top ht)
  unfold SharpPath.target
  rw [G.realization.data,G.realization.input,raceRoute_pulse G ht]
  rw [show (raceRouteExperiment hB hnull hn).observed.member () =
      raceRouteMind noise from rfl,
    show (raceRouteMind noise).drift.activity.σ = 1 from (race_activity noise 100 (9 / 10)).2.1,
    show (raceRouteMind noise).drift.activity.g = 1 / 10 from
      (race_activity noise 100 (9 / 10)).2.2,
    (raceRoutePrepared hn).input_eq hB hnull]
  exact hh

include G in
theorem raceRoute_activity {t : ℝ} (ht : t ∈ Icc 0 (1 / 100 : ℝ)) :
    mindActivity ((raceRouteExperiment hB hnull hn).observed.path () t.toNNReal ω) 0 ≤
        2 / 1000000 ∧
      (3 / 5) * (1 - Real.exp (-t)) - 2 / 1000000 ≤
        mindActivity ((raceRouteExperiment hB hnull hn).observed.path () t.toNNReal ω) 1 := by
  have ha (i) := G.realization.path.activity_near_targetConv i
    (fun s hs ↦ G.noise _ s.toNNReal
      (Real.toNNReal_le_iff_le_coe.mpr (hs.2.trans ht.2)) le_top) t ⟨ht.1,le_rfl⟩
  have hd : G.realization.path.data.activity.ν = 1 := by
    rw [G.realization.data,show (raceRouteExperiment hB hnull hn).observed.member () =
      raceRouteMind noise from rfl]
    exact (race_activity noise 100 (9 / 10)).1
  have hz (i) : mindActivity (G.realization.path.state 0) i = 0 := by
    rw [G.realization.state,Real.toNNReal_zero,show
      (raceRouteExperiment hB hnull hn).observed.path () 0 ω = raceRouteInitial.val from G.stream]
    rfl
  have hh (i) : |mindActivity ((raceRouteExperiment hB hnull hn).observed.path ()
      t.toNNReal ω) i - expConv 1 0 (G.realization.path.target i) t| ≤ 2 / 1000000 := by
    have h := ha i
    unfold SharpPath.targetConv at h
    rw [hd,hz,G.realization.state] at h
    change _ ≤ 2 * (1 / 1000000 : ℝ) at h
    linarith
  have hi (i) := G.realization.path.target_integrable i ht.1
  have he0 : expConv 1 0 (G.realization.path.target 0) t = 0 := by
    have he : expConv 1 0 (G.realization.path.target 0) t =
        expConv 1 0 (fun _ ↦ 0) t := A617Judgment.Episodes.expConv_congr_on 1 0 ht.1 (fun s hs ↦
          (raceRoute_actual_targets G ⟨hs.1,hs.2.trans ht.2⟩).1)
    rw [he,expConv_constant (by norm_num : (0 : ℝ) < 1),zero_mul]
  have he1 : (3 / 5) * (1 - Real.exp (-t)) ≤
      expConv 1 0 (G.realization.path.target 1) t := by
    have h := expConv_mono (by norm_num : (0 : ℝ) < 1) ht.1 (le_refl (0 : ℝ))
      (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ ↦ (3 / 5 : ℝ)) volume 0 t)
      (hi 1) (fun s hs ↦ (raceRoute_actual_targets G ⟨hs.1,hs.2.trans ht.2⟩).2)
    simpa [expConv_constant (by norm_num : (0 : ℝ) < 1),depthKernel,expSeries] using h
  have hh0 := hh 0
  rw [he0,sub_zero] at hh0
  exact ⟨(abs_le.mp hh0).2,by linarith [(abs_le.mp (hh 1)).1]⟩

include G in
theorem raceRoute_action_guard (t : ℝ) (ht : t ∈ Icc 0 (1 / 100 : ℝ)) (i : Fin 3) :
    (raceRouteExperiment hB hnull hn).observed.nativeGuard (1 / 100) ω () false t i =
      if i = 2 then -1 else
        mindActivity ((raceRouteExperiment hB hnull hn).observed.path () t.toNNReal ω) i +
          (raceSmall : ℝ) * (mindValue ((raceRouteExperiment hB hnull hn).observed.path ()
            t.toNNReal ω) i 0 () - mindValue ((raceRouteExperiment hB hnull hn).observed.path ()
              t.toNNReal ω) i 1 ()) - 1 / 200 := by
  rw [FiniteData.action_guard G t ht i]
  have hx := (G.box t.toNNReal (Real.toNNReal_le_iff_le_coe.mpr ht.2) le_top).1 i |>.1
  change (if decide (i ≠ 2) then (raceMind noise 100 (9 / 10)).reads.output _ -
      1 / 200 else -1) = _
  rw [race_output]
  simp only [Real.coe_toNNReal _ hx,decide_eq_true_eq]
  by_cases hi : i = 2 <;> simp [hi]

include G in
theorem raceRoute_output_bound (t : ℝ) (ht : t ∈ Icc 0 (1 / 100 : ℝ)) (i : Fin 3) :
    |(raceSmall : ℝ) * (mindValue ((raceRouteExperiment hB hnull hn).observed.path ()
      t.toNNReal ω) i 0 () - mindValue ((raceRouteExperiment hB hnull hn).observed.path ()
        t.toNNReal ω) i 1 ())| ≤ 6 * (raceSmall : ℝ) := by
  have hb := G.box t.toNNReal (Real.toNNReal_le_iff_le_coe.mpr ht.2) le_top
  have h0 := race_box_value raceRoute_initial_value hb i 0 ()
  have h1 := race_box_value raceRoute_initial_value hb i 1 ()
  rw [abs_mul,abs_of_nonneg (by norm_num [raceSmall] : (0 : ℝ) ≤ (raceSmall : ℝ))]
  have hh := (abs_sub _ _).trans (add_le_add h0 h1)
  nlinarith [show (0 : ℝ) ≤ (raceSmall : ℝ) by norm_num [raceSmall]]

include G in
/-- The original finite-row run focuses L at zero and then acts L. The
full live box, rather than a frozen relation row, supplies its target bounds. -/
theorem raceRoute_native : ∃ T, 0 < T ∧ T ≤ 1 / 100 ∧
    (firstSearch (raceRouteExperiment hB hnull hn).observed
      (1 / 100) ω () false rfl).event = some (T,1) := by
  have he : Real.exp (-(1 / 100 : ℝ)) ≤ 100 / 101 := by
    rw [Real.exp_neg,inv_eq_one_div,div_le_iff₀ (Real.exp_pos _)]
    nlinarith [Real.add_one_le_exp (1 / 100 : ℝ)]
  apply prefix_first_window _ () false (1 / 100) ω rfl 1
    (L := 0) (U := 1 / 100) (by norm_num) (by norm_num) le_rfl
  · intro _
    rw [raceRoute_action_guard G _ (by norm_num) 1]
    norm_num only [Fin.isValue,show ¬ ((1 : Fin 3) = 2) from by decide,ite_false]
    have hx := (raceRoute_activity G (t := 1 / 100) (by norm_num)).2
    have ho := (abs_le.mp (raceRoute_output_bound G (1 / 100) (by norm_num) 1)).1
    have hs : 6 * (raceSmall : ℝ) < 1 / 100000 := by norm_num [raceSmall]
    linarith
  · intro t ht _ i
    have ht0 : t = 0 := le_antisymm ht.2 ht.1
    subst t
    rw [raceRoute_action_guard G _ (by norm_num) i,Real.toNNReal_zero,
      show (raceRouteExperiment hB hnull hn).observed.path () 0 ω =
        raceRouteInitial.val from G.stream]
    fin_cases i <;> norm_num [raceRouteInitial,raceInitial,mindActivity,mindValue,raceSmall]
  · intro t ht _ i hi
    rw [raceRoute_action_guard G t ht i]
    fin_cases i
    · norm_num only [Fin.isValue,show ¬ ((⟨0,by decide⟩ : Fin 3) = 2) from by decide,ite_false]
      have hx := (raceRoute_activity G ht).1
      have ho := (abs_le.mp (raceRoute_output_bound G t ht 0)).2
      have hs : 6 * (raceSmall : ℝ) < 1 / 100000 := by norm_num [raceSmall]
      linarith!
    · exact False.elim (hi rfl)
    · norm_num


variable (hB hnull)

theorem raceRoute_good :
    ∃ good : Set Ω, MeasurableSet good ∧ 1 - racePrice ≤ μ.real good ∧
      ∀ ω ∈ good, (firstSearch (raceRouteExperiment hB hnull
        (by norm_num [raceSmall] : (0 : ℝ) < (raceSmall : ℝ))).observed
          (1 / 100) ω () true rfl).event = some (0,1) ∧
        ∃ T, 0 < T ∧ T ≤ 1 / 100 ∧
          (firstSearch (raceRouteExperiment hB hnull
            (by norm_num [raceSmall] : (0 : ℝ) < (raceSmall : ℝ))).observed
              (1 / 100) ω () false rfl).event = some (T,1) := by
  let hn : (0 : ℝ) < (raceSmall : ℝ) := by norm_num [raceSmall]
  obtain ⟨good,hm,_,hp,hg⟩ := FiniteData.event (raceRouteNoise hB hnull hn)
  have hf : (raceRouteNoise hB hnull hn).failure =
      min 1 (36 * Real.exp (-5000)) := by
    change min 1 (0 + ∑ _k : A595Finite.Innovation 3 2 Unit,
      rowPrice (1 / 1000000) ((raceSmall : ℝ) ^ 2)) = _
    norm_num [rowPrice,raceSmall,A595Finite.Innovation,nsmul_eq_mul]
    congr 1
    ring
  refine ⟨good,hm,?_,?_⟩
  · rw [hf] at hp
    have hh := min_le_right (1 : ℝ) (36 * Real.exp (-5000))
    unfold racePrice
    linarith
  · intro ω hω
    let G := Classical.choice (hg ω hω)
    exact ⟨raceRoute_focus G,raceRoute_native G⟩

end
end MindFormal.A630TwoRaces
