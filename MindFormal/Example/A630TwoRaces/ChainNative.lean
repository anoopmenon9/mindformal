import MindFormal.Example.A630TwoRaces.ChainPrefix
import MindFormal.Example.A630TwoRaces.ChainReference
import MindFormal.Run.A630TwoRaces.Quiet
import MindFormal.Run.A630TwoRaces.Window
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A630TwoRaces
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld CountableContinuationRepair
open scoped NNReal BigOperators

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  [ℱ.IsRightContinuous] {B : RaceCoord → ℝ≥0 → Ω → ℝ}
  {hB : BrownianFiltration μ ℱ B}
  {hnull : ∀ s : Set Ω, μ s = 0 → MeasurableSet[ℱ 0] s}
  {a : ℚ} {ha : 0 < a} {haSmall : (a : ℝ) ≤ 1 / 100000000}
  {noise : ℝ} {hn : 0 < noise} {ω : Ω}
  (G : CertifiedPath (chainPrefix hB hnull a ha haSmall hn) ω)

include G in
theorem chain_no_focus :
    (firstSearch (chainExperiment hB hnull a ha hn).observed
      (1 / 100) ω () true rfl).event = none := by
  apply (native_none_iff _).mpr
  intro t ht i
  rw [FiniteData.focus_guard G t ht i]
  have hx := (G.box t.toNNReal (Real.toNNReal_le_iff_le_coe.mpr ht.2) le_top).1 i
  change 0 ≤ mindActivity _ i ∧ mindActivity _ i ≤ 1 at hx
  rw [show (chainExperiment hB hnull a ha hn).observed.member () =
    chainMind a ha noise from rfl,(chain_thresholds a ha noise).2.1]
  change min _ ((chainMind a ha noise).reads.attention _ - 11 / 10) < 0
  rw [(chain_reads a ha noise _).1]
  simp only [Real.coe_toNNReal _ hx.1]
  exact lt_of_le_of_lt (min_le_right _ _) (by linarith [hx.2])

include G in
theorem chain_mode {t : ℝ} (ht : t ∈ Icc 0 (1 / 100 : ℝ)) :
    G.realization.path.pulse t = 0 := by
  rw [G.realization.mode]
  exact rawMode_zero_of_no_first _ () (1 / 100) ω rfl (fun _ ↦ rfl)
    (chain_no_focus G) (Real.toNNReal_le_iff_le_coe.mpr ht.2)

include G in
theorem chain_trace {t : ℝ} (ht : t ∈ Icc 0 (1 / 100 : ℝ)) (i : Fin 3) :
    |mindTrace (G.realization.path.state t) i ()| ≤ 1 / 100 := by
  have hh := G.realization.path.coord_bound (.inr (.inr (.inr (i,())))) rfl
    ht.1 (K := 1) (by
      intro s hs
      have hb := G.box_real (t := 1 / 100) le_rfl le_top
        ⟨hs.1.le,hs.2.le.trans ht.2⟩
      change RaceBox chainInitial.val (G.realization.path.state s) at hb
      rw [G.realization.data]
      change |(chainMind a ha noise).rate () *
        (mindActivity (G.realization.path.state s) i -
          mindTrace (G.realization.path.state s) i ())| ≤ 1
      rw [chain_rate,one_mul]
      exact abs_le.mpr ⟨by linarith [(hb.1 i).1,(hb.2.1 i ()).2],
        by linarith [(hb.1 i).2,(hb.2.1 i ()).1]⟩)
  have hdr := G.realization.path.driver_trace t.toNNReal i ()
  change G.realization.path.driver t.toNNReal (.inr (.inr (.inr (i,())))) = 0 at hdr
  rw [hdr,abs_zero,add_zero,one_mul] at hh
  change |mindTrace (G.realization.path.state t) i () -
    mindTrace (G.realization.path.state 0) i ()| ≤ t at hh
  have hz : mindTrace (G.realization.path.state 0) i () = 0 := by
    rw [G.realization.state,Real.toNNReal_zero,
      show (chainExperiment hB hnull a ha hn).observed.path () 0 ω = chainInitial.val
        from G.stream]
    rfl
  rw [hz,sub_zero] at hh
  exact hh.trans ht.2

include G in
theorem chain_relation {t : ℝ} (ht : t ∈ Icc 0 (1 / 100 : ℝ)) (i j : Fin 3) :
    |mindRelation (G.realization.path.state t) i j - mindRelation chainInitial.val i j| ≤
      76 / 5 * (a : ℝ) / 100 + 1 / 1000000 := by
  have hh := G.relation_displacement t.toNNReal
    (Real.toNNReal_le_iff_le_coe.mpr ht.2) le_top i j
  rw [G.realization.state]
  rw [show (chainExperiment hB hnull a ha hn).observed.path () 0 ω = chainInitial.val
    from G.stream] at hh
  change _ ≤ 76 / 5 * (a : ℝ) * (t.toNNReal : ℝ) + 1 / 1000000 at hh
  rw [Real.coe_toNNReal _ ht.1] at hh
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  exact hh.trans (by nlinarith [mul_le_mul_of_nonneg_left ht.2 ha'.le])

include G in
theorem chain_target_error {t : ℝ} (ht : t ∈ Icc 0 (1 / 100 : ℝ)) (i : Fin 3) :
    |G.realization.path.target i t - chainTarget i t| ≤
      3 * ((a : ℝ) / 100 + 3 * (76 / 5 * (a : ℝ) / 100 + 1 / 1000000)) +
        6 * ‖mindActivity (G.realization.path.state t) - chainBar t‖ := by
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  have hb := G.box_real (t := 1 / 100) le_rfl le_top ht
  have hh := target_move_bound (chainMind a ha noise).drift
    (G.realization.path.state t) chainInitial.val (chainInput 0) (chainInput 0) (chainBar t)
    (D := 0) (R := (a : ℝ) / 100)
    (EW := 76 / 5 * (a : ℝ) / 100 + 1 / 1000000) (Lψ := 1) (by norm_num)
    hb.1 (chain_relation G ht)
    (fun j ↦ by
      simp only [EquationInstance.drift]
      rw [chain_drive,chain_drive,sub_self,abs_zero])
    (fun j ↦ by
      simp only [EquationInstance.drift]
      rw [chain_residue,chain_residue]
      simpa [chainInitial,mindTrace,abs_mul,abs_of_pos ha',div_eq_mul_inv] using
        mul_le_mul_of_nonneg_left (chain_trace G ht j) ha'.le)
    (fun j ↦ by
      change |max _ 0 - max _ 0| ≤ 1 * |_ - _|
      simpa only [one_mul] using abs_max_sub_max_le_abs
        (corridorRaw (chainMind a ha noise).drift (chainInput 0) 0
          (G.realization.path.state t) j)
        (corridorRaw (chainMind a ha noise).drift (chainInput 0) 0
          (heldState chainInitial.val (chainBar t)) j) 0) i
  rw [← chain_bar_target a ha noise ht i]
  unfold SharpPath.target
  rw [chain_mode G ht,G.realization.data,G.realization.input,
    show (chainExperiment hB hnull a ha hn).observed.member () =
      chainMind a ha noise from rfl,
    (chainPrepared a ha hn).input_eq hB hnull]
  change |normalizedTarget _ _ (assembledInputs _ (chainInput 0) 0 _) i - _| ≤ _
  have hσ : (chainMind a ha noise).drift.activity.σ = 1 :=
    (chain_activity a ha noise).2.1
  norm_num [hσ,chainInitial,mindRelation,Fin.sum_univ_succ] at hh
  unfold frozenTarget
  rw [hσ]
  exact hh

include G in
/-- E4 with D=0, L_R=a, all nine II entries and D4's moving trace.
The physical activity regulator is retained by signed_path_estimate. -/
theorem chain_activity_error {t : ℝ} (ht : t ∈ Icc 0 (1 / 100 : ℝ)) (i : Fin 3) :
    |mindActivity (G.realization.path.state t) i - chainBar t i| < 1 / 8000 := by
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  have hd : G.realization.path.data.activity.ν = 1 := by
    rw [G.realization.data]
    exact (chain_activity a ha noise).1
  have hz (j) : mindActivity (G.realization.path.state 0) j = 0 := by
    rw [G.realization.state,Real.toNNReal_zero,
      show (chainExperiment hB hnull a ha hn).observed.path () 0 ω = chainInitial.val
        from G.stream]
    rfl
  have hp (s : ℝ) (j : Fin 3) :
      directPulse G.realization.path G.realization.path.target j s = 0 := by
    simp [directPulse,expConv]
  have hh := signed_path_estimate G.realization.path
    (H := 1 / 100) (b := 1 / 1000000)
    (Q := 3 * ((a : ℝ) / 100 + 3 * (76 / 5 * (a : ℝ) / 100 + 1 / 1000000)))
    (W := 6) (P := 0) (by norm_num) (by norm_num) (by positivity)
    (by norm_num) (by norm_num) G.realization.path.target chainTarget chainBar
    (fun j ↦ G.realization.path.target_integrable j (by norm_num))
    chain_target_integrable
    (fun s hs j ↦ by rw [hd,hz]; exact chain_bar_formula hs j)
    (fun s hs j ↦ G.noise _ s.toNNReal
      (Real.toNNReal_le_iff_le_coe.mpr hs.2) le_top)
    (fun s _ j ↦ by rw [hp,abs_zero])
    (fun s hs j ↦ chain_target_error G hs j) t ht i
  rw [hp,sub_zero,hd] at hh
  norm_num only [mul_zero,add_zero,one_mul] at hh
  have he : Real.exp (6 * (1 / 100 : ℝ)) < 3 :=
    (Real.exp_le_exp.mpr (by norm_num : (6 : ℝ) * (1 / 100) ≤ 1)).trans_lt
      Real.exp_one_lt_three
  have hc : 0 ≤ 2 * (1 / 1000000 : ℝ) +
      3 * ((a : ℝ) / 100 + 3 * (76 / 5 * (a : ℝ) / 100 + 1 / 1000000)) := by positivity
  have hu := mul_le_mul_of_nonneg_left he.le hc
  apply lt_of_le_of_lt hh
  nlinarith [hu,haSmall]

include G in
theorem chain_action_guard (t : ℝ) (ht : t ∈ Icc 0 (1 / 100 : ℝ)) (i : Fin 3) :
    (chainExperiment hB hnull a ha hn).observed.nativeGuard (1 / 100) ω () false t i =
      if i = 2 then -1 else
        mindActivity (G.realization.path.state t) i - 1 / 4000 := by
  rw [FiniteData.action_guard G t ht i]
  have hx := (G.box t.toNNReal (Real.toNNReal_le_iff_le_coe.mpr ht.2) le_top).1 i
  rw [show (chainExperiment hB hnull a ha hn).observed.member () =
    chainMind a ha noise from rfl,(chain_thresholds a ha noise).2.2.1,
    (chain_thresholds a ha noise).2.2.2]
  change (if decide (i ≠ 2) then (chainMind a ha noise).reads.output _ - 1 / 4000
    else -1) = _
  rw [(chain_reads a ha noise _).2]
  simp only [Real.coe_toNNReal _ hx.1,G.realization.state]
  by_cases hi : i = 2 <;> simp [hi]

include G in
theorem chain_native : ∃ T, 0 < T ∧ T ≤ 1 / 100 ∧
    (firstSearch (chainExperiment hB hnull a ha hn).observed
      (1 / 100) ω () false rfl).event = some (T,0) := by
  apply prefix_first_window _ () false (1 / 100) ω rfl 0
    (L := 0) (U := 1 / 100) (by norm_num) (by norm_num) le_rfl
  · intro _
    rw [chain_action_guard G _ (by norm_num) 0]
    norm_num only [Fin.isValue,show ¬ ((0 : Fin 3) = 2) from by decide,ite_false]
    have hh := (abs_lt.mp (chain_activity_error G (t := 1 / 100) (by norm_num) 0)).1
    linarith [chain_deadline]
  · intro t ht _ j
    have ht0 : t = 0 := le_antisymm ht.2 ht.1
    subst t
    rw [chain_action_guard G _ (by norm_num) j,G.realization.state,Real.toNNReal_zero,
      show (chainExperiment hB hnull a ha hn).observed.path () 0 ω = chainInitial.val
        from G.stream]
    fin_cases j <;> norm_num [chainInitial,mindActivity]
  · intro t ht _ j hj
    rw [chain_action_guard G t ht j]
    fin_cases j
    · exact False.elim (hj rfl)
    · norm_num only [Fin.isValue,show ¬ ((⟨1,by decide⟩ : Fin 3) = 2) from by decide,ite_false]
      have hh := (abs_lt.mp (chain_activity_error G ht 1)).2
      have hz : chainBar t 1 = 0 := by simp [chainBar]
      rw [hz,sub_zero] at hh
      linarith!
    · norm_num

end
end MindFormal.A630TwoRaces
