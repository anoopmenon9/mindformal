import MindFormal.Chapters.Ch11.A733ReadRepairs.CueSetup
import MindFormal.Chapters.Ch11.A728ReadRepairs.PageTrack
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

/-! The tracking of `A728ReadRepairs.PageTrack` with the heard conclusion's unit
input to reply 0: every reply's complete target within `3/20000` of the
reference read from that input and the life links. -/
namespace MindFormal.A733ReadRepairs
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld CountableContinuationRepair
  CountableScopeRepair A630TwoRaces A728ReadRepairs
open scoped NNReal ENNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

/-- The reference transformed inputs: the heard conclusion plus the life links. -/
def cueRef (w₀ w₁ s : ℝ) : Fin 3 → ℝ := ![max (1 + w₀ * pageY s) 0, max (w₁ * pageY s) 0, 0]

/-- The reference complete target of content `k`. -/
def cueRefTarget (w₀ w₁ s : ℝ) (k : Fin 3) : ℝ := normalizedTarget 1 (1 / 10) (cueRef w₀ w₁ s) k

def cueEW : ℝ := cueWriterBudget + 1 / 1000000

theorem cueEW_small : cueEW < 2 / 1000000 := by
  have := cueWriterBudget_small; unfold cueEW; linarith

theorem cueEW_nonneg : 0 ≤ cueEW := by
  have := cueWriterBudget_nonneg; unfold cueEW; positivity

theorem cue_inputs (noise : ℝ) (s : MindState (Fin 3) 2 Unit Unit) (j : Fin 3) :
    assembledInputs (raceMind noise pageF pageBar).drift cueU 0 s j =
      max (raceDrive raceSmall pageF (cueU j) 0 (mindValue s j) +
        (raceSmall : ℝ) * mindTrace s j () + ∑ k, mindRelation s j k * mindActivity s k) 0 := by
  unfold assembledInputs rawInput
  change (raceMind noise pageF pageBar).transform.ψ
      ((raceMind noise pageF pageBar).drive (cueU j) 0 (mindValue s j) +
        (raceMind noise pageF pageBar).residue (mindTrace s j) +
          ∑ k, mindRelation s j k * mindActivity s k) = _
  rw [race_residue]
  rfl

theorem cue_drive_error (v : RaceValues) (j : Fin 3) :
    |raceDrive raceSmall pageF (cueU j) 0 v - cueU j| ≤ 2 * (raceSmall : ℝ) := by
  have hv := magnitudeSum_bounds v
  have he : raceDrive raceSmall pageF (cueU j) 0 v - cueU j =
      cueU j * ((raceSmall : ℝ) * magnitudeSum v) := by unfold raceDrive; ring
  have hu : 0 ≤ cueU j ∧ cueU j ≤ 1 := by fin_cases j <;> simp [cueU]
  rw [he, abs_mul, abs_of_nonneg hu.1, abs_of_nonneg (mul_nonneg (by norm_num [raceSmall]) hv.1)]
  have h1 : (raceSmall : ℝ) * magnitudeSum v ≤ 2 * (raceSmall : ℝ) := by
    nlinarith [show (0 : ℝ) ≤ (raceSmall : ℝ) by norm_num [raceSmall]]
  calc _ ≤ 1 * ((raceSmall : ℝ) * magnitudeSum v) :=
        mul_le_mul_of_nonneg_right hu.2 (mul_nonneg (by norm_num [raceSmall]) hv.1)
    _ ≤ _ := by linarith

theorem cue_drive_item (v : RaceValues) : raceDrive raceSmall pageF (cueU 2) 0 v = 0 :=
  raceDrive_rest v

/-- The mind's first answer in the reply window is `k`. -/
def cueAnswer {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℝ≥0 mΩ} [ℱ.IsRightContinuous] {B : RaceCoord → ℝ≥0 → Ω → ℝ}
    (hB : BrownianFiltration μ ℱ B) (hnull : ∀ s : Set Ω, μ s = 0 → MeasurableSet[ℱ 0] s)
    {noise : ℝ} (hn : 0 < noise) (w₀ w₁ : ℝ) (k : Fin 3) : Set Ω :=
  {ω | ∃ t, (firstSearch (cueExperiment hB hnull hn w₀ w₁).observed 1 ω () false rfl).event =
    some (t, k)}

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  [ℱ.IsRightContinuous] {B : RaceCoord → ℝ≥0 → Ω → ℝ}
  {hB : BrownianFiltration μ ℱ B}
  {hnull : ∀ s : Set Ω, μ s = 0 → MeasurableSet[ℱ 0] s}
  {noise : ℝ} {hn : 0 < noise} {w₀ w₁ : ℝ} {h₀ : |w₀| ≤ 16} {h₁ : |w₁| ≤ 16} {ω : Ω}
  (G : CuePath hB hnull hn h₀ h₁ ω)

include G in
theorem cue_start : (cueExperiment hB hnull hn w₀ w₁).observed.path () 0 ω =
    (pageStart w₀ w₁).val := G.stream

include G in
theorem cue_box (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
    InCorridorBox (pageStart w₀ w₁).val 1 1 1 1 (G.realization.path.state s) :=
  G.box_real (t := 1) le_rfl le_top hs

include G in
theorem cue_relation (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) (i j : Fin 3) :
    |mindRelation (G.realization.path.state s) i j - mindRelation (pageStart w₀ w₁).val i j| ≤
      cueEW := by
  rw [G.realization.state]
  have hh := G.relation_displacement s.toNNReal (Real.toNNReal_le_iff_le_coe.mpr hs.2)
    le_top i j
  rw [cue_start G] at hh
  refine hh.trans (add_le_add (mul_le_of_le_one_right cueWriterBudget_nonneg ?_) le_rfl)
  rw [Real.coe_toNNReal _ hs.1]
  exact hs.2

include G in
theorem cue_value_small (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) (i : Fin 3) (b : Fin 2) :
    |mindValue (G.realization.path.state s) i b ()| ≤ 1 := by
  have h := (cue_box G s hs).2.2.2 i b ()
  rwa [pageStart_value, sub_zero] at h

include G in
theorem cue_focus_guard (t : ℝ) (ht : t ∈ Icc 0 1) (i : Fin 3) :
    (cueExperiment hB hnull hn w₀ w₁).observed.nativeGuard 1 ω () true t i =
      min (mindActivity ((cueExperiment hB hnull hn w₀ w₁).observed.path ()
        t.toNNReal ω) i - 1/100)
        (mindActivity ((cueExperiment hB hnull hn w₀ w₁).observed.path () t.toNNReal ω) i +
          mindValue ((cueExperiment hB hnull hn w₀ w₁).observed.path ()
            t.toNNReal ω) i 1 () - pageBar) := by
  rw [FiniteData.focus_guard G t ht i, cueExperiment_member]
  rw [(race_reads noise pageF pageBar).1, (race_reads noise pageF pageBar).2.1]
  have hx := (G.box t.toNNReal (Real.toNNReal_le_iff_le_coe.mpr ht.2) le_top).1 i |>.1
  change min _ ((raceMind noise pageF pageBar).reads.attention _ - pageBar) = _
  rw [race_attention]
  simp only [Real.coe_toNNReal _ hx]

include G in
theorem cue_action_guard (t : ℝ) (ht : t ∈ Icc 0 1) (i : Fin 3) :
    (cueExperiment hB hnull hn w₀ w₁).observed.nativeGuard 1 ω () false t i =
      if i = 2 then -1 else
        mindActivity ((cueExperiment hB hnull hn w₀ w₁).observed.path ()
          t.toNNReal ω) i + (raceSmall : ℝ) *
            (mindValue ((cueExperiment hB hnull hn w₀ w₁).observed.path ()
              t.toNNReal ω) i 0 () -
            mindValue ((cueExperiment hB hnull hn w₀ w₁).observed.path ()
              t.toNNReal ω) i 1 ()) - 1/5 := by
  rw [FiniteData.action_guard G t ht i, cueExperiment_member]
  rw [(race_reads noise pageF pageBar).2.2.1, (race_reads noise pageF pageBar).2.2.2]
  have hx := (G.box t.toNNReal (Real.toNNReal_le_iff_le_coe.mpr ht.2) le_top).1 i |>.1
  change (if decide (i ≠ 2) then (raceMind noise pageF pageBar).reads.output _ - 1/5
    else -1) = _
  rw [race_output]
  simp only [Real.coe_toNNReal _ hx, decide_eq_true_eq]
  by_cases hi : i = 2 <;> simp [hi]

include G in
/-- The attention bar is out of reach on the box: no native focus occurs
in the reply window. -/
theorem cue_no_focus :
    (1 : WithTop ℝ≥0) <
      firstQualification (cueExperiment hB hnull hn w₀ w₁).observed () true ω := by
  by_contra hn'
  have hle := (firstQualification_native_le _ () true 1 ω rfl le_rfl).mp
    (le_of_not_gt hn')
  let S := firstSearch (cueExperiment hB hnull hn w₀ w₁).observed 1 ω () true rfl
  cases hit : S.event with
  | none =>
    change firstTime S ≤ _ at hle
    simp only [firstTime, hit, WithTop.top_le_iff, WithTop.coe_ne_top] at hle
  | some p =>
    have ha := S.attained p.1 p.2 hit
    have ht : p.1 ∈ Icc (0 : ℝ) 1 := ⟨ha.1, ha.2.1⟩
    have hg := ha.2.2
    rw [cue_focus_guard G p.1 ht p.2, le_min_iff] at hg
    have hx := ((cue_box G p.1 ht).1 p.2).2
    have hv := cue_value_small G p.1 ht p.2 1
    rw [G.realization.state] at hx hv
    have hv' := (abs_le.mp hv).2
    have hg2 := hg.2
    norm_num [pageBar] at hg2
    linarith

include G in
theorem cue_pulse (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : G.realization.path.pulse s = 0 := by
  rw [G.realization.mode]
  apply rawMode_zero_before_first _ () ω rfl (fun _ ↦ rfl)
  refine lt_of_le_of_lt ?_ (cue_no_focus G)
  exact_mod_cast Real.toNNReal_le_iff_le_coe.mpr (by simpa using hs.2)

include G in
theorem cue_input (s : ℝ) : G.realization.path.input s = cueU := by
  rw [G.realization.input]
  rfl

include G in
theorem cue_target (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) (k : Fin 3) :
    G.realization.path.target k s = normalizedTarget 1 (1 / 10)
      (fun j ↦ max (raceDrive raceSmall pageF (cueU j) 0
        (mindValue (G.realization.path.state s) j) +
        (raceSmall : ℝ) * mindTrace (G.realization.path.state s) j () +
        ∑ l, mindRelation (G.realization.path.state s) j l *
          mindActivity (G.realization.path.state s) l) 0) k := by
  have hdata := G.realization.data
  change G.realization.path.data = (raceMind noise pageF pageBar).drift at hdata
  unfold SharpPath.target
  rw [hdata, cue_input G, cue_pulse G s hs]
  rw [show (raceMind noise pageF pageBar).drift.activity.σ = 1 from
      (race_activity noise pageF pageBar).2.1,
    show (raceMind noise pageF pageBar).drift.activity.g = 1 / 10 from
      (race_activity noise pageF pageBar).2.2]
  congr 1
  funext j
  exact cue_inputs noise _ j

include G in
/-- Row `j`'s complete raw input is its life link from the item times the
item's activity, up to the residue and every other moving link. -/
theorem cue_row (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) (j : Fin 3) :
    |(raceSmall : ℝ) * mindTrace (G.realization.path.state s) j () +
        ∑ l, mindRelation (G.realization.path.state s) j l *
          mindActivity (G.realization.path.state s) l -
      mindRelation (pageStart w₀ w₁).val j 2 * mindActivity (G.realization.path.state s) 2| ≤
      (raceSmall : ℝ) + 3 * cueEW := by
  have hb := cue_box G s hs
  set st := G.realization.path.state s
  have hx (l : Fin 3) := hb.1 l
  have hr := hb.2.1 j ()
  have hw (l : Fin 3) := cue_relation G s hs j l
  have hc0 : mindRelation (pageStart w₀ w₁).val j 0 = 0 := by
    rw [pageStart_relation]; fin_cases j <;> simp
  have hc1 : mindRelation (pageStart w₀ w₁).val j 1 = 0 := by
    rw [pageStart_relation]; fin_cases j <;> simp
  have hw0 := hw 0
  rw [hc0, sub_zero] at hw0
  have hw1 := hw 1
  rw [hc1, sub_zero] at hw1
  have hw2 := hw 2
  rw [Fin.sum_univ_three]
  have e : (raceSmall : ℝ) * mindTrace st j () +
      (mindRelation st j 0 * mindActivity st 0 + mindRelation st j 1 * mindActivity st 1 +
        mindRelation st j 2 * mindActivity st 2) -
      mindRelation (pageStart w₀ w₁).val j 2 * mindActivity st 2 =
      (raceSmall : ℝ) * mindTrace st j () + mindRelation st j 0 * mindActivity st 0 +
        mindRelation st j 1 * mindActivity st 1 +
        (mindRelation st j 2 - mindRelation (pageStart w₀ w₁).val j 2) * mindActivity st 2 := by
    ring
  rw [e]
  have hs0 : (0 : ℝ) ≤ (raceSmall : ℝ) := by norm_num [raceSmall]
  have t1 : |(raceSmall : ℝ) * mindTrace st j ()| ≤ (raceSmall : ℝ) := by
    rw [abs_mul, abs_of_nonneg hs0, abs_of_nonneg hr.1]
    exact mul_le_of_le_one_right hs0 hr.2
  have t2 (l : Fin 3) (c : ℝ) (hc : |c| ≤ cueEW) : |c * mindActivity st l| ≤ cueEW := by
    rw [abs_mul, abs_of_nonneg (hx l).1]
    exact (mul_le_mul_of_nonneg_right hc (hx l).1).trans
      (mul_le_of_le_one_right cueEW_nonneg (hx l).2)
  have a1 := abs_add_le ((raceSmall : ℝ) * mindTrace st j () +
    mindRelation st j 0 * mindActivity st 0 + mindRelation st j 1 * mindActivity st 1)
    ((mindRelation st j 2 - mindRelation (pageStart w₀ w₁).val j 2) * mindActivity st 2)
  have a2 := abs_add_le ((raceSmall : ℝ) * mindTrace st j () +
    mindRelation st j 0 * mindActivity st 0) (mindRelation st j 1 * mindActivity st 1)
  have a3 := abs_add_le ((raceSmall : ℝ) * mindTrace st j ())
    (mindRelation st j 0 * mindActivity st 0)
  linarith [t2 0 _ hw0, t2 1 _ hw1, t2 2 _ hw2]

include G in
/-- The heard item has zero complete target throughout the window. -/
theorem cue_item_target (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
    G.realization.path.target 2 s = 0 := by
  rw [cue_target G s hs]
  have hrow := cue_row G s hs 2
  have hc : mindRelation (pageStart w₀ w₁).val 2 2 = 0 := by rw [pageStart_relation]; simp
  rw [hc, zero_mul, sub_zero] at hrow
  set J := fun j ↦ max (raceDrive raceSmall pageF (cueU j) 0
      (mindValue (G.realization.path.state s) j) +
      (raceSmall : ℝ) * mindTrace (G.realization.path.state s) j () +
      ∑ l, mindRelation (G.realization.path.state s) j l *
        mindActivity (G.realization.path.state s) l) 0 with hJ
  have hJ0 (j : Fin 3) : 0 ≤ J j := le_max_right _ _
  have hJ2 : J 2 ≤ (raceSmall : ℝ) + 3 * cueEW := by
    simp only [hJ]
    rw [cue_drive_item, zero_add]
    exact max_le ((le_abs_self _).trans hrow)
      (by have := cueEW_nonneg; norm_num [raceSmall]; positivity)
  have hP : 1 ≤ pool 1 J := by
    unfold pool
    have := Finset.sum_nonneg (fun j (_ : j ∈ Finset.univ) ↦ hJ0 j)
    linarith
  have hsh : J 2 / pool 1 J ≤ J 2 := div_le_self (hJ0 2) hP
  have he := cueEW_small
  unfold normalizedTarget
  apply max_eq_right
  have : (raceSmall : ℝ) + 3 * cueEW < 1 / 10 := by norm_num [raceSmall] at ⊢; linarith
  linarith

include G in
/-- The heard item fades as `e^{-t}/2` within its noise allowance. -/
theorem cue_item_activity (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    |mindActivity (G.realization.path.state t) 2 - pageY t| ≤ 2 / 1000000 := by
  have ha : |mindActivity (G.realization.path.state t) 2 -
      G.realization.path.targetConv 2 t| ≤ 2 / 1000000 :=
    le_trans (G.realization.path.activity_near_targetConv 2
      (fun s hs ↦ G.noise _ s.toNNReal (Real.toNNReal_le_iff_le_coe.mpr hs.2) le_top) t ht)
      (le_of_eq (show (2 : ℝ) * (1 / 1000000) = 2 / 1000000 by norm_num))
  have hd := G.realization.data
  change G.realization.path.data = (raceMind noise pageF pageBar).drift at hd
  have hstart : mindActivity (G.realization.path.state 0) 2 = 1 / 2 := by
    rw [G.realization.state, Real.toNNReal_zero, cue_start G]
    rfl
  unfold SharpPath.targetConv at ha
  rw [hd, show (raceMind noise pageF pageBar).drift.activity.ν = 1 from
    (race_activity noise pageF pageBar).1, hstart,
    expConv_zero_target ht (fun s hs ↦ cue_item_target G s hs)] at ha
  unfold pageY
  convert ha using 3
  ring

include G in
/-- Each reply's transformed input is its reference input within `1/20000`. -/
theorem cue_input_error (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) (j : Fin 3) :
    |max (raceDrive raceSmall pageF (cueU j) 0 (mindValue (G.realization.path.state s) j) +
        (raceSmall : ℝ) * mindTrace (G.realization.path.state s) j () +
        ∑ l, mindRelation (G.realization.path.state s) j l *
          mindActivity (G.realization.path.state s) l) 0 - cueRef w₀ w₁ s j| ≤ 1 / 20000 := by
  have hrow := cue_row G s hs j
  have hy := cue_item_activity G s hs
  have he := cueEW_small
  have hd := cue_drive_error (mindValue (G.realization.path.state s) j) j
  have hcj : |mindRelation (pageStart w₀ w₁).val j 2| ≤ 16 := pageStart_links h₀ h₁ j 2
  have href : cueRef w₀ w₁ s j =
      max (cueU j + mindRelation (pageStart w₀ w₁).val j 2 * pageY s) 0 := by
    fin_cases j <;> simp [cueRef, pageStart_relation, cueU]
  rw [href]
  refine (abs_max_sub_max_le_abs _ _ 0).trans ?_
  set st := G.realization.path.state s
  have e : raceDrive raceSmall pageF (cueU j) 0 (mindValue st j) +
      (raceSmall : ℝ) * mindTrace st j () + ∑ l, mindRelation st j l * mindActivity st l -
      (cueU j + mindRelation (pageStart w₀ w₁).val j 2 * pageY s) =
      (raceDrive raceSmall pageF (cueU j) 0 (mindValue st j) - cueU j) +
      ((raceSmall : ℝ) * mindTrace st j () + ∑ l, mindRelation st j l * mindActivity st l -
        mindRelation (pageStart w₀ w₁).val j 2 * mindActivity st 2) +
      mindRelation (pageStart w₀ w₁).val j 2 * (mindActivity st 2 - pageY s) := by ring
  rw [e]
  have h2 : |mindRelation (pageStart w₀ w₁).val j 2 * (mindActivity st 2 - pageY s)| ≤
      16 * (2 / 1000000) := by
    rw [abs_mul]
    exact mul_le_mul hcj hy (abs_nonneg _) (by norm_num)
  have a1 := abs_add_le ((raceDrive raceSmall pageF (cueU j) 0 (mindValue st j) - cueU j) +
      ((raceSmall : ℝ) * mindTrace st j () + ∑ l, mindRelation st j l * mindActivity st l -
        mindRelation (pageStart w₀ w₁).val j 2 * mindActivity st 2))
    (mindRelation (pageStart w₀ w₁).val j 2 * (mindActivity st 2 - pageY s))
  have a2 := abs_add_le (raceDrive raceSmall pageF (cueU j) 0 (mindValue st j) - cueU j)
    ((raceSmall : ℝ) * mindTrace st j () + ∑ l, mindRelation st j l * mindActivity st l -
        mindRelation (pageStart w₀ w₁).val j 2 * mindActivity st 2)
  have hsm : 2 * (raceSmall : ℝ) + ((raceSmall : ℝ) + 3 * cueEW) + 16 * (2 / 1000000) ≤
      1 / 20000 := by norm_num [raceSmall] at ⊢; linarith
  linarith

include G in
/-- Every complete target is its reference target within `3/20000`. -/
theorem cue_target_error (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) (k : Fin 3) :
    |G.realization.path.target k s - cueRefTarget w₀ w₁ s k| ≤ 3 / 20000 := by
  rw [cue_target G s hs]
  unfold cueRefTarget
  have hl := normalizedTarget_lipschitz (g := (1 / 10 : ℝ)) (by norm_num : (0 : ℝ) < 1)
    (fun j ↦ max (raceDrive raceSmall pageF (cueU j) 0
      (mindValue (G.realization.path.state s) j) +
      (raceSmall : ℝ) * mindTrace (G.realization.path.state s) j () +
      ∑ l, mindRelation (G.realization.path.state s) j l *
        mindActivity (G.realization.path.state s) l) 0) (cueRef w₀ w₁ s)
    (fun _ ↦ le_max_right _ _) (fun j ↦ by fin_cases j <;> simp [cueRef]) k
  refine hl.trans ?_
  rw [one_div_one, one_mul, Fin.sum_univ_three]
  have := cue_input_error G s hs 0
  have := cue_input_error G s hs 1
  have := cue_input_error G s hs 2
  linarith

include G in
/-- A reply whose reference target stays at least `c` reaches activity at
least `(c - 3/20000)(1 - e^{-1}) - 2/1000000` by the end of the window. -/
theorem cue_lower (k : Fin 3) (hk : k ≠ 2) {c : ℝ}
    (hc : ∀ s ∈ Icc (0 : ℝ) 1, c ≤ cueRefTarget w₀ w₁ s k) :
    (c - 3 / 20000) * (1 - Real.exp (-1)) - 2 / 1000000 ≤
      mindActivity (G.realization.path.state 1) k := by
  have ha : |mindActivity (G.realization.path.state 1) k -
      G.realization.path.targetConv k 1| ≤ 2 / 1000000 :=
    le_trans (G.realization.path.activity_near_targetConv k
      (fun s hs ↦ G.noise _ s.toNNReal (Real.toNNReal_le_iff_le_coe.mpr hs.2) le_top) 1
      ⟨zero_le_one, le_rfl⟩)
      (le_of_eq (show (2 : ℝ) * (1 / 1000000) = 2 / 1000000 by norm_num))
  have hd := G.realization.data
  change G.realization.path.data = (raceMind noise pageF pageBar).drift at hd
  have hstart : mindActivity (G.realization.path.state 0) k = 0 := by
    rw [G.realization.state, Real.toNNReal_zero, cue_start G, pageStart_activity, ite_eq_right hk]
  have hm := expConv_mono (ν := (1 : ℝ)) one_pos zero_le_one (le_refl (0 : ℝ))
    (T := fun _ ↦ c - 3 / 20000) (T' := G.realization.path.target k)
    intervalIntegrable_const (G.realization.path.target_integrable k zero_le_one)
    (fun s hs ↦ by
      have := (abs_le.mp (cue_target_error G s hs k)).1
      have := hc s hs
      linarith)
  rw [expConv_const] at hm
  unfold SharpPath.targetConv at ha
  rw [hd, show (raceMind noise pageF pageBar).drift.activity.ν = 1 from
    (race_activity noise pageF pageBar).1, hstart] at ha
  have := (abs_le.mp ha).1
  linarith

include G in
/-- A reply whose reference target stays at most `C` stays at activity at
most `max 0 (C + 3/20000) + 2/1000000` through the window. -/
theorem cue_upper (k : Fin 3) (hk : k ≠ 2) {C : ℝ}
    (hC : ∀ s ∈ Icc (0 : ℝ) 1, cueRefTarget w₀ w₁ s k ≤ C) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    mindActivity (G.realization.path.state t) k ≤ max 0 (C + 3 / 20000) + 2 / 1000000 := by
  have ha : |mindActivity (G.realization.path.state t) k -
      G.realization.path.targetConv k t| ≤ 2 / 1000000 :=
    le_trans (G.realization.path.activity_near_targetConv k
      (fun s hs ↦ G.noise _ s.toNNReal (Real.toNNReal_le_iff_le_coe.mpr (hs.2.trans ht.2))
        le_top) t ⟨ht.1, le_rfl⟩)
      (le_of_eq (show (2 : ℝ) * (1 / 1000000) = 2 / 1000000 by norm_num))
  have hd := G.realization.data
  change G.realization.path.data = (raceMind noise pageF pageBar).drift at hd
  have hstart : mindActivity (G.realization.path.state 0) k = 0 := by
    rw [G.realization.state, Real.toNNReal_zero, cue_start G, pageStart_activity, ite_eq_right hk]
  have hb := expConv_bounds (ν := (1 : ℝ)) (M := C + 3 / 20000) one_pos ht.1 le_rfl
    (G.realization.path.target_integrable k ht.1)
    (fun s _ ↦ (G.realization.path.target_bounds k s).1)
    (fun s hs ↦ by
      have := (abs_le.mp (cue_target_error G s ⟨hs.1, hs.2.trans ht.2⟩ k)).2
      have := hC s ⟨hs.1, hs.2.trans ht.2⟩
      linarith)
  unfold SharpPath.targetConv at ha
  rw [hd, show (raceMind noise pageF pageBar).drift.activity.ν = 1 from
    (race_activity noise pageF pageBar).1, hstart] at ha
  have := (abs_le.mp ha).2
  linarith [hb.2]

include G in
theorem cue_output_offset (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (i : Fin 3) :
    |(raceSmall : ℝ) *
      (mindValue ((cueExperiment hB hnull hn w₀ w₁).observed.path () t.toNNReal ω) i 0 () -
        mindValue ((cueExperiment hB hnull hn w₀ w₁).observed.path () t.toNNReal ω) i 1 ())| ≤
      2 * (raceSmall : ℝ) := by
  have h0 := cue_value_small G t ht i 0
  have h1 := cue_value_small G t ht i 1
  rw [G.realization.state] at h0 h1
  rw [abs_mul, abs_of_nonneg (by norm_num [raceSmall] : (0 : ℝ) ≤ (raceSmall : ℝ))]
  have hh := (abs_sub _ _).trans (add_le_add h0 h1)
  nlinarith [show (0 : ℝ) ≤ (raceSmall : ℝ) by norm_num [raceSmall]]

include G in
/-- Native first answer: the designated reply reaches the bar by the end of
the window while the other reply stays below it throughout. -/
theorem cue_winner (w : Fin 3) (hw : w ≠ 2)
    (deadline : 1 / 5 + 2 * (raceSmall : ℝ) ≤ mindActivity (G.realization.path.state 1) w)
    (rivals : ∀ t ∈ Icc (0 : ℝ) 1, ∀ i, i ≠ w → i ≠ 2 →
      mindActivity (G.realization.path.state t) i + 2 * (raceSmall : ℝ) < 1 / 5) :
    ω ∈ cueAnswer hB hnull hn w₀ w₁ w := by
  have ho (t) (ht : t ∈ Icc (0 : ℝ) 1) (i) := abs_le.mp (cue_output_offset G t ht i)
  have hst (t : ℝ) (i : Fin 3) : mindActivity (G.realization.path.state t) i =
      mindActivity ((cueExperiment hB hnull hn w₀ w₁).observed.path () t.toNNReal ω) i := by
    rw [G.realization.state]
  obtain ⟨T, -, -, hT⟩ := prefix_first_window (cueExperiment hB hnull hn w₀ w₁).observed
    () false 1 ω rfl w (le_refl (0 : ℝ)) zero_le_one le_rfl
    (fun _ ↦ by
      have ht : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
      rw [cue_action_guard G 1 ht w, ite_eq_right hw]
      have := ho 1 ht w
      rw [← hst 1 w]
      linarith)
    (fun t ht _ i ↦ by
      have ht0 : t = 0 := le_antisymm ht.2 ht.1
      have ht1 : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1, ht.2.trans zero_le_one⟩
      rw [cue_action_guard G t ht1 i]
      by_cases hi : i = 2
      · simp [hi]
      · rw [ite_eq_right hi]
        have := ho t ht1 i
        have h0 : mindActivity ((cueExperiment hB hnull hn w₀ w₁).observed.path ()
            t.toNNReal ω) i = 0 := by
          rw [ht0, Real.toNNReal_zero, cue_start G, pageStart_activity, ite_eq_right hi]
        rw [h0]
        norm_num [raceSmall] at this ⊢
        linarith)
    (fun t ht _ i hi ↦ by
      rw [cue_action_guard G t ht i]
      by_cases hp : i = 2
      · simp [hp]
      · rw [ite_eq_right hp]
        have := ho t ht i
        have hr := rivals t ht i hi hp
        rw [hst] at hr
        linarith)
  exact ⟨T, hT⟩

include G in
/-- Native silence: both replies stay below the bar, so V does not act in
the window and no answer is given. -/
theorem cue_silent
    (quiet : ∀ t ∈ Icc (0 : ℝ) 1, ∀ i, i ≠ 2 →
      mindActivity (G.realization.path.state t) i + 2 * (raceSmall : ℝ) < 1 / 5) (k : Fin 3) :
    ω ∉ cueAnswer hB hnull hn w₀ w₁ k := by
  rintro ⟨T, hT⟩
  let S := firstSearch (cueExperiment hB hnull hn w₀ w₁).observed 1 ω () false rfl
  have ha := S.attained T k hT
  have ht : T ∈ Icc (0 : ℝ) 1 := ⟨ha.1, ha.2.1⟩
  have hg := ha.2.2
  rw [cue_action_guard G T ht k] at hg
  by_cases hk : k = 2
  · rw [ite_eq_left hk] at hg
    norm_num at hg
  · rw [ite_eq_right hk] at hg
    have := (abs_le.mp (cue_output_offset G T ht k)).2
    have hq := quiet T ht k hk
    rw [G.realization.state] at hq
    linarith

end
end MindFormal.A733ReadRepairs
