import MindFormal.Chapters.Ch06.A761WidthSharpness.BranchSetup
import MindFormal.Run.A761WidthSharpness.Records
import MindFormal.Run.A761WidthSharpness.Tube
import MindFormal.Run.A630TwoRaces.FirstTime
import MindFormal.Tools.A737AllaisWitness.Relax
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

/-! The native release at `d`. Both cues are aware and qualify, the sought content is not
aware, and the winner is the cue of larger second value component, read from the two cue
value sources: if `B_{j,2}(d) - B_{ℓ,2}(d)` exceeds `2d³C` the cue `j` wins at `d`, if it is
below `-2d³C` the cue `ℓ` wins at `d`. The next release, `d + 2`, is after time one, so on
`[0, 1]` the mode is the entering `j`-pulse and the winner's pulse. -/
namespace MindFormal.A761WidthSharpness
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld CountableContinuationRepair
open MindFormal.DeterministicBrownianShift.Joint
open scoped NNReal

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} [ℱ.IsRightContinuous] {B : Coord → ℝ≥0 → Ω → ℝ}
  {hB : BrownianFiltration μ ℱ B} {hnull : ∀ s : Set Ω, μ s = 0 → MeasurableSet[ℱ 0] s}

/-- The two cues' second value coordinates. -/
abbrev vj : Coord := .inr (.inr (.inl (0, 1, ())))
abbrev vl : Coord := .inr (.inr (.inl (1, 1, ())))

section Reads
variable {m χ ς : ℝ} {hm : 0 < m} {hχ : 0 < χ} {hς : 0 < ς} {e : Entry} {H : ℝ≥0} {ω : Ω}

/-- The attention guard on a draw, read from its state. -/
theorem race_guard (D : Draw hB hnull hm hχ hς e H ω) {T : ℝ≥0} {s : ℝ} (hs : s ∈ Icc 0 (T : ℝ))
    (k : Fin 3) :
    (experiment hB hnull hm hχ hς e).observed.nativeGuard T ω () true s k =
      min (mindActivity (D.real.path.state s) k - 1 / 5)
        (mindValue (D.real.path.state s) k 1 () + 1) := by
  rw [A630TwoRaces.guardProcess_native (experiment hB hnull hm hχ hς e).observed () true T ω hs k]
  unfold A630TwoRaces.guardProcess
  have hp : PhysicalMindState ((experiment hB hnull hm hχ hς e).observed.path () s.toNNReal ω) := by
    rw [← D.state]; exact D.real.path.physical s
  rw [show physicalRetract ((experiment hB hnull hm hχ hς e).observed.path () s.toNNReal ω) =
    ⟨_, hp⟩ from Subtype.ext (physicalRetract_of_physical hp)]
  rw [show (experiment hB hnull hm hχ hς e).observed.member () = mind m χ ς from rfl, guard_eq,
    D.state]

/-- The attention score on a draw, read from its state. -/
theorem race_score (D : Draw hB hnull hm hχ hς e H ω) {T : ℝ≥0} {s : ℝ} (hs : s ∈ Icc 0 (T : ℝ))
    (k : Fin 3) :
    (experiment hB hnull hm hχ hς e).observed.nativeScore T ω () true s k =
      mindValue (D.real.path.state s) k 1 () := by
  unfold ObservedContinuation.nativeScore
  rw [ContinuousMap.coe_IccExtend, Set.IccExtend_of_mem _ _ hs]
  have hp : PhysicalMindState ((experiment hB hnull hm hχ hς e).observed.path () s.toNNReal ω) := by
    rw [← D.state]; exact D.real.path.physical s
  change (mind m χ ς).reads.scores true
    (physicalRetract ((experiment hB hnull hm hχ hς e).observed.path () s.toNNReal ω)) k = _
  rw [show physicalRetract ((experiment hB hnull hm hχ hς e).observed.path () s.toNNReal ω) =
    ⟨_, hp⟩ from Subtype.ext (physicalRetract_of_physical hp), score_eq, D.state]

end Reads

variable {χ : ℝ} {hχ : 0 < χ} {K b : ℝ} {d : ℝ≥0}

/-- The family's experiment at `d`. -/
abbrev branchExperiment (hB : BrownianFiltration μ ℱ B)
    (hnull : ∀ s : Set Ω, μ s = 0 → MeasurableSet[ℱ 0] s) (hχ : 0 < χ) (d : ℝ≥0)
    (hd : 0 < d) :=
  experiment hB hnull (pow_pos (NNReal.coe_pos.mpr hd) 3) hχ (NNReal.coe_pos.mpr hd)
    (branchEntry d)

theorem branch_ν (S : Small χ K b d) {ω : Ω} (D : BranchDraw hB hnull hχ d S.d_pos ω) :
    D.real.path.data.activity.ν = 1 := by
  rw [D.data]; exact mind_ν (m := (d : ℝ) ^ 3) (χ := χ) (ς := (d : ℝ))

/-- The cues are aware at the release. -/
theorem cue_aware (S : Small χ K b d) {ω : Ω} (D : BranchDraw hB hnull hχ d S.d_pos ω)
    (Q : Quiet hB χ K b d ω) (k : Fin 3) (hk : k ≠ 2) :
    1 / 5 < mindActivity (D.real.path.state d) k := by
  set P := D.real.path
  have hdd : (d : ℝ) ≤ 1 := by linarith [S.d_le]
  have hdrv : ∀ s ∈ Icc (0 : ℝ) d, |P.driver s.toNNReal (.inr (.inl k))| ≤ b := by
    intro s hs
    have hs1 : s.toNNReal ≤ 1 := Real.toNNReal_le_one.mpr (hs.2.trans hdd)
    rw [D.driver _ hs1, level_ne χ (d : ℝ) (c := .inr (.inl k)) (fun h ↦ hk (by cases h; rfl))
      (fun _ _ h ↦ by cases h), abs_mul, abs_of_nonneg (NNReal.coe_nonneg d)]
    exact Q.others _ hs1 _ (fun h ↦ hk (by cases h; rfl))
  have hnear := P.activity_near_targetConv k hdrv d ⟨NNReal.coe_nonneg d, le_rfl⟩
  have hconv : Real.exp (-((d : ℝ) - 0)) * expConv 1 (mindActivity (P.state 0) k) (P.target k) 0 ≤
      expConv 1 (mindActivity (P.state 0) k) (P.target k) d :=
    A737AllaisWitness.expConv_lower le_rfl (NNReal.coe_nonneg d)
      (P.target_integrable k (NNReal.coe_nonneg d)) fun w _ ↦ (P.target_bounds k w).1
  have h0 : expConv 1 (mindActivity (P.state 0) k) (P.target k) 0 = mindActivity (P.state 0) k := by
    simp [expConv]
  have hx0 : mindActivity (P.state 0) k = 1 := by
    rw [D.state0]; change (if k = 2 then 1 / 10 else 1 : ℝ) = 1; simp [hk]
  have htc : P.targetConv k d = expConv 1 (mindActivity (P.state 0) k) (P.target k) d := by
    unfold SharpPath.targetConv; rw [branch_ν S D]
  have hexp : 1 - (d : ℝ) ≤ Real.exp (-((d : ℝ) - 0)) := by
    have := Real.add_one_le_exp (-((d : ℝ) - 0)); linarith
  rw [h0, hx0, mul_one] at hconv
  have := (abs_le.mp hnear).1
  rw [htc, hx0] at this
  have := S.b_le
  have := S.d_le
  linarith

/-- The sought content is not aware at the release. -/
theorem sought_unaware (S : Small χ K b d) {ω : Ω} (D : BranchDraw hB hnull hχ d S.d_pos ω)
    (Q : Quiet hB χ K b d ω) : mindActivity (D.real.path.state d) 2 < 1 / 5 := by
  set P := D.real.path
  have hdd : (d : ℝ) ≤ 1 := by linarith [S.d_le]
  have hdrv : ∀ s ∈ Icc (0 : ℝ) d, |P.driver s.toNNReal (.inr (.inl 2))| ≤ 1 / 40 := by
    intro s hs
    have hs1 : s.toNNReal ≤ 1 := Real.toNNReal_le_one.mpr (hs.2.trans hdd)
    rw [D.driver _ hs1]
    change |(if (2 : Fin 3) = 2 then χ else (d : ℝ)) * _| ≤ _
    simp only [↓reduceIte, abs_mul, abs_of_pos hχ]
    exact Q.early _ (Real.toNNReal_le_iff_le_coe.mpr hs.2)
  have hnear := P.activity_near_targetConv 2 hdrv d ⟨NNReal.coe_nonneg d, le_rfl⟩
  have hg : P.data.activity.g = 1 / 10 := by
    rw [D.data]; exact mind_g (m := (d : ℝ) ^ 3) (χ := χ) (ς := (d : ℝ))
  have hconv := A737AllaisWitness.expConv_upper (x₀ := mindActivity (P.state 0) 2) (M := 9 / 10)
    le_rfl (NNReal.coe_nonneg d) (P.target_integrable 2 (NNReal.coe_nonneg d))
    fun w _ ↦ by have := (P.target_bounds 2 w).2; rw [hg] at this; linarith
  have h0 : expConv 1 (mindActivity (P.state 0) 2) (P.target 2) 0 = mindActivity (P.state 0) 2 := by
    simp [expConv]
  have hx0 : mindActivity (P.state 0) 2 = 1 / 10 := by
    rw [D.state0]; rfl
  have htc : P.targetConv 2 d = expConv 1 (mindActivity (P.state 0) 2) (P.target 2) d := by
    unfold SharpPath.targetConv; rw [branch_ν S D]
  rw [h0, hx0] at hconv
  have he1 : Real.exp (-((d : ℝ) - 0)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by linarith [NNReal.coe_nonneg d])
  have he2 : 1 - (d : ℝ) ≤ Real.exp (-((d : ℝ) - 0)) := by
    have := Real.add_one_le_exp (-((d : ℝ) - 0)); linarith
  have := (abs_le.mp hnear).2
  rw [htc, hx0] at this
  have := S.d_le
  nlinarith

/-- The score difference at the release: the two cue value sources, up to `2d·d³C`. -/
theorem score_gap (S : Small χ K b d) {ω : Ω} (D : BranchDraw hB hnull hχ d S.d_pos ω)
    (Q : Quiet hB χ K b d ω) :
    |(mindValue (D.real.path.state d) 0 1 () - mindValue (D.real.path.state d) 1 1 ()) -
      (d : ℝ) * (continuousSource hB vj d ω - continuousSource hB vl d ω)| ≤
        2 * ((d : ℝ) * ((d : ℝ) ^ 3 * boxC χ K)) := by
  set P := D.real.path
  have hdd : (d : ℝ) ≤ 1 := by linarith [S.d_le]
  have hbox := branch_box S D Q
  have hdrift (c : Coord) (hc : c = vj ∨ c = vl) : |∫ u in (0 : ℝ)..(d : ℝ),
      assembledDrift P.data (P.input u) (P.pulse u) (P.state u) c| ≤
        (d : ℝ) * ((d : ℝ) ^ 3 * boxC χ K) := by
    rw [← Real.norm_eq_abs]
    have h := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := (0 : ℝ)) (b := (d : ℝ)) (C := (d : ℝ) ^ 3 * boxC χ K)
      (f := fun u ↦ assembledDrift P.data (P.input u) (P.pulse u) (P.state u) c) (by
        intro u hu
        rw [uIoc_of_le (NNReal.coe_nonneg d)] at hu
        have hin := (hbox u ⟨hu.1.le, hu.2.trans hdd⟩).1
        rw [Real.norm_eq_abs, D.data, D.input]
        rcases hc with rfl | rfl <;>
          exact box_value (by positivity) hχ.le S.K_pos.le _ hin _ _ input_nonneg rfl
            (fun i ↦ P.pulse_mem u i) _ _ _)
    rw [sub_zero, abs_of_nonneg (NNReal.coe_nonneg d)] at h
    linarith
  have hcoord (c : Coord) (hc : c = vj ∨ c = vl) : P.state d c = P.state 0 c +
      (∫ u in (0 : ℝ)..(d : ℝ), assembledDrift P.data (P.input u) (P.pulse u) (P.state u) c) +
      (d : ℝ) * continuousSource hB c d ω := by
    have h := coord_eq P c (NNReal.coe_nonneg d)
    rcases hc with rfl | rfl <;> simp only [pushTerm, add_zero] at h <;>
      rw [h, Real.toNNReal_coe, D.driver _ (by exact_mod_cast hdd)] <;> rfl
  have hj := hcoord vj (Or.inl rfl)
  have hl := hcoord vl (Or.inr rfl)
  have h0j : P.state 0 vj = 0 := by rw [D.state0]; rfl
  have h0l : P.state 0 vl = 0 := by rw [D.state0]; rfl
  change |(P.state d vj - P.state d vl) - _| ≤ _
  rw [hj, hl, h0j, h0l]
  have e1 := hdrift vj (Or.inl rfl)
  have e2 := hdrift vl (Or.inr rfl)
  rw [show (0 + (∫ u in (0 : ℝ)..(d : ℝ), assembledDrift P.data (P.input u) (P.pulse u)
      (P.state u) vj) + (d : ℝ) * continuousSource hB vj d ω -
      (0 + (∫ u in (0 : ℝ)..(d : ℝ), assembledDrift P.data (P.input u) (P.pulse u)
      (P.state u) vl) + (d : ℝ) * continuousSource hB vl d ω)) -
      (d : ℝ) * (continuousSource hB vj d ω - continuousSource hB vl d ω) =
      (∫ u in (0 : ℝ)..(d : ℝ), assembledDrift P.data (P.input u) (P.pulse u) (P.state u) vj) -
      ∫ u in (0 : ℝ)..(d : ℝ), assembledDrift P.data (P.input u) (P.pulse u) (P.state u) vl
      by ring]
  exact (abs_sub _ _).trans (by linarith)

/-- The release race: the cue of larger second value component wins at `d`. -/
theorem branch_winner (S : Small χ K b d) {ω : Ω} (D : BranchDraw hB hnull hχ d S.d_pos ω)
    (Q : Quiet hB χ K b d ω) (w : Fin 3) (hw : w = 0 ∨ w = 1)
    (hmargin : mindValue (D.real.path.state d) (1 - w) 1 () <
      mindValue (D.real.path.state d) w 1 ()) :
    ((branchExperiment hB hnull hχ d S.d_pos).observed.records 1 ω () true).val.val 0 =
      ((d : ℝ), Sum.inl w) := by
  set E := branchExperiment hB hnull hχ d S.d_pos
  have hdd : (d : ℝ) ≤ 1 := by linarith [S.d_le]
  have hrel : (E.observed.release () ω true : ℝ) = d := rfl
  have hs : (d : ℝ) ∈ Icc (0 : ℝ) ((1 : ℝ≥0) : ℝ) := ⟨NNReal.coe_nonneg d, by simpa using hdd⟩
  have hbox := (branch_box S D Q d ⟨NNReal.coe_nonneg d, hdd⟩).2.2
  have hval (k : Fin 3) : -(1 / 2) ≤ mindValue (D.real.path.state d) k 1 () := by
    have h := hbox k 1 ()
    have hv0 : mindValue branchState k 1 () = 0 := by
      change (if k = 1 ∧ (1 : Fin 2) = 0 then 1 else 0 : ℝ) = 0; simp
    rw [hv0, sub_zero] at h
    have := S.wbar_nonneg
    have hw' : S.wbar < 1 / 2 := S.close
    linarith [(abs_le.mp h).1]
  have hguard (k : Fin 3) := race_guard D hs k
  have hscore (k : Fin 3) := race_score D hs k
  have h := slot_winner E.observed w (H := 1) (c := true) (ω := ω) (a := ())
    (by rw [hrel]; simpa using hdd) ?_ ?_
  · rw [h]; rfl
  · rw [hrel, hguard]
    have hw2 : w ≠ 2 := by rcases hw with rfl | rfl <;> decide
    exact le_min (by linarith [cue_aware S D Q w hw2]) (by linarith [hval w])
  · intro k hk
    rw [hrel] at hk ⊢
    rw [hguard] at hk
    rw [hscore, hscore]
    have hk2 : k ≠ 2 := by
      rintro rfl
      have := sought_unaware S D Q
      have := (le_min_iff.mp hk).1
      linarith
    rcases hw with rfl | rfl
    · fin_cases k
      · exact ⟨le_rfl, fun _ ↦ le_rfl⟩
      · exact ⟨hmargin.le, fun he ↦ absurd he (ne_of_lt hmargin)⟩
      · exact absurd rfl hk2
    · fin_cases k
      · exact ⟨hmargin.le, fun he ↦ absurd he (ne_of_lt hmargin)⟩
      · exact ⟨le_rfl, fun _ ↦ le_rfl⟩
      · exact absurd rfl hk2

/-- No second focus event before time one. -/
theorem branch_second_empty (S : Small χ K b d) {ω : Ω} (w : Fin 3)
    (h0 : ((branchExperiment hB hnull hχ d S.d_pos).observed.records 1 ω () true).val.val 0 =
      ((d : ℝ), Sum.inl w)) :
    ((branchExperiment hB hnull hχ d S.d_pos).observed.records 1 ω () true).val.val 1 =
      emptyActionSlot (Fin 3) := by
  apply slot_one_empty_short _ h0
  change ((1 : ℝ≥0) : ℝ) < (d : ℝ) + (mind ((d : ℝ) ^ 3) χ (d : ℝ)).pause true
  rw [mind_pause_attention]
  have := NNReal.coe_nonneg d
  simp only [NNReal.coe_one]
  linarith

/-- The mode on `[0, 1]` after a release won by `w`. -/
theorem branch_mode (S : Small χ K b d) {ω : Ω} (D : BranchDraw hB hnull hχ d S.d_pos ω)
    (w : Fin 3)
    (h0 : ((branchExperiment hB hnull hχ d S.d_pos).observed.records 1 ω () true).val.val 0 =
      ((d : ℝ), Sum.inl w)) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (k : Fin 3) :
    D.real.path.pulse s k =
      max (if s < d ∧ k = 0 then 1 else 0) (if k = w ∧ (d : ℝ) ≤ s then 1 else 0) := by
  rw [D.pulse]
  have hs1 : s.toNNReal ≤ 1 := Real.toNNReal_le_one.mpr hs.2
  rw [rawMode_single _ h0 (branch_second_empty S w h0) hs1 k]
  rw [Real.coe_toNNReal _ hs.1]
  change max (if s < ((if k = 0 then d else 0 : ℝ≥0) : ℝ) then 1 else 0)
    (if k = w ∧ (d : ℝ) ≤ s ∧ s < d + (mind ((d : ℝ) ^ 3) χ (d : ℝ)).pause true then 1 else 0) = _
  rw [mind_pause_attention]
  have hlt : s < (d : ℝ) + 2 := by linarith [hs.2, NNReal.coe_nonneg d]
  congr 1
  · by_cases hk : k = 0
    · simp [hk]
    · simp only [hk, ↓reduceIte, NNReal.coe_zero, and_false]
      simp [not_lt.mpr hs.1]
  · by_cases hkw : k = w
    · simp [hkw, hlt]
    · simp [hkw]

end
end MindFormal.A761WidthSharpness
