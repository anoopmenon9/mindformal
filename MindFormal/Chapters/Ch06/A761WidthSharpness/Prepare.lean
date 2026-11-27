import MindFormal.Chapters.Ch06.A761WidthSharpness.SkeletonRun
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

/-! A compatible earlier history for section 7's current condition. The member enters at
section 7's activities, traces, values and relations with both clocks released and no pulse.
Its two cues tie at zero and `j`, first in the instance's order, wins the race at once; no
further focus event occurs before `2 - d`. With positive probability the whole state at
`2 - d` lies within any `δ` of section 7's state while the traces follow D4: restarting there
leaves `j`'s pulse with residual time `d` and the attention release `d` later — the entering
condition of the two-branch family. -/
namespace MindFormal.A761WidthSharpness
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld CountableContinuationRepair
open MindFormal.DeterministicBrownianShift.Joint MindFormal.BrownianTube
open scoped NNReal

/-- Section 7's state, entered with both clocks released and no pulse. -/
def prepEntry : Entry := ⟨branchStart, 0, 0⟩

/-- `j`'s pulse. -/
def qj (k : Fin 3) : ℝ := if k = 0 then 1 else 0

theorem qj_binary (k : Fin 3) : qj k ∈ ({0, 1} : Set ℝ) := by
  unfold qj; split_ifs <;> simp

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} [ℱ.IsRightContinuous] {B : Coord → ℝ≥0 → Ω → ℝ}
  {m χ ς : ℝ}

/-- The constant drift at section 7's state with `j` attended. -/
def prepDrift (m χ ς : ℝ) (c : Coord) : ℝ :=
  assembledDrift (mind m χ ς).drift input qj branchState c

theorem prepDrift_trace (k : Fin 3) (l : Unit) :
    prepDrift m χ ς (.inr (.inr (.inr (k, l)))) = 0 := by
  simp only [prepDrift, assembledDrift, Sum.elim_inr]
  change ((1 : ℚ) : ℝ) * (branchState (.inr (.inl k)) - branchState (.inr (.inr (.inr (k, l)))))
    = 0
  simp [branchState]

/-- The tied race at zero: `j` wins, and no further event before `2`. -/
theorem prep_records (hB : BrownianFiltration μ ℱ B)
    (hnull : ∀ s : Set Ω, μ s = 0 → MeasurableSet[ℱ 0] s) (hm : 0 < m) (hχ : 0 < χ)
    (hς : 0 < ς) {T : ℝ≥0} {ω : Ω} (D : Draw hB hnull hm hχ hς prepEntry T ω) {H : ℝ≥0}
    (hH : (H : ℝ) < 2) :
    ((experiment hB hnull hm hχ hς prepEntry).observed.records H ω () true).val.val 0 =
        ((0 : ℝ), Sum.inl 0) ∧
      ((experiment hB hnull hm hχ hς prepEntry).observed.records H ω () true).val.val 1 =
        emptyActionSlot (Fin 3) := by
  set E := experiment hB hnull hm hχ hς prepEntry
  have hrel : (E.observed.release () ω true : ℝ) = 0 := rfl
  have h0mem : (0 : ℝ) ∈ Icc (0 : ℝ) (H : ℝ) := ⟨le_rfl, H.coe_nonneg⟩
  have hs0 : D.real.path.state 0 = branchState := D.state0
  have h0 : (E.observed.records H ω () true).val.val 0 = ((0 : ℝ), Sum.inl 0) := by
    have h := slot_winner E.observed (H := H) (ω := ω) (a := ()) (c := true) 0
      (by rw [hrel]; exact H.coe_nonneg) ?_ ?_
    · rw [h, hrel]
    · rw [hrel, race_guard D h0mem, hs0]
      change (0 : ℝ) ≤ min ((if (0 : Fin 3) = 2 then 1 / 10 else 1) - 1 / 5)
        ((if (0 : Fin 3) = 1 ∧ (1 : Fin 2) = 0 then 1 else 0) + 1)
      norm_num
    · intro k hk
      rw [hrel] at hk ⊢
      rw [race_guard D h0mem, hs0] at hk
      rw [race_score D h0mem, race_score D h0mem, hs0]
      have hv (k : Fin 3) : mindValue branchState k 1 () = 0 := by
        change (if k = 1 ∧ (1 : Fin 2) = 0 then 1 else 0 : ℝ) = 0; simp
      rw [hv, hv]
      exact ⟨le_rfl, fun _ ↦ Fin.zero_le k⟩
  refine ⟨h0, slot_one_empty_short E.observed h0 ?_⟩
  change (H : ℝ) < 0 + (mind m χ ς).pause true
  rw [mind_pause_attention]; linarith

/-- **The compatible earlier history.** -/
theorem prep_follow (hB : BrownianFiltration μ ℱ B)
    (hnull : ∀ s : Set Ω, μ s = 0 → MeasurableSet[ℱ 0] s) (hm : 0 < m) (hχ : 0 < χ)
    (hς : 0 < ς) {d : ℝ≥0} (hd : 0 < d) (hd2 : (d : ℝ) < 2) {δ : ℝ} (hδ : 0 < δ)
    (hδ1 : δ < 1 / 20) :
    0 < μ {ω | ‖(experiment hB hnull hm hχ hς prepEntry).observed.path () (2 - d) ω -
        branchState‖ < δ ∧
      ((experiment hB hnull hm hχ hς prepEntry).observed.records (2 - d) ω () true).val.val 0 =
        ((0 : ℝ), Sum.inl 0) ∧
      ((experiment hB hnull hm hχ hς prepEntry).observed.records (2 - d) ω () true).val.val 1 =
        emptyActionSlot (Fin 3)} := by
  set t : ℝ≥0 := 2 - d
  have ht : (t : ℝ) = 2 - d := by
    simp only [t]; rw [NNReal.coe_sub (by exact_mod_cast hd2.le)]; norm_num
  have ht2 : (t : ℝ) < 2 := by rw [ht]; exact_mod_cast (by linarith [NNReal.coe_pos.mpr hd])
  set R : ℝ := 3
  set L : ℝ := (fullBoxLipschitz (mind m χ ς).drift (mind_regular hm hχ hς) 1 R : ℝ)
  set ζ : ℝ := δ / (2 * Real.exp (L * t))
  have hζ : 0 < ζ := by positivity
  set ctrlP : ℝ → Coord → ℝ := fun s c ↦ -(s * prepDrift m χ ς c)
  set y : Coord → ℝ≥0 → ℝ := fun c s ↦ ctrlP s c / level χ ς c
  have hy : ∀ c, Continuous (y c) := fun c ↦ by
    simp only [y, ctrlP]; fun_prop
  have hy0 : ∀ c, y c 0 = 0 := fun c ↦ by simp [y, ctrlP]
  set εc : Coord → ℝ := fun c ↦ ζ / (level χ ς c + 1)
  have hεc : ∀ c, 0 < εc c := fun c ↦ div_pos hζ (by linarith [level_nonneg hχ hς c])
  have htube := joint_brownian_translatedTube hB.brownian hB.joint_independent y hy hy0 t εc hεc
  apply htube.trans_le
  apply measure_mono_ae
  filter_upwards [draw_ae hB hnull hm hχ hς prepEntry t, common_source_version hB]
    with ω ⟨D⟩ hver hω
  set P := D.real.path
  have hPd : P.data = (mind m χ ς).drift := D.data
  have hPi : ∀ u, P.input u = input := D.input
  have hdP : PhysicalCoefficientRegularity P.data := D.data ▸ mind_regular hm hχ hς
  have hL : (fullBoxLipschitz P.data hdP 1 R : ℝ) = L := by
    rw [fullBoxLipschitz_congr D.data hdP (mind_regular hm hχ hς)]
  have hnorm : ‖branchState‖ ≤ 1 :=
    (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun c ↦ by
      rw [Real.norm_eq_abs]; exact branchState_coord_le c
  have hmodes : ∀ s ∈ Icc (0 : ℝ) t, P.pulse s = qj := by
    intro s hs
    have hrec := prep_records hB hnull hm hχ hς D (H := t) ht2
    funext k
    rw [D.pulse]
    have hsH : s.toNNReal ≤ t := Real.toNNReal_le_iff_le_coe.mpr hs.2
    rw [rawMode_single _ hrec.1 hrec.2 hsH k, Real.coe_toNNReal _ hs.1]
    change max (if s < ((if k = 0 then (0 : ℝ≥0) else 0 : ℝ≥0) : ℝ) then 1 else 0)
      (if k = 0 ∧ (0 : ℝ) ≤ s ∧ s < 0 + (mind m χ ς).pause true then 1 else 0) = qj k
    rw [mind_pause_attention, zero_add]
    have hs2 : s < 2 := lt_of_le_of_lt hs.2 ht2
    unfold qj
    by_cases hk : k = 0 <;> simp [hk, hs.1, hs2, not_lt.mpr hs.1]
  have hres := controlled_transfer P hdP (t := t) (δ := δ) (ζ := ζ) (U := 1) (R := R)
    t.coe_nonneg hζ.le (fun _ ↦ branchState) continuous_const (fun _ ↦ qj) (fun _ ↦ qj_binary)
    ctrlP (fun c ↦ by simp only [hPd, hPi]; exact intervalIntegrable_const)
    (by
      intro s _ c
      simp only [hPd, hPi, ctrlP, prepDrift, intervalIntegral.integral_const, smul_eq_mul,
        sub_zero]
      ring)
    (by rw [D.state0]; rfl)
    (by
      intro s hs c
      have hsT : s.toNNReal ≤ t := Real.toNNReal_le_iff_le_coe.mpr hs.2
      rw [D.driver _ hsT, hver]
      have hnt : ∀ c : Coord, (∀ i l, c ≠ .inr (.inr (.inr (i, l)))) →
          |level χ ς c * B c s.toNNReal ω - ctrlP s c| ≤ ζ := by
        intro c hc
        have hlev : 0 < level χ ς c := level_pos hχ hς c hc
        have h := hω c _ hsT
        simp only [y, εc, Real.coe_toNNReal _ hs.1] at h
        rw [show level χ ς c * B c s.toNNReal ω - ctrlP s c =
          level χ ς c * (B c s.toNNReal ω - ctrlP s c / level χ ς c) by field_simp]
        rw [abs_mul, abs_of_pos hlev]
        calc _ ≤ level χ ς c * (ζ / (level χ ς c + 1)) :=
              mul_le_mul_of_nonneg_left h.le hlev.le
          _ ≤ ζ := by
            rw [mul_div_assoc', div_le_iff₀ (by linarith)]
            nlinarith
      rcases c with ij | (k | (ibt | ⟨k, l⟩))
      · exact hnt _ (fun _ _ h ↦ by cases h)
      · exact hnt _ (fun _ _ h ↦ by cases h)
      · exact hnt _ (fun _ _ h ↦ by cases h)
      · simp only [ctrlP, prepDrift_trace]
        change |(0 : ℝ) * _ - -(s * 0)| ≤ ζ
        simp [hζ.le])
    (fun s _ ↦ by rw [hPi]; exact_mod_cast input_norm)
    (fun s _ ↦ by linarith)
    (fun s _ i ↦ by
      change δ < (if i = 2 then 1 / 10 else 1 : ℝ)
      split_ifs <;> linarith)
    (fun s _ i l ↦ branchState_physical.2 i l)
    (fun τ hτ _ s hs ↦ hmodes s ⟨hs.1, hs.2.trans hτ.2⟩)
    (by
      rw [hL]
      have he := Real.exp_pos (L * t)
      simp only [ζ]
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      nlinarith)
  have h1 := hres.1 t ⟨t.coe_nonneg, le_rfl⟩
  rw [D.state, Real.toNNReal_coe] at h1
  have hrec := prep_records hB hnull hm hχ hς D (H := t) ht2
  exact ⟨h1, hrec.1, hrec.2⟩

end
end MindFormal.A761WidthSharpness
