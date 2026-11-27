import MindFormal.Chapters.Ch06.A761WidthSharpness.Skeleton
import MindFormal.Run.A761WidthSharpness.Tube
import MindFormal.Tools.A761WidthSharpness.Sources
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

/-! The run follows the controlled path with positive probability. On the event that every
original source stays within a small uniform tube around its control (positive probability
for any continuous control), the member's run from section 6's state stays within `δ` of the
controlled path through the deadline `t`, and reads the controlled mode: `j` wins at zero, and
after its release no content qualifies. -/
namespace MindFormal.A761WidthSharpness
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld CountableContinuationRepair
open MindFormal.DeterministicBrownianShift.Joint MindFormal.BrownianTube
open scoped NNReal

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} [ℱ.IsRightContinuous] {B : Coord → ℝ≥0 → Ω → ℝ}
  {m χ ς : ℝ}

theorem level_nonneg {χ ς : ℝ} (hχ : 0 < χ) (hς : 0 < ς) (c : Coord) : 0 ≤ level χ ς c := by
  rcases c with ij | (k | (ibt | il))
  · exact hς.le
  · change 0 ≤ (if k = 2 then χ else ς); split_ifs <;> linarith
  · exact hς.le
  · exact le_rfl

theorem fullBoxLipschitz_congr {d₁ d₂ : MindDriftData (Fin 3) 2 Unit Unit} (h : d₁ = d₂)
    (h₁ : PhysicalCoefficientRegularity d₁) (h₂ : PhysicalCoefficientRegularity d₂)
    (U R : ℝ) : fullBoxLipschitz d₁ h₁ U R = fullBoxLipschitz d₂ h₂ U R := by
  subst h; rfl

/-- The mode read on a draw near the controlled path is the controlled mode. -/
theorem skel_mode (hB : BrownianFiltration μ ℱ B)
    (hnull : ∀ s : Set Ω, μ s = 0 → MeasurableSet[ℱ 0] s) (hm : 0 < m) (hχ : 0 < χ)
    (hς : 0 < ς) (M : ℝ) {t : ℝ≥0} {ω : Ω} (D : Draw hB hnull hm hχ hς infoEntry t ω)
    {δ : ℝ} (hδ1 : δ < 1 / 20) {τ : ℝ} (hτ : 0 ≤ τ)
    (hclose : ∀ s ∈ Icc 0 τ, ‖D.real.path.state s - skel M t s‖ ≤ δ) :
    ∀ s ∈ Icc 0 τ, D.real.path.pulse s = qbar s := by
  set E := experiment hB hnull hm hχ hς infoEntry
  set H : ℝ≥0 := τ.toNNReal
  have hHτ : (H : ℝ) = τ := Real.coe_toNNReal _ hτ
  have hrel : (E.observed.release () ω true : ℝ) = 0 := rfl
  have h0mem : (0 : ℝ) ∈ Icc (0 : ℝ) (H : ℝ) := ⟨le_rfl, H.coe_nonneg⟩
  have hs0 : D.real.path.state 0 = infoState := D.state0
  have h0 : (E.observed.records H ω () true).val.val 0 = ((0 : ℝ), Sum.inl 0) := by
    have h := slot_winner E.observed (H := H) (ω := ω) (a := ()) (c := true) 0
      (by rw [hrel]; exact H.coe_nonneg) ?_ ?_
    · rw [h, hrel]
    · rw [hrel, race_guard D h0mem, hs0]
      change (0 : ℝ) ≤ min ((if (0 : Fin 3) = 2 then 1 / 10 else 1) - 1 / 5)
        ((if ((0 : Fin 3) = 0 ∧ (1 : Fin 2) = 1) ∨ ((0 : Fin 3) = 1 ∧ (1 : Fin 2) = 0) then 1
          else 0) + 1)
      norm_num
    · intro k hk
      rw [hrel] at hk ⊢
      rw [race_guard D h0mem, hs0] at hk
      rw [race_score D h0mem, race_score D h0mem, hs0]
      fin_cases k
      · exact ⟨le_rfl, fun _ ↦ le_rfl⟩
      · refine ⟨?_, fun h ↦ ?_⟩
        · change ((if ((1 : Fin 3) = 0 ∧ (1 : Fin 2) = 1) ∨ ((1 : Fin 3) = 1 ∧ (1 : Fin 2) = 0)
            then 1 else 0) : ℝ) ≤ (if ((0 : Fin 3) = 0 ∧ (1 : Fin 2) = 1) ∨
              ((0 : Fin 3) = 1 ∧ (1 : Fin 2) = 0) then 1 else 0)
          norm_num
        · change ((if ((1 : Fin 3) = 0 ∧ (1 : Fin 2) = 1) ∨ ((1 : Fin 3) = 1 ∧ (1 : Fin 2) = 0)
            then 1 else 0) : ℝ) = (if ((0 : Fin 3) = 0 ∧ (1 : Fin 2) = 1) ∨
              ((0 : Fin 3) = 1 ∧ (1 : Fin 2) = 0) then 1 else 0) at h
          norm_num at h
      · exfalso
        change (0 : ℝ) ≤ min ((if (2 : Fin 3) = 2 then 1 / 10 else 1) - 1 / 5) _ at hk
        norm_num at hk
  have h1 : (E.observed.records H ω () true).val.val 1 = emptyActionSlot (Fin 3) := by
    apply slot_next_empty E.observed h0
    intro s hs k
    have hpause : (E.observed.member ()).pause true = 2 := mind_pause_attention
    rw [hpause, zero_add] at hs
    have hsH : s ∈ Icc (0 : ℝ) (H : ℝ) := ⟨by linarith [hs.1], hs.2⟩
    rw [race_guard D hsH]
    have hc := hclose s ⟨hsH.1, hHτ ▸ hsH.2⟩
    have hco (c : Coord) : |D.real.path.state s c - skel M t s c| ≤ δ :=
      (norm_le_pi_norm (D.real.path.state s - skel M t s) c).trans hc
    have hr1 : ramp1 s = 1 := by unfold ramp1; rw [min_eq_right (by linarith [hs.1])]; norm_num
    fin_cases k
    · have h := hco (.inr (.inr (.inl (0, 1, ()))))
      have hv : skel M t s (.inr (.inr (.inl (0, 1, ())))) = -2 := by
        simp only [skel, hr1]; norm_num
      rw [hv] at h
      exact min_lt_of_right_lt (by
        change D.real.path.state s (.inr (.inr (.inl (0, 1, ())))) + 1 < 0
        linarith [(abs_le.mp h).2])
    · have h := hco (.inr (.inr (.inl (1, 1, ()))))
      have hv : skel M t s (.inr (.inr (.inl (1, 1, ())))) = -3 := by
        simp only [skel, hr1]; norm_num
      rw [hv] at h
      exact min_lt_of_right_lt (by
        change D.real.path.state s (.inr (.inr (.inl (1, 1, ())))) + 1 < 0
        linarith [(abs_le.mp h).2])
    · have h := hco (.inr (.inl 2))
      have hv : skel M t s (.inr (.inl 2)) = 1 / 10 := rfl
      rw [hv] at h
      exact min_lt_of_left_lt (by
        change D.real.path.state s (.inr (.inl 2)) - 1 / 5 < 0
        linarith [(abs_le.mp h).2])
  intro s hs
  funext k
  rw [D.pulse]
  have hsH : s.toNNReal ≤ H := Real.toNNReal_le_toNNReal hs.2
  rw [rawMode_single E.observed h0 h1 hsH k, Real.coe_toNNReal _ hs.1]
  change max (if s < ((if k = 0 then (0 : ℝ≥0) else 0 : ℝ≥0) : ℝ) then 1 else 0)
    (if k = 0 ∧ (0 : ℝ) ≤ s ∧ s < 0 + (mind m χ ς).pause true then 1 else 0) = qbar s k
  rw [mind_pause_attention, zero_add]
  unfold qbar
  have hns : ¬ s < ((if k = 0 then (0 : ℝ≥0) else 0 : ℝ≥0) : ℝ) := by
    split_ifs <;> simp [hs.1]
  simp only [hns, ↓reduceIte]
  by_cases hk : k = 0 <;> by_cases hs2 : s < 2 <;> simp [hk, hs2, hs.1]

/-- **The run follows the controlled path.** With positive probability the member's run
from section 6's state stays within `δ` of the controlled path through `t`, with the
controlled mode. -/
theorem skel_follow (hB : BrownianFiltration μ ℱ B)
    (hnull : ∀ s : Set Ω, μ s = 0 → MeasurableSet[ℱ 0] s) (hm : 0 < m) (hχ : 0 < χ)
    (hς : 0 < ς) (M : ℝ) (t : ℝ≥0) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1 / 20) :
    0 < μ {ω | ∀ s ∈ Icc (0 : ℝ) t,
      ‖(experiment hB hnull hm hχ hς infoEntry).observed.path () s.toNNReal ω - skel M t s‖
        < δ ∧ (experiment hB hnull hm hχ hς infoEntry).observed.rawMode s.toNNReal ω () =
          qbar s} := by
  set R : ℝ := |M| + 4
  set L : ℝ := (fullBoxLipschitz (mind m χ ς).drift (mind_regular hm hχ hς) 1 R : ℝ)
  set ζ : ℝ := δ / (2 * Real.exp (L * t))
  have hζ : 0 < ζ := by positivity
  set y : Coord → ℝ≥0 → ℝ := fun c s ↦ ctrl m χ ς M t s c / level χ ς c
  have hy : ∀ c, Continuous (y c) := fun c ↦
    ((ctrl_continuous hm hχ hς M t c).comp NNReal.continuous_coe).div_const _
  have hy0 : ∀ c, y c 0 = 0 := fun c ↦ by simp [y, ctrl_zero]
  set εc : Coord → ℝ := fun c ↦ ζ / (level χ ς c + 1)
  have hεc : ∀ c, 0 < εc c := fun c ↦ div_pos hζ (by linarith [level_nonneg hχ hς c])
  have htube := joint_brownian_translatedTube hB.brownian hB.joint_independent y hy hy0 t εc hεc
  apply htube.trans_le
  apply measure_mono_ae
  filter_upwards [draw_ae hB hnull hm hχ hς infoEntry t, common_source_version hB]
    with ω ⟨D⟩ hver hω
  set P := D.real.path
  have hdP : PhysicalCoefficientRegularity P.data := D.data ▸ mind_regular hm hχ hς
  have hL : (fullBoxLipschitz P.data hdP 1 R : ℝ) = L := by
    rw [fullBoxLipschitz_congr D.data hdP (mind_regular hm hχ hς)]
  have hPd : P.data = (mind m χ ς).drift := D.data
  have hPi : ∀ u, P.input u = input := D.input
  have hint : ∀ c, IntervalIntegrable
      (fun u ↦ assembledDrift P.data (P.input u) (qbar u) (skel M t u) c) volume 0 t := by
    intro c
    simp only [hPd, hPi]
    exact skelDrift_integrable hm hχ hς M t c 0 t
  have hres := controlled_transfer P hdP (t := t) (δ := δ) (ζ := ζ) (U := 1) (R := R)
    t.coe_nonneg hζ.le (skel M t) (skel_continuous M t) qbar qbar_binary
    (fun s c ↦ ctrl m χ ς M t s c) hint
    (by
      intro s _ c
      simp only [ctrl, skelDrift, hPd, hPi]
      ring)
    (by rw [D.state0, skel_zero]; rfl)
    (by
      intro s hs c
      have hsT : s.toNNReal ≤ t := Real.toNNReal_le_iff_le_coe.mpr hs.2
      rw [D.driver _ hsT, hver]
      have hnt : ∀ c : Coord, (∀ i l, c ≠ .inr (.inr (.inr (i, l)))) →
          |level χ ς c * B c s.toNNReal ω - ctrl m χ ς M t s c| ≤ ζ := by
        intro c hc
        have hlev : 0 < level χ ς c := level_pos hχ hς c hc
        have h := hω c _ hsT
        simp only [y, εc, Real.coe_toNNReal _ hs.1] at h
        rw [show level χ ς c * B c s.toNNReal ω - ctrl m χ ς M t s c =
          level χ ς c * (B c s.toNNReal ω - ctrl m χ ς M t s c / level χ ς c) by
            field_simp]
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
      · rw [ctrl_trace M t hs.1 k l]
        change |(0 : ℝ) * _ - 0| ≤ ζ
        simp [hζ.le])
    (fun s _ ↦ by rw [D.input]; exact_mod_cast input_norm)
    (fun s _ ↦ by have := skel_bound M t s; simp only [R]; linarith)
    (fun s _ i ↦ by
      change δ < xbar i
      have := xbar_pos i; linarith)
    (fun s _ i l ↦ skel_trace_nonneg M t s i l)
    (fun τ hτ hcl ↦ skel_mode hB hnull hm hχ hς M D hδ1 hτ.1 hcl)
    (by
      rw [hL]
      have he := Real.exp_pos (L * t)
      simp only [ζ]
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      nlinarith)
  intro s hs
  have h1 := hres.1 s hs
  have h2 := hres.2 s hs
  rw [D.state] at h1
  rw [D.pulse] at h2
  exact ⟨h1, h2⟩

end
end MindFormal.A761WidthSharpness
