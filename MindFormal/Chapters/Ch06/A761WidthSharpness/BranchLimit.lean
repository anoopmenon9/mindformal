import MindFormal.Chapters.Ch06.A761WidthSharpness.BranchProb
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

/-! (SE23), the two-branch limit. Keep the sought activity norm `χ > 0` fixed, let every other
innovation norm be `d`, the gain and learning rate `d³`, and the residual `j`-pulse `d`. As
`d ↓ 0`, each cue wins the release at `d` with probability tending to `1/2`; conditional on
`j` winning, the sought content's chance of awareness by `t ∈ (0, 1]` tends to `𝔉_t[79/210]`,
and conditional on `ℓ` winning to `𝔉_t[0]`; the unconditional chance tends to their equally
weighted mixture. -/
namespace MindFormal.A761WidthSharpness
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology GroupsWorld CountableContinuationRepair
open MindFormal.DeterministicBrownianShift.Joint MindFormal.A699Shared
open scoped NNReal ENNReal

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} [ℱ.IsRightContinuous] {B : Coord → ℝ≥0 → Ω → ℝ}

omit [ℱ.IsRightContinuous] in
theorem passageF_mem (hB : BrownianFiltration μ ℱ B) (χ : ℝ) (t : ℝ≥0) (T : ℝ) :
    0 ≤ passageF hB χ t T ∧ passageF hB χ t T ≤ 1 :=
  ⟨measureReal_nonneg, measureReal_le_one⟩

theorem prod_lo {a p F ε : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (haF : F - ε ≤ a)
    (hp : 1 / 2 - ε ≤ p) (hε : 0 ≤ ε) : F / 2 - 3 / 2 * ε ≤ a * p := by
  have h1 : a * (1 / 2 - ε) ≤ a * p := mul_le_mul_of_nonneg_left hp ha0
  have h2 : a * ε ≤ ε := by nlinarith
  linarith

theorem prod_hi {a q F ε : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (haF : a ≤ F + ε)
    (hq : q ≤ 1 / 2 + ε) (hε : 0 ≤ ε) : a * q ≤ F / 2 + 3 / 2 * ε := by
  have h1 : a * q ≤ a * (1 / 2 + ε) := mul_le_mul_of_nonneg_left hq ha0
  have h2 : a * ε ≤ ε := by nlinarith
  linarith

/-- The real-number conclusion of the two-branch estimate. -/
theorem branch_numeric {pU pD pB Wj Wl Hj Hl H aL aU a0 Fs F0 ε η : ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1 / 100) (hεη : ε ≤ η / 100)
    (hFs0 : 0 ≤ Fs) (hFs1 : Fs ≤ 1) (hF00 : 0 ≤ F0) (hF01 : F0 ≤ 1)
    (hpU : |pU - 1 / 2| ≤ ε) (hpD : |pD - 1 / 2| ≤ ε) (hpB : pB ≤ 3 * ε)
    (i1 : pU ≤ Wj + pB) (i2 : pD ≤ Wl + pB) (i3 : Wj ≤ (1 - pD) + pB) (i4 : Wl ≤ (1 - pU) + pB)
    (i5 : aL * pU ≤ Hj + pB) (i6 : Hj ≤ aU * (1 - pD) + pB)
    (i7 : F0 * pD ≤ Hl + pB) (i8 : Hl ≤ a0 * (1 - pU) + pB)
    (i9 : H ≤ Hj + Hl + (1 - pU - pD) + pB) (i10 : aL * pU + F0 * pD ≤ H + pB)
    (haL : |aL - Fs| < ε) (haU : |aU - Fs| < ε) (haL0 : 0 ≤ aL) (haL1 : aL ≤ 1)
    (haU0 : 0 ≤ aU) (haU1 : aU ≤ 1) (ha00 : 0 ≤ a0) (ha01 : a0 ≤ 1) (ha0 : a0 ≤ F0 + ε) :
    |Wj - 1 / 2| < η ∧ |Wl - 1 / 2| < η ∧ |Hj / Wj - Fs| < η ∧ |Hl / Wl - F0| < η ∧
      |H - (Fs + F0) / 2| < η := by
  obtain ⟨hpU1, hpU2⟩ := abs_le.mp hpU
  obtain ⟨hpD1, hpD2⟩ := abs_le.mp hpD
  obtain ⟨haL1', haL2'⟩ := abs_lt.mp haL
  obtain ⟨haU1', haU2'⟩ := abs_lt.mp haU
  have bWj : |Wj - 1 / 2| ≤ 4 * ε := by rw [abs_le]; constructor <;> linarith
  have bWl : |Wl - 1 / 2| ≤ 4 * ε := by rw [abs_le]; constructor <;> linarith
  have hLlo := prod_lo haL0 haL1 (F := Fs) (p := pU) (by linarith) (by linarith) hε.le
  have hUhi := prod_hi haU0 haU1 (F := Fs) (q := 1 - pD) (by linarith) (by linarith) hε.le
  have h0lo := prod_lo hF00 hF01 (F := F0) (p := pD) (by linarith) (by linarith) hε.le
  have h0hi := prod_hi ha00 ha01 (F := F0) (q := 1 - pU) ha0 (by linarith) hε.le
  have bHj : |Hj - Fs / 2| ≤ 5 * ε := by rw [abs_le]; constructor <;> linarith
  have bHl : |Hl - F0 / 2| ≤ 5 * ε := by rw [abs_le]; constructor <;> linarith
  refine ⟨abs_lt.mpr ⟨by linarith [(abs_le.mp bWj).1], by linarith [(abs_le.mp bWj).2]⟩,
    abs_lt.mpr ⟨by linarith [(abs_le.mp bWl).1], by linarith [(abs_le.mp bWl).2]⟩,
    (ratio_close hFs0 hFs1 hε.le hε1 bWj bHj).trans_lt (by linarith),
    (ratio_close hF00 hF01 hε.le hε1 bWl bHl).trans_lt (by linarith), ?_⟩
  rw [abs_lt]; constructor <;> linarith [(abs_le.mp bHj).1, (abs_le.mp bHj).2,
    (abs_le.mp bHl).1, (abs_le.mp bHl).2]

/-- **(SE23).** -/
theorem branch_limit (hB : BrownianFiltration μ ℱ B)
    (hnull : ∀ s : Set Ω, μ s = 0 → MeasurableSet[ℱ 0] s) {χ : ℝ} (hχ : 0 < χ)
    {t : ℝ≥0} (ht0 : 0 < t) (ht1 : t ≤ 1) {η : ℝ} (hη : 0 < η) :
    ∃ d₀ : ℝ≥0, 0 < d₀ ∧ ∀ d : ℝ≥0, ∀ hd : 0 < d, d < d₀ →
      |μ.real (winEvent hB hnull hχ d hd 0) - 1 / 2| < η ∧
      |μ.real (winEvent hB hnull hχ d hd 1) - 1 / 2| < η ∧
      |μ.real (hitEvent hB hnull hχ d hd t ∩ winEvent hB hnull hχ d hd 0) /
          μ.real (winEvent hB hnull hχ d hd 0) - passageF hB χ t (79 / 210)| < η ∧
      |μ.real (hitEvent hB hnull hχ d hd t ∩ winEvent hB hnull hχ d hd 1) /
          μ.real (winEvent hB hnull hχ d hd 1) - passageF hB χ t 0| < η ∧
      |μ.real (hitEvent hB hnull hχ d hd t) -
          (passageF hB χ t (79 / 210) + passageF hB χ t 0) / 2| < η := by
  set ε : ℝ := min (η / 100) (1 / 100) with hεdef
  have hε : 0 < ε := lt_min (by positivity) (by norm_num)
  have hε1 : ε ≤ 1 / 100 := min_le_right _ _
  have hεη : ε ≤ η / 100 := min_le_left _ _
  set Fs := passageF hB χ t (79 / 210)
  set F0 := passageF hB χ t 0
  have hFs := passageF_mem hB χ t (79 / 210)
  have hF0 := passageF_mem hB χ t 0
  -- target continuity of 𝔉 at 79/210
  obtain ⟨δ0, hδ0, hcont⟩ := Metric.continuous_iff.mp
    (sourcePassage_continuous (soughtGround hB) t 1 hχ.ne' (x0 := 1 / 10) (by norm_num)
      (1 / 5)) (79 / 210) ε hε
  -- the zero-target comparison's level continuity
  obtain ⟨κ0, hκ0, hlev⟩ := zero_level_cont (hB := hB) (χ := χ) t hε
  -- the sought source's bound
  obtain ⟨K, hK, hKp⟩ := source_bounded hB 1 ci hε
  -- every source's bound
  have hε21 : 0 < ε / 21 := by positivity
  choose Kc hKc hKcp using fun c : Coord ↦ source_bounded hB 1 c hε21
  set M := ∑ c, Kc c
  have hMpos : 0 < M := Finset.sum_pos (fun c _ ↦ hKc c) Finset.univ_nonempty
  have hMc : ∀ c, μ.real {ω | M < ‖sourcePaths hB 1 ω c‖} ≤ ε / 21 := fun c ↦
    (measureReal_mono fun ω (hω : M < _) ↦ lt_of_le_of_lt
      (Finset.single_le_sum (fun c _ ↦ (hKc c).le) (Finset.mem_univ c)) hω).trans (hKcp c)
  -- the sought source's early band
  obtain ⟨δe, hδe, -, hearly⟩ := source_start hB 1 one_pos ci (r := 1 / (40 * χ))
    (by positivity) hε
  -- the race near zero
  obtain ⟨κr, hκr, hrace⟩ := raceF_near_zero hε
  set X := boxX χ K
  set C := boxC χ K
  have hC := boxC_nonneg hχ.le hK.le
  -- choose d₀
  have hev : ∀ᶠ x in 𝓝 (0 : ℝ), x < 1 / 20 ∧ M * x < 1 / 8 ∧ x ^ 3 * C + M * x < 1 / 2 ∧
      (x ^ 3 * C + M * x) * (20 + 30 * X) < 2 ∧ (x ^ 3 * C + M * x) * (20 + 9 * X) < δ0 ∧
      9 / 5 * x < κ0 ∧ x < (δe : ℝ) ∧ x < (t : ℝ) ∧ 4 * C ^ 2 * x ^ 4 < κr ^ 2 := by
    have e1 : ∀ᶠ x in 𝓝 (0 : ℝ), x < 1 / 20 := eventually_lt_nhds (by norm_num)
    have e2 : ∀ᶠ x in 𝓝 (0 : ℝ), M * x < 1 / 8 :=
      (by fun_prop : Continuous fun x : ℝ ↦ M * x).continuousAt.eventually_lt
        continuousAt_const (by simp)
    have e3 : ∀ᶠ x in 𝓝 (0 : ℝ), x ^ 3 * C + M * x < 1 / 2 :=
      (by fun_prop : Continuous fun x : ℝ ↦ x ^ 3 * C + M * x).continuousAt.eventually_lt
        continuousAt_const (by simp)
    have e4 : ∀ᶠ x in 𝓝 (0 : ℝ), (x ^ 3 * C + M * x) * (20 + 30 * X) < 2 :=
      (by fun_prop : Continuous fun x : ℝ ↦ (x ^ 3 * C + M * x) * (20 + 30 * X)).continuousAt
        |>.eventually_lt continuousAt_const (by simp)
    have e5 : ∀ᶠ x in 𝓝 (0 : ℝ), (x ^ 3 * C + M * x) * (20 + 9 * X) < δ0 :=
      (by fun_prop : Continuous fun x : ℝ ↦ (x ^ 3 * C + M * x) * (20 + 9 * X)).continuousAt
        |>.eventually_lt continuousAt_const (by simpa using hδ0)
    have e6 : ∀ᶠ x in 𝓝 (0 : ℝ), 9 / 5 * x < κ0 :=
      (by fun_prop : Continuous fun x : ℝ ↦ 9 / 5 * x).continuousAt.eventually_lt
        continuousAt_const (by simpa using hκ0)
    have e7 : ∀ᶠ x in 𝓝 (0 : ℝ), x < (δe : ℝ) := eventually_lt_nhds (by exact_mod_cast hδe)
    have e8 : ∀ᶠ x in 𝓝 (0 : ℝ), x < (t : ℝ) := eventually_lt_nhds (by exact_mod_cast ht0)
    have e9 : ∀ᶠ x in 𝓝 (0 : ℝ), 4 * C ^ 2 * x ^ 4 < κr ^ 2 :=
      (by fun_prop : Continuous fun x : ℝ ↦ 4 * C ^ 2 * x ^ 4).continuousAt.eventually_lt
        continuousAt_const (by simpa using pow_pos hκr 2)
    filter_upwards [e1, e2, e3, e4, e5, e6, e7, e8, e9] with x h1 h2 h3 h4 h5 h6 h7 h8 h9
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp hev
  refine ⟨⟨r, hr.le⟩, by exact_mod_cast hr, fun d hd hdr ↦ ?_⟩
  have hdr' : (d : ℝ) < r := by exact_mod_cast hdr
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9⟩ := hball (by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (NNReal.coe_nonneg d)]; exact hdr')
  have hdpos : (0 : ℝ) < d := NNReal.coe_pos.mpr hd
  have hd1 : d ≤ 1 := by
    have : (d : ℝ) ≤ 1 := by linarith
    exact_mod_cast this
  have hdt : d ≤ t := by exact_mod_cast c8.le
  -- the constants
  have S : Small χ K (M * d) d :=
    ⟨hχ, hK, by positivity, c2.le, hd, c1.le, c3, c4⟩
  set Wj := winEvent hB hnull hχ d hd 0
  set Wl := winEvent hB hnull hχ d hd 1
  set Hit := hitEvent hB hnull hχ d hd t
  set Bad := badSet hB χ K M d
  have hBad : μ.real Bad ≤ 3 * ε :=
    badSet_le χ K M d hMc hKp (hearly d (by exact_mod_cast c7.le))
  set c' : ℝ := 2 * ((d : ℝ) ^ 3 * C)
  have hc' : 0 ≤ c' := by positivity
  set Up := {ω | c' < raceGap hB d ω}
  set Dn := {ω | raceGap hB d ω < -c'}
  have hUpm : MeasurableSet Up := measurableSet_lt measurable_const (raceGap_measurable d)
  have hDnm : MeasurableSet Dn := measurableSet_lt (raceGap_measurable d) measurable_const
  -- the race probabilities
  have hκ : |c' / Real.sqrt d| ≤ κr := by
    have hsq : 0 < Real.sqrt d := Real.sqrt_pos.mpr hdpos
    rw [abs_of_nonneg (by positivity), div_le_iff₀ hsq]
    rw [show κr * Real.sqrt d = Real.sqrt (κr ^ 2 * d) by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hκr.le]]
    apply Real.le_sqrt_of_sq_le
    have hd4 : (d : ℝ) ^ 5 ≤ (d : ℝ) ^ 4 :=
      pow_le_pow_of_le_one hdpos.le (by linarith) (by norm_num)
    have : c' ^ 2 = 4 * C ^ 2 * (d : ℝ) ^ 6 := by simp only [c']; ring
    rw [this]
    nlinarith [mul_le_mul_of_nonneg_left hd4 (by positivity : (0 : ℝ) ≤ 4 * C ^ 2)]
  have hpU : |μ.real Up - 1 / 2| ≤ ε := by rw [race_up hd]; exact hrace _ hκ
  have hpD : |μ.real Dn - 1 / 2| ≤ ε := by rw [race_down hd]; exact hrace _ hκ
  have hUD : Disjoint Up Dn := by
    rw [Set.disjoint_left]; intro ω h1 h2
    simp only [Up, Dn, mem_ofPred_eq] at h1 h2; linarith
  -- the comparison events
  set δ := S.wbar * (20 + 9 * X)
  have hδ : δ < δ0 := c5
  have hδ0' : 0 ≤ δ := mul_nonneg S.wbar_nonneg (by unfold X boxX; positivity)
  have haL : |passageF hB χ t (79 / 210 - δ) - Fs| < ε := by
    have := hcont (79 / 210 - δ) (by rw [Real.dist_eq]; rw [abs_lt]; constructor <;> linarith)
    rwa [Real.dist_eq] at this
  have haU : |passageF hB χ t (79 / 210 + δ) - Fs| < ε := by
    have := hcont (79 / 210 + δ) (by rw [Real.dist_eq]; rw [abs_lt]; constructor <;> linarith)
    rwa [Real.dist_eq] at this
  have ha0κ : μ.real (compEvent hB χ t 0 (1 / 5 - 9 / 5 * (d : ℝ))) ≤ F0 + ε :=
    (measureReal_mono (compEvent_level_mono t 0 (by linarith))).trans hlev
  have haL0 := passageF_mem hB χ t (79 / 210 - δ)
  have haU0 := passageF_mem hB χ t (79 / 210 + δ)
  -- the good draws
  have hdraw := draw_ae hB hnull (pow_pos hdpos 3) hχ hdpos (branchEntry d) 1
  have hQ : ∀ ω, ω ∉ Bad → Quiet hB χ K (M * d) d ω := fun ω h ↦ quiet_of_not_bad hχ hd1 h
  -- inclusions
  have i1 : μ.real Up ≤ μ.real Wj + μ.real Bad := le_add_bad (by
    filter_upwards [hdraw] with ω ⟨D⟩ hu hb
    exact up_wins S D (hQ ω hb) hu)
  have i2 : μ.real Dn ≤ μ.real Wl + μ.real Bad := le_add_bad (by
    filter_upwards [hdraw] with ω ⟨D⟩ hu hb
    exact down_wins S D (hQ ω hb) hu)
  have i3 : μ.real Wj ≤ μ.real Dnᶜ + μ.real Bad := le_add_bad (by
    filter_upwards [hdraw] with ω ⟨D⟩ hw hb hdn
    exact Set.disjoint_left.mp (win_disjoint hd) hw (down_wins S D (hQ ω hb) hdn))
  have i4 : μ.real Wl ≤ μ.real Upᶜ + μ.real Bad := le_add_bad (by
    filter_upwards [hdraw] with ω ⟨D⟩ hw hb hup
    exact Set.disjoint_left.mp (win_disjoint hd) (up_wins S D (hQ ω hb) hup) hw)
  have i5 : μ.real (compEvent hB χ t (79 / 210 - δ) (1 / 5) ∩ Up) ≤
      μ.real (Hit ∩ Wj) + μ.real Bad := le_add_bad (by
    filter_upwards [hdraw] with ω ⟨D⟩ ⟨hc, hu⟩ hb
    have hw := up_wins S D (hQ ω hb) hu
    exact ⟨j_hit_lower S D (hQ ω hb) ht1 hw hc, hw⟩)
  have i6 : μ.real (Hit ∩ Wj) ≤
      μ.real (compEvent hB χ t (79 / 210 + δ) (1 / 5) ∩ Dnᶜ) + μ.real Bad := le_add_bad (by
    filter_upwards [hdraw] with ω ⟨D⟩ ⟨hh, hw⟩ hb
    exact ⟨j_hit_upper S D (hQ ω hb) ht1 hw hh, fun hdn ↦
      Set.disjoint_left.mp (win_disjoint hd) hw (down_wins S D (hQ ω hb) hdn)⟩)
  have i7 : μ.real (compEvent hB χ t 0 (1 / 5) ∩ Dn) ≤ μ.real (Hit ∩ Wl) + μ.real Bad :=
    le_add_bad (by
      filter_upwards [hdraw] with ω ⟨D⟩ ⟨hc, hdn⟩ hb
      exact ⟨zero_hit_lower S D ht1 hc, down_wins S D (hQ ω hb) hdn⟩)
  have i8 : μ.real (Hit ∩ Wl) ≤
      μ.real (compEvent hB χ t 0 (1 / 5 - 9 / 5 * (d : ℝ)) ∩ Upᶜ) + μ.real Bad :=
    le_add_bad (by
      filter_upwards [hdraw] with ω ⟨D⟩ ⟨hh, hw⟩ hb
      exact ⟨l_hit_upper S D (hQ ω hb) ht1 hw hh, fun hup ↦
        Set.disjoint_left.mp (win_disjoint hd) (up_wins S D (hQ ω hb) hup) hw⟩)
  have i9 : μ.real Hit ≤ μ.real ((Hit ∩ Wj) ∪ (Hit ∩ Wl) ∪ (Up ∪ Dn)ᶜ) + μ.real Bad :=
    le_add_bad (by
      filter_upwards [hdraw] with ω ⟨D⟩ hh hb
      by_cases hu : ω ∈ Up
      · exact Or.inl (Or.inl ⟨hh, up_wins S D (hQ ω hb) hu⟩)
      · by_cases hdn : ω ∈ Dn
        · exact Or.inl (Or.inr ⟨hh, down_wins S D (hQ ω hb) hdn⟩)
        · exact Or.inr (fun h ↦ h.elim hu hdn))
  have i10 : μ.real ((compEvent hB χ t (79 / 210 - δ) (1 / 5) ∩ Up) ∪
      (compEvent hB χ t 0 (1 / 5) ∩ Dn)) ≤ μ.real Hit + μ.real Bad := le_add_bad (by
    filter_upwards [hdraw] with ω ⟨D⟩ h hb
    rcases h with ⟨hc, hu⟩ | ⟨hc, _⟩
    · exact j_hit_lower S D (hQ ω hb) ht1 (up_wins S D (hQ ω hb) hu) hc
    · exact zero_hit_lower S D ht1 hc)
  -- the factored probabilities
  have pL : μ.real (compEvent hB χ t (79 / 210 - δ) (1 / 5) ∩ Up) =
      passageF hB χ t (79 / 210 - δ) * μ.real Up :=
    comp_race_indep (χ := χ) hdt _ _ (measurableSet_Ioi (a := c'))
  have pU' : μ.real (compEvent hB χ t (79 / 210 + δ) (1 / 5) ∩ Dnᶜ) =
      passageF hB χ t (79 / 210 + δ) * μ.real Dnᶜ := by
    have := comp_race_indep (hB := hB) (χ := χ) hdt (79 / 210 + δ) (1 / 5)
      (measurableSet_Iio (a := -c')).compl
    exact this
  have p0 : μ.real (compEvent hB χ t 0 (1 / 5) ∩ Dn) = F0 * μ.real Dn :=
    comp_race_indep (χ := χ) hdt _ _ (measurableSet_Iio (a := -c'))
  have p0κ : μ.real (compEvent hB χ t 0 (1 / 5 - 9 / 5 * (d : ℝ)) ∩ Upᶜ) =
      μ.real (compEvent hB χ t 0 (1 / 5 - 9 / 5 * (d : ℝ))) * μ.real Upᶜ :=
    comp_race_indep (χ := χ) hdt _ _ (measurableSet_Ioi (a := c')).compl
  have hDc : μ.real Dnᶜ = 1 - μ.real Dn := by rw [measureReal_compl hDnm, probReal_univ]
  have hUc : μ.real Upᶜ = 1 - μ.real Up := by rw [measureReal_compl hUpm, probReal_univ]
  have hUDc : μ.real (Up ∪ Dn)ᶜ = 1 - μ.real Up - μ.real Dn := by
    rw [measureReal_compl (hUpm.union hDnm), measureReal_union hUD hDnm, probReal_univ]; ring
  have hsplit : μ.real ((compEvent hB χ t (79 / 210 - δ) (1 / 5) ∩ Up) ∪
      (compEvent hB χ t 0 (1 / 5) ∩ Dn)) =
      μ.real (compEvent hB χ t (79 / 210 - δ) (1 / 5) ∩ Up) +
        μ.real (compEvent hB χ t 0 (1 / 5) ∩ Dn) :=
    measureReal_union (hUD.mono inter_subset_right inter_subset_right)
      ((compEvent_measurable _ _ _ _).inter hDnm)
  have hunion := measureReal_union_le (μ := μ) ((Hit ∩ Wj) ∪ (Hit ∩ Wl)) (Up ∪ Dn)ᶜ
  have hunion2 := measureReal_union_le (μ := μ) (Hit ∩ Wj) (Hit ∩ Wl)
  have hW0 := measureReal_nonneg (μ := μ) (s := Up)
  have hA0κ := measureReal_nonneg (μ := μ) (s := compEvent hB χ t 0 (1 / 5 - 9 / 5 * (d : ℝ)))
  -- the numerical conclusion
  have i9' : μ.real Hit ≤ μ.real (Hit ∩ Wj) + μ.real (Hit ∩ Wl) +
      (1 - μ.real Up - μ.real Dn) + μ.real Bad := by
    rw [← hUDc]; linarith
  have i10' : passageF hB χ t (79 / 210 - δ) * μ.real Up + F0 * μ.real Dn ≤
      μ.real Hit + μ.real Bad := by
    rw [← pL, ← p0, ← hsplit]; exact i10
  exact branch_numeric hε hε1 hεη hFs.1 hFs.2 hF0.1 hF0.2 hpU hpD hBad i1 i2
    (by rw [← hDc]; exact i3) (by rw [← hUc]; exact i4) (by rw [← pL]; exact i5)
    (by rw [← hDc, ← pU']; exact i6) (by rw [← p0]; exact i7) (by rw [← hUc, ← p0κ]; exact i8)
    i9' i10' haL haU haL0.1 haL0.2 haU0.1 haU0.2 measureReal_nonneg measureReal_le_one ha0κ
end
end MindFormal.A761WidthSharpness
