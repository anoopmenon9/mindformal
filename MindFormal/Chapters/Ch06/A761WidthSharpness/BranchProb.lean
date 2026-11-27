import MindFormal.Chapters.Ch06.A761WidthSharpness.BranchEvents
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

/-! Probabilities for the two-branch limit. The bad set (some source leaves its bound, or
the sought source leaves its early band) has small probability, and off it every draw is a
good draw. The comparison events read only the sought source and the race only the two cue
value sources, so their joint probabilities factor; the race is the standard pair scaled by
`√d`; and the zero-target comparison's chance of reaching `1/5 - κ` decreases to `𝔉_t[0]`
as `κ ↓ 0` (a continuous path on a compact horizon attains its maximum). -/
namespace MindFormal.A761WidthSharpness
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology GroupsWorld CountableContinuationRepair
open MindFormal.DeterministicBrownianShift.Joint MindFormal.A699Shared
open scoped NNReal ENNReal

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} {B : Coord → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}

/-- Some source leaves `M`, the sought source leaves `K`, or the sought source leaves its
early band before `d`. -/
def badSet (hB : BrownianFiltration μ ℱ B) (χ K M : ℝ) (d : ℝ≥0) : Set Ω :=
  (⋃ c : Coord, {ω | M < ‖sourcePaths hB 1 ω c‖}) ∪ {ω | K < ‖sourcePaths hB 1 ω ci‖} ∪
    {ω | ∃ s : Icc (0 : ℝ≥0) 1, (s : ℝ≥0) ≤ d ∧ 1 / (40 * χ) < |sourcePaths hB 1 ω ci s|}

omit [IsProbabilityMeasure μ] in
theorem quiet_of_not_bad {χ K M : ℝ} (hχ : 0 < χ) {d : ℝ≥0} (hd1 : d ≤ 1)
    {ω : Ω} (h : ω ∉ badSet hB χ K M d) : Quiet hB χ K (M * d) d ω := by
  simp only [badSet, mem_union, mem_iUnion, mem_ofPred_eq, not_or, not_exists, not_lt,
    not_and] at h
  obtain ⟨⟨hall, hsought⟩, hearly⟩ := h
  have hp (c : Coord) (s : ℝ≥0) (hs : s ≤ 1) :
      |continuousSource hB c s ω| ≤ ‖sourcePaths hB 1 ω c‖ :=
    (sourcePaths hB 1 ω c).norm_coe_le_norm ⟨s, bot_le, hs⟩
  refine ⟨fun s hs c _ ↦ ?_, fun s hs ↦ (hp ci s hs).trans hsought, fun s hs ↦ ?_⟩
  · have := (hp c s hs).trans (hall c)
    nlinarith [NNReal.coe_nonneg d, abs_nonneg (continuousSource hB c s ω)]
  · have h1 := hearly ⟨s, bot_le, hs.trans hd1⟩ hs
    change |continuousSource hB ci s ω| ≤ 1 / (40 * χ) at h1
    rw [le_div_iff₀ (by positivity)] at h1
    nlinarith

omit [IsProbabilityMeasure μ] in
theorem early_measurable (χ : ℝ) (d : ℝ≥0) :
    MeasurableSet {ω | ∃ s : Icc (0 : ℝ≥0) 1, (s : ℝ≥0) ≤ d ∧
      1 / (40 * χ) < |sourcePaths hB 1 ω ci s|} := by
  have hclosed : IsClosed {w : C(Icc (0 : ℝ≥0) 1, ℝ) |
      ∀ s : Icc (0 : ℝ≥0) 1, (s : ℝ≥0) ≤ d → |w s| ≤ 1 / (40 * χ)} := by
    simp only [ofPred_forall]
    exact isClosed_iInter fun s ↦ isClosed_iInter fun _ ↦
      isClosed_le (continuous_abs.comp (continuous_eval_const s)) continuous_const
  have he : {ω | ∃ s : Icc (0 : ℝ≥0) 1, (s : ℝ≥0) ≤ d ∧
      1 / (40 * χ) < |sourcePaths hB 1 ω ci s|} = ((fun ω ↦ sourcePaths hB 1 ω ci) ⁻¹'
      {w : C(Icc (0 : ℝ≥0) 1, ℝ) | ∀ s : Icc (0 : ℝ≥0) 1, (s : ℝ≥0) ≤ d →
        |w s| ≤ 1 / (40 * χ)})ᶜ := by
    ext ω
    simp only [mem_ofPred_eq, mem_compl_iff, mem_preimage, not_forall, not_le, exists_prop]
  rw [he]
  exact (hclosed.measurableSet.preimage (sourcePath_measurable hB 1 ci)).compl

omit [IsProbabilityMeasure μ] in
/-- The bad set's probability is at most the sum of its parts. -/
theorem badSet_le (χ K M : ℝ) (d : ℝ≥0) {ε : ℝ}
    (hM : ∀ c : Coord, μ.real {ω | M < ‖sourcePaths hB 1 ω c‖} ≤ ε / 21)
    (hK : μ.real {ω | K < ‖sourcePaths hB 1 ω ci‖} ≤ ε)
    (he : μ.real {ω | ∃ s : Icc (0 : ℝ≥0) 1, (s : ℝ≥0) ≤ d ∧
      1 / (40 * χ) < |sourcePaths hB 1 ω ci s|} ≤ ε) :
    μ.real (badSet hB χ K M d) ≤ 3 * ε := by
  have h1 : μ.real (⋃ c : Coord, {ω | M < ‖sourcePaths hB 1 ω c‖}) ≤ ε := by
    refine (measureReal_iUnion_fintype_le _).trans ?_
    calc ∑ c : Coord, μ.real {ω | M < ‖sourcePaths hB 1 ω c‖}
        ≤ ∑ _c : Coord, ε / 21 := Finset.sum_le_sum fun c _ ↦ hM c
      _ = ε := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        have : Fintype.card Coord = 21 := by decide
        rw [this]; ring
  unfold badSet
  refine (measureReal_union_le _ _).trans ?_
  have h2 := measureReal_union_le (μ := μ) (⋃ c : Coord, {ω | M < ‖sourcePaths hB 1 ω c‖})
    {ω | K < ‖sourcePaths hB 1 ω ci‖}
  linarith

/-- An almost-sure inclusion off a bad set bounds probabilities. -/
theorem le_add_bad {X Y Bad : Set Ω} (h : ∀ᵐ ω ∂μ, ω ∈ X → ω ∉ Bad → ω ∈ Y) :
    μ.real X ≤ μ.real Y + μ.real Bad := by
  have hsub : X ≤ᵐ[μ] (Y ∪ Bad : Set Ω) := by
    filter_upwards [h] with ω hω hX
    by_cases hb : ω ∈ Bad
    · exact Or.inr hb
    · exact Or.inl (hω hX hb)
  exact (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hsub)).trans
    (measureReal_union_le _ _)

/-- The race probabilities. -/
theorem race_up {d : ℝ≥0} (hd : 0 < d) (c : ℝ) :
    μ.real {ω | c < raceGap hB d ω} = raceF (c / Real.sqrt d) :=
  source_race hB (a := vj) (b := vl) (by decide) hd c

theorem race_down {d : ℝ≥0} (hd : 0 < d) (c : ℝ) :
    μ.real {ω | raceGap hB d ω < -c} = raceF (c / Real.sqrt d) := by
  rw [← source_race hB (a := vl) (b := vj) (by decide) hd c]
  congr 1
  ext ω
  simp only [raceGap, mem_ofPred_eq]
  constructor <;> intro h <;> linarith

omit [IsProbabilityMeasure μ] in
theorem raceGap_measurable (d : ℝ≥0) : Measurable (raceGap hB d) :=
  (continuousSource_measurable hB vj d).sub (continuousSource_measurable hB vl d)

omit [IsProbabilityMeasure μ] in
/-- A comparison event and a race event are independent. -/
theorem comp_race_indep {t d : ℝ≥0} (hdt : d ≤ t) (T lv : ℝ) {R : Set ℝ}
    (hR : MeasurableSet R) :
    μ.real (compEvent hB χ t T lv ∩ (raceGap hB d) ⁻¹' R) =
      μ.real (compEvent hB χ t T lv) * μ.real ((raceGap hB d) ⁻¹' R) := by
  have hind := source_indep_pair (μ := μ) hB t (a := ci) (b := vj) (c := vl) (by decide)
    (by decide)
  let p : Icc (0 : ℝ≥0) t := ⟨d, bot_le, hdt⟩
  let G : C(Icc (0 : ℝ≥0) t, ℝ) × C(Icc (0 : ℝ≥0) t, ℝ) → ℝ := fun q ↦ q.1 p - q.2 p
  have hG : Measurable G :=
    ((ContinuousMap.measurable_eval p).comp measurable_fst).sub
      ((ContinuousMap.measurable_eval p).comp measurable_snd)
  have hS1 : MeasurableSet (compRead χ t T ⁻¹' hitSet t lv) :=
    (compRead_measurable χ t T) (hitSet_measurable t lv)
  have hrace : (raceGap hB d) ⁻¹' R =
      (fun ω ↦ (sourcePaths hB t ω vj, sourcePaths hB t ω vl)) ⁻¹' (G ⁻¹' R) := rfl
  have h := hind.measure_inter_preimage_eq_mul _ _ hS1 (hG hR)
  rw [hrace]
  simp only [measureReal_def]
  change (μ ((fun ω ↦ sourcePaths hB t ω ci) ⁻¹' (compRead χ t T ⁻¹' hitSet t lv) ∩
    (fun ω ↦ (sourcePaths hB t ω vj, sourcePaths hB t ω vl)) ⁻¹' (G ⁻¹' R))).toReal = _
  rw [h, ENNReal.toReal_mul]
  rfl

/-- The zero-target comparison reaching `1/5 - κ` decreases to `𝔉_t[0]`. -/
theorem zero_level_cont (t : ℝ≥0) {ε : ℝ} (hε : 0 < ε) :
    ∃ κ > 0, μ.real (compEvent hB χ t 0 (1 / 5 - κ)) ≤ passageF hB χ t 0 + ε := by
  set A : ℕ → Set Ω := fun n ↦ compEvent hB χ t 0 (1 / 5 - 1 / ((n : ℝ) + 1))
  have hanti : Antitone A := by
    intro k l hkl ω ⟨s, hs⟩
    refine ⟨s, le_trans ?_ hs⟩
    have : 1 / ((l : ℝ) + 1) ≤ 1 / ((k : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hkl 1)
    linarith
  have hI : (⋂ n, A n) = compEvent hB χ t 0 (1 / 5) := by
    ext ω
    simp only [mem_iInter]
    constructor
    · intro h
      set x := compRead χ t 0 (sourcePaths hB t ω ci)
      have hne : (univ : Set (HorizonTime (t : ℝ))).Nonempty :=
        ⟨⟨0, le_rfl, t.coe_nonneg⟩, mem_univ _⟩
      have : CompactSpace (HorizonTime (t : ℝ)) := isCompact_iff_compactSpace.mp isCompact_Icc
      obtain ⟨s0, -, hmax⟩ := isCompact_univ.exists_isMaxOn hne x.continuous.continuousOn
      refine ⟨s0, ?_⟩
      by_contra hlt
      push Not at hlt
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hlt)
      obtain ⟨s, hs⟩ := h n
      have := isMaxOn_iff.mp hmax s (mem_univ _)
      change 1 / 5 - 1 / ((n : ℝ) + 1) ≤ x s at hs
      linarith
    · intro h n
      obtain ⟨s, hs⟩ := h
      exact ⟨s, le_trans (by linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]) hs⟩
  have hlim := tendsto_measure_iInter_atTop (μ := μ)
    (fun n ↦ (compEvent_measurable (hB := hB) χ t 0 _).nullMeasurableSet) hanti
    ⟨0, measure_ne_top _ _⟩
  rw [hI] at hlim
  have hr := (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp hlim
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hr) ε hε
  have h1 := hN N le_rfl
  simp only [Function.comp_apply, Real.dist_eq] at h1
  refine ⟨1 / ((N : ℝ) + 1), by positivity, ?_⟩
  rw [passageF_eq]
  change μ.real (A N) ≤ μ.real (compEvent hB χ t 0 (1 / 5)) + ε
  have h2 : μ.real (A N) - μ.real (compEvent hB χ t 0 (1 / 5)) < ε := (abs_lt.mp h1).2
  linarith

omit [IsProbabilityMeasure μ] in
theorem compEvent_level_mono (t : ℝ≥0) (T : ℝ) {lv lv' : ℝ} (h : lv' ≤ lv) :
    compEvent hB χ t T lv ⊆ compEvent hB χ t T lv' := by
  rintro ω ⟨s, hs⟩
  exact ⟨s, h.trans hs⟩

/-- The ratio of two quantities near `F/2` and `1/2` is near `F`. -/
theorem ratio_close {F N W ε : ℝ} (hF0 : 0 ≤ F) (hF1 : F ≤ 1) (hε : 0 ≤ ε)
    (hε1 : ε ≤ 1 / 100) (hW : |W - 1 / 2| ≤ 4 * ε) (hN : |N - F / 2| ≤ 5 * ε) :
    |N / W - F| ≤ 20 * ε := by
  have hWpos : 46 / 100 ≤ W := by linarith [(abs_le.mp hW).1]
  have hW0 : 0 < W := by linarith
  rw [show N / W - F = (N - F * W) / W by field_simp, abs_div, abs_of_pos hW0,
    div_le_iff₀ hW0]
  have h1 : |N - F * W| ≤ |N - F / 2| + F * |W - 1 / 2| := by
    rw [show N - F * W = (N - F / 2) - F * (W - 1 / 2) by ring]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_of_nonneg hF0]
  have h2 : F * |W - 1 / 2| ≤ 4 * ε := by nlinarith [abs_nonneg (W - 1 / 2)]
  nlinarith

end
end MindFormal.A761WidthSharpness
