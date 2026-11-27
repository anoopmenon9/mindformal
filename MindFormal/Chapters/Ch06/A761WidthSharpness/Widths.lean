import MindFormal.Chapters.Ch06.A761WidthSharpness.SkeletonRun
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

/-! The widths: from section 6's informative state, at every positive deadline `t`, the sought
content's complete target is exactly zero on an event of positive probability and above
`9/10 - η` (for any `η > 0`) on another, the sought activity staying below the bar `1/5`
through `t` on both. So the exact lower and upper target bounds over all noise realizations
of histories not yet hitting are `0` and `1 - g = 9/10`, immediately after the current time
as at every later one. The controlled path drives the sought content's incoming link from
`j` to `-3` (its raw input `1 - 3 < 0`) or to `2/η + 2` (its share `J/(1+J)` with every cue
raw input negative). -/
namespace MindFormal.A761WidthSharpness
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld CountableContinuationRepair
open scoped NNReal BigOperators

theorem prod_close {a a' b b' δ : ℝ} (ha : |a - a'| ≤ δ) (hb : |b - b'| ≤ δ) (hb' : |b'| ≤ 1)
    (hδ : 0 ≤ δ) : |a * b - a' * b'| ≤ δ * (1 + δ) + |a'| * δ := by
  have hb1 : |b| ≤ 1 + δ := by
    have := abs_sub_abs_le_abs_sub b b'; linarith
  rw [show a * b - a' * b' = (a - a') * b + a' * (b - b') by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  exact add_le_add (mul_le_mul ha hb1 (abs_nonneg _) hδ)
    (mul_le_mul_of_nonneg_left hb (abs_nonneg _))

theorem ramp_self {t : ℝ} (ht : 0 < t) : ramp t t = 1 := by
  unfold ramp; rw [div_self ht.ne', min_self]; norm_num

/-- A row of links times activities near the controlled path at the deadline. -/
theorem row_close {M t δ : ℝ} (_ht : 0 < t) (hδ : 0 ≤ δ) (z : State)
    (hz : ∀ c, |z c - skel M t t c| ≤ δ) (k : Fin 3) (A : ℝ)
    (hA : ∀ l, |skel M t t (.inl (k, l))| ≤ A) :
    |∑ l, mindRelation z k l * mindActivity z l -
      ∑ l, skel M t t (.inl (k, l)) * xbar l| ≤ 3 * (δ * (1 + δ) + A * δ) := by
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ l, |mindRelation z k l * mindActivity z l - skel M t t (.inl (k, l)) * xbar l|
      ≤ ∑ _l : Fin 3, (δ * (1 + δ) + A * δ) := Finset.sum_le_sum fun l _ ↦ by
        have hx : |xbar l| ≤ 1 := by
          have := xbar_pos l; rw [abs_of_pos (by linarith)]; exact this.2
        refine (prod_close (hz (.inl (k, l))) (hz (.inr (.inl l))) hx hδ).trans ?_
        have := mul_le_mul_of_nonneg_right (hA l) hδ
        linarith
    _ = 3 * (δ * (1 + δ) + A * δ) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; norm_num

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} [ℱ.IsRightContinuous] {B : Coord → ℝ≥0 → Ω → ℝ}
  {m χ ς : ℝ}

/-- On the event following the controlled path: no hit through `t`, and the actual target at
`t` is the target of a state within `δ` of the controlled path, at the controlled mode. -/
theorem follow_reads (hB : BrownianFiltration μ ℱ B)
    (hnull : ∀ s : Set Ω, μ s = 0 → MeasurableSet[ℱ 0] s) (hm : 0 < m) (hχ : 0 < χ)
    (hς : 0 < ς) (M : ℝ) (t : ℝ≥0) {δ : ℝ} (hδ1 : δ < 1 / 20) {ω : Ω}
    (h : ∀ s ∈ Icc (0 : ℝ) t,
      ‖(experiment hB hnull hm hχ hς infoEntry).observed.path () s.toNNReal ω - skel M t s‖
        < δ ∧ (experiment hB hnull hm hχ hς infoEntry).observed.rawMode s.toNNReal ω () =
          qbar s) :
    (∀ s : ℝ≥0, s ≤ t → GivenCompleteHistory.activity
      (experiment hB hnull hm hχ hς infoEntry).observed () s ω 2 < 1 / 5) ∧
    GivenCompleteHistory.target (experiment hB hnull hm hχ hς infoEntry).observed () t ω 2 =
      normalizedTarget 1 (1 / 10) (assembledInputs (mind m χ ς).drift input (qbar t)
        ((experiment hB hnull hm hχ hς infoEntry).observed.path () t ω)) 2 ∧
    ∀ c, |(experiment hB hnull hm hχ hς infoEntry).observed.path () t ω c - skel M t t c| ≤ δ := by
  refine ⟨fun s hs ↦ ?_, ?_, fun c ↦ ?_⟩
  · have hh := (h s ⟨s.coe_nonneg, by exact_mod_cast hs⟩).1
    rw [Real.toNNReal_coe] at hh
    have hc := (norm_le_pi_norm _ (.inr (.inl 2) : Coord)).trans hh.le
    change |_ - (1 / 10 : ℝ)| ≤ δ at hc
    change mindActivity _ 2 < 1 / 5
    have := (abs_le.mp hc).2
    change _ - 1 / 10 ≤ δ at this
    unfold mindActivity
    linarith
  · have hq := (h t ⟨t.coe_nonneg, le_rfl⟩).2
    rw [Real.toNNReal_coe] at hq
    unfold GivenCompleteHistory.target GivenCompleteHistory.support
    rw [hq]
    change normalizedTarget (mind m χ ς).activity.σ (mind m χ ς).activity.g
      (assembledInputs (mind m χ ς).drift input (qbar t) _) 2 = _
    rw [mind_σ, mind_g]
  · have hh := (h t ⟨t.coe_nonneg, le_rfl⟩).1
    rw [Real.toNNReal_coe] at hh
    exact (norm_le_pi_norm _ c).trans hh.le

/-- **Zero target.** -/
theorem width_zero (hB : BrownianFiltration μ ℱ B)
    (hnull : ∀ s : Set Ω, μ s = 0 → MeasurableSet[ℱ 0] s) (hm : 0 < m) (hχ : 0 < χ)
    (hς : 0 < ς) {t : ℝ≥0} (ht : 0 < t) :
    0 < μ {ω | (∀ s : ℝ≥0, s ≤ t → GivenCompleteHistory.activity
      (experiment hB hnull hm hχ hς infoEntry).observed () s ω 2 < 1 / 5) ∧
      GivenCompleteHistory.target (experiment hB hnull hm hχ hς infoEntry).observed () t ω 2 =
        0} := by
  have hδ : (0 : ℝ) < 1 / 40 := by norm_num
  apply (skel_follow hB hnull hm hχ hς (-3) t hδ (by norm_num)).trans_le
  apply measure_mono
  intro ω hω
  obtain ⟨hno, htar, hz⟩ := follow_reads hB hnull hm hχ hς (-3) t (by norm_num) hω
  refine ⟨hno, ?_⟩
  rw [htar]
  have ht' : (0 : ℝ) < t := ht
  set z := (experiment hB hnull hm hχ hς infoEntry).observed.path () t ω
  have hrow := row_close ht' hδ.le z hz 2 3 (fun l ↦ by
    fin_cases l <;> simp [skel, ramp_self ht'])
  have hsk : ∑ l, skel (-3) t t (.inl (2, l)) * xbar l = -3 := by
    simp [Fin.sum_univ_three, skel, ramp_self ht', xbar]
  rw [hsk] at hrow
  have hneg : drive (input 2) (qbar t 2) (mindValue z 2) +
      ∑ l, mindRelation z 2 l * mindActivity z l < 0 := by
    have hd : drive (input 2) (qbar t 2) (mindValue z 2) = 1 := by
      simp [drive, input, qbar]
    rw [hd]
    have := (abs_le.mp hrow).2
    linarith
  unfold normalizedTarget
  rw [inputs_eq, max_eq_right hneg.le]
  simp only [zero_div, zero_sub]
  norm_num

/-- **Target near `1 - g`.** -/
theorem width_high (hB : BrownianFiltration μ ℱ B)
    (hnull : ∀ s : Set Ω, μ s = 0 → MeasurableSet[ℱ 0] s) (hm : 0 < m) (hχ : 0 < χ)
    (hς : 0 < ς) {t : ℝ≥0} (ht : 0 < t) {η : ℝ} (hη : 0 < η) :
    0 < μ {ω | (∀ s : ℝ≥0, s ≤ t → GivenCompleteHistory.activity
      (experiment hB hnull hm hχ hς infoEntry).observed () s ω 2 < 1 / 5) ∧
      9 / 10 - η < GivenCompleteHistory.target
        (experiment hB hnull hm hχ hς infoEntry).observed () t ω 2} := by
  set M : ℝ := 2 / η + 2
  have hM : 0 < M := by positivity
  have hδ : (0 : ℝ) < 1 / 40 := by norm_num
  apply (skel_follow hB hnull hm hχ hς M t hδ (by norm_num)).trans_le
  apply measure_mono
  intro ω hω
  obtain ⟨hno, htar, hz⟩ := follow_reads hB hnull hm hχ hς M t (by norm_num) hω
  refine ⟨hno, ?_⟩
  rw [htar]
  have ht' : (0 : ℝ) < t := ht
  set z := (experiment hB hnull hm hχ hς infoEntry).observed.path () t ω
  -- the sought row
  have hrow2 := row_close ht' hδ.le z hz 2 M (fun l ↦ by
    fin_cases l <;> simp [skel, ramp_self ht', abs_of_pos hM, hM.le])
  have hsk2 : ∑ l, skel M t t (.inl (2, l)) * xbar l = M := by
    simp [Fin.sum_univ_three, skel, ramp_self ht', xbar]
  rw [hsk2] at hrow2
  -- the cue rows
  have hcue (k : Fin 3) (hk : k ≠ 2) :
      |∑ l, mindRelation z k l * mindActivity z l - (-(21 / 10))| ≤
        3 * (1 / 40 * (1 + 1 / 40) + 1 * (1 / 40)) := by
    have h := row_close ht' hδ.le z hz k 1 (fun l ↦ by
      fin_cases k <;> fin_cases l <;> simp_all [skel, ramp_self ht'])
    have hsk : ∑ l, skel M t t (.inl (k, l)) * xbar l = -(21 / 10) := by
      fin_cases k <;> simp_all [Fin.sum_univ_three, skel, ramp_self ht', xbar] <;> norm_num
    rwa [hsk] at h
  have hv00 : |mindValue z 0 0 ()| ≤ 1 / 40 := by
    have h := hz (.inr (.inr (.inl (0, 0, ()))))
    have hs : skel M t t (.inr (.inr (.inl (0, 0, ())))) = 0 := by simp [skel]
    rw [hs, sub_zero] at h
    exact h
  set J := assembledInputs (mind m χ ς).drift input (qbar t) z
  have hJ0 : J 0 = 0 := by
    change assembledInputs _ _ _ _ 0 = 0
    rw [inputs_eq]
    apply max_eq_right
    have hd : drive (input 0) (qbar t 0) (mindValue z 0) ≤ 1 / 10 + 20 * (1 / 40) := by
      have hq : qbar t 0 ≤ 1 := by unfold qbar; split_ifs <;> norm_num
      have hq0 : 0 ≤ qbar t 0 := by unfold qbar; split_ifs <;> norm_num
      have hs := (sat_le_abs (mindValue z 0 0 ())).trans hv00
      have hsn := sat_nonneg (mindValue z 0 0 ())
      simp only [drive, input]
      norm_num
      nlinarith
    have := (abs_le.mp (hcue 0 (by decide))).2
    linarith
  have hJ1 : J 1 = 0 := by
    change assembledInputs _ _ _ _ 1 = 0
    rw [inputs_eq]
    apply max_eq_right
    have hd : drive (input 1) (qbar t 1) (mindValue z 1) = 0 := by
      simp [drive, input, qbar]
    have := (abs_le.mp (hcue 1 (by decide))).2
    linarith
  have hJ2 : 1 / η ≤ J 2 := by
    change _ ≤ assembledInputs _ _ _ _ 2
    rw [inputs_eq]
    refine le_trans ?_ (le_max_left _ _)
    have hd : drive (input 2) (qbar t 2) (mindValue z 2) = 1 := by
      simp [drive, input, qbar]
    rw [hd]
    have h1 := (abs_le.mp hrow2).1
    have hinv : 0 < 1 / η := one_div_pos.mpr hη
    have hMe : M = 2 * (1 / η) + 2 := by simp only [M]; ring
    rw [hMe] at h1
    nlinarith
  have hJ2pos : 0 < J 2 := lt_of_lt_of_le (one_div_pos.mpr hη) hJ2
  unfold normalizedTarget pool
  rw [Fin.sum_univ_three, hJ0, hJ1]
  refine lt_of_lt_of_le ?_ (le_max_left _ _)
  have hden : 0 < (1 : ℝ) + (0 + 0 + J 2) := by linarith
  rw [show J 2 / (1 + (0 + 0 + J 2)) - 1 / 10 = 9 / 10 - 1 / (1 + J 2) by
    field_simp; ring]
  have : 1 / (1 + J 2) < η := by
    rw [div_lt_iff₀ (by linarith)]
    have h2 : 1 ≤ η * J 2 := by
      have := mul_le_mul_of_nonneg_left hJ2 hη.le
      rwa [mul_one_div_cancel hη.ne'] at this
    nlinarith
  linarith

end
end MindFormal.A761WidthSharpness
