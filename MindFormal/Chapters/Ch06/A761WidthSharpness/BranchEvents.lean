import MindFormal.Chapters.Ch06.A761WidthSharpness.BranchTarget
import MindFormal.Tools.A761WidthSharpness.Tails
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

/-! The two-branch events on one good draw. The cue `j` wins at `d` when the two cue value
sources differ by more than `2d³C` in its favour, and `ℓ` when by more than `2d³C` in its;
on `j`'s branch the sought activity reaches `1/5` by `t` exactly between the comparisons
with the held targets `79/210 ∓ w̄(20+9X)`; on `ℓ`'s branch, between the zero-target
comparison at `1/5` and at `1/5 - 9d/5`. -/
namespace MindFormal.A761WidthSharpness
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld CountableContinuationRepair
open MindFormal.DeterministicBrownianShift.Joint MindFormal.A699Shared
open MindFormal.A739PassageEvaluation
open scoped NNReal ENNReal

/-- A compact path reaching a level. -/
def hitSet (t : ℝ≥0) (lv : ℝ) : Set C(HorizonTime (t : ℝ), ℝ) := {x | ∃ s, lv ≤ x s}

theorem hitSet_eq (t : ℝ≥0) (lv : ℝ) :
    hitSet t lv = compactFirstHit t.coe_nonneg lv ⁻¹' Iic (t : ℝ≥0∞) := by
  ext x
  simp only [hitSet, mem_ofPred_eq, mem_preimage, mem_Iic]
  have h := compactFirstHit_le t.coe_nonneg lv x t
  constructor
  · rintro ⟨s, hs⟩
    have : compactFirstHit t.coe_nonneg lv x ≤ ((t : ℝ≥0) : ℝ≥0∞) := by
      refine h.mpr ⟨s.val.toNNReal, Real.toNNReal_le_iff_le_coe.mpr s.property.2, ?_⟩
      rwa [ContinuousMap.coe_IccExtend, Real.coe_toNNReal _ s.property.1,
        IccExtend_of_mem _ _ s.property]
    exact_mod_cast this
  · intro hle
    obtain ⟨s, hs, hα⟩ := h.mp (by exact_mod_cast hle)
    refine ⟨⟨s, s.coe_nonneg, by exact_mod_cast hs⟩, ?_⟩
    rwa [ContinuousMap.coe_IccExtend, IccExtend_of_mem _ _ ⟨s.coe_nonneg, by exact_mod_cast hs⟩]
      at hα

theorem hitSet_measurable (t : ℝ≥0) (lv : ℝ) : MeasurableSet (hitSet t lv) := by
  rw [hitSet_eq]
  exact (compactFirstHit_measurable t.coe_nonneg lv) measurableSet_Iic

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} [ℱ.IsRightContinuous] {B : Coord → ℝ≥0 → Ω → ℝ}
  {hB : BrownianFiltration μ ℱ B} {hnull : ∀ s : Set Ω, μ s = 0 → MeasurableSet[ℱ 0] s}
  {χ : ℝ} {hχ : 0 < χ} {K b : ℝ} {d : ℝ≥0}

/-- The comparison's path as a read of the sought source's compact path. -/
def compRead (χ : ℝ) (t : ℝ≥0) (T : ℝ) (w : C(Icc (0 : ℝ≥0) t, ℝ)) :
    C(HorizonTime (t : ℝ), ℝ) :=
  movingScalar t.coe_nonneg 1 (fun _ ↦ T) intervalIntegrable_const (1 / 10)
    (loadedCompactPath χ t w)

theorem compRead_measurable (χ : ℝ) (t : ℝ≥0) (T : ℝ) : Measurable (compRead χ t T) :=
  (movingScalar_measurable _ _ _ _ _).comp (loadedCompactPath_measurable χ t)

omit [ℱ.IsRightContinuous] in
theorem soughtComparison_read (t : ℝ≥0) (T : ℝ) (ω : Ω) :
    soughtComparison hB χ t (fun _ ↦ T) intervalIntegrable_const (1 / 10) ω =
      compRead χ t T (sourcePaths hB t ω ci) := rfl

/-- The comparison with held target `T` reaches `lv` by `t`. -/
def compEvent (hB : BrownianFiltration μ ℱ B) (χ : ℝ) (t : ℝ≥0) (T lv : ℝ) : Set Ω :=
  (fun ω ↦ sourcePaths hB t ω ci) ⁻¹' (compRead χ t T ⁻¹' hitSet t lv)

omit [IsProbabilityMeasure μ] [ℱ.IsRightContinuous] in
theorem compEvent_measurable (χ : ℝ) (t : ℝ≥0) (T lv : ℝ) :
    MeasurableSet (compEvent hB χ t T lv) :=
  (sourcePath_measurable hB t ci) ((compRead_measurable χ t T) (hitSet_measurable t lv))

/-- `𝔉_t[T]`: 11.11's constant-target passage probability for the sought content (rate one,
norm `χ`, from `1/10` to the bar `1/5` by `t`), on the sought source's own ground. -/
def passageF (hB : BrownianFiltration μ ℱ B) (χ : ℝ) (t : ℝ≥0) (T : ℝ) : ℝ :=
  sourcePassage (soughtGround hB) t 1 (fun _ ↦ T) intervalIntegrable_const (1 / 10) χ (1 / 5)

omit [ℱ.IsRightContinuous] in
theorem passageF_eq (t : ℝ≥0) (T : ℝ) :
    passageF hB χ t T = μ.real (compEvent hB χ t T (1 / 5)) := rfl

/-- The release race's source difference. -/
def raceGap (hB : BrownianFiltration μ ℱ B) (d : ℝ≥0) (ω : Ω) : ℝ :=
  continuousSource hB vj d ω - continuousSource hB vl d ω

/-- The sought activity reaches the bar by `t`. -/
def hitEvent (hB : BrownianFiltration μ ℱ B)
    (hnull : ∀ s : Set Ω, μ s = 0 → MeasurableSet[ℱ 0] s) (hχ : 0 < χ) (d : ℝ≥0)
    (hd : 0 < d) (t : ℝ≥0) : Set Ω :=
  {ω | ∃ s : ℝ≥0, s ≤ t ∧
    1 / 5 ≤ GivenCompleteHistory.activity (branchExperiment hB hnull hχ d hd).observed () s ω 2}

/-- The cue `w` wins the release at `d`. -/
def winEvent (hB : BrownianFiltration μ ℱ B)
    (hnull : ∀ s : Set Ω, μ s = 0 → MeasurableSet[ℱ 0] s) (hχ : 0 < χ) (d : ℝ≥0)
    (hd : 0 < d) (w : Fin 3) : Set Ω :=
  {ω | ((branchExperiment hB hnull hχ d hd).observed.records 1 ω () true).val.val 0 =
    ((d : ℝ), Sum.inl w)}

theorem win_disjoint (hd : 0 < d) :
    Disjoint (winEvent hB hnull hχ d hd 0) (winEvent hB hnull hχ d hd 1) := by
  rw [Set.disjoint_left]
  intro ω h0 h1
  simp only [winEvent, mem_ofPred_eq] at h0 h1
  rw [h0] at h1
  simp at h1

theorem hit_iff (S : Small χ K b d) {ω : Ω} (D : BranchDraw hB hnull hχ d S.d_pos ω)
    {t : ℝ≥0} (_ht : t ≤ 1) :
    ω ∈ hitEvent hB hnull hχ d S.d_pos t ↔ ∃ s, 1 / 5 ≤ soughtPath D t s := by
  constructor
  · rintro ⟨s, hst, hs⟩
    refine ⟨⟨s, s.coe_nonneg, by exact_mod_cast hst⟩, ?_⟩
    change 1 / 5 ≤ mindActivity (D.real.path.state s) 2
    rw [D.state, Real.toNNReal_coe]
    exact hs
  · rintro ⟨s, hs⟩
    refine ⟨s.val.toNNReal, Real.toNNReal_le_iff_le_coe.mpr s.property.2, ?_⟩
    change 1 / 5 ≤ mindActivity (D.real.path.state s) 2 at hs
    rw [D.state] at hs
    exact hs

theorem branch_x0 (d : ℝ≥0) : mindActivity (branchEntry d).start.val 2 = 1 / 10 := rfl

/-- The cue `j` wins when the race gap exceeds `2d³C`. -/
theorem up_wins (S : Small χ K b d) {ω : Ω} (D : BranchDraw hB hnull hχ d S.d_pos ω)
    (Q : Quiet hB χ K b d ω) (h : 2 * ((d : ℝ) ^ 3 * boxC χ K) < raceGap hB d ω) :
    ω ∈ winEvent hB hnull hχ d S.d_pos 0 := by
  apply branch_winner S D Q 0 (Or.inl rfl)
  have hg := score_gap S D Q
  have hd : 0 < (d : ℝ) := S.d_pos
  have hm := mul_lt_mul_of_pos_left h hd
  unfold raceGap at hm
  change mindValue (D.real.path.state d) 1 1 () < mindValue (D.real.path.state d) 0 1 ()
  nlinarith [(abs_le.mp hg).1]

/-- The cue `ℓ` wins when the race gap is below `-2d³C`. -/
theorem down_wins (S : Small χ K b d) {ω : Ω} (D : BranchDraw hB hnull hχ d S.d_pos ω)
    (Q : Quiet hB χ K b d ω) (h : raceGap hB d ω < -(2 * ((d : ℝ) ^ 3 * boxC χ K))) :
    ω ∈ winEvent hB hnull hχ d S.d_pos 1 := by
  apply branch_winner S D Q 1 (Or.inr rfl)
  have hg := score_gap S D Q
  have hd : 0 < (d : ℝ) := S.d_pos
  have hm := mul_lt_mul_of_pos_left h hd
  unfold raceGap at hm
  change mindValue (D.real.path.state d) 0 1 () < mindValue (D.real.path.state d) 1 1 ()
  nlinarith [(abs_le.mp hg).2]

/-- On `j`'s branch a hit by `t` forces the comparison with `79/210 + w̄(20+9X)` to hit. -/
theorem j_hit_upper (S : Small χ K b d) {ω : Ω} (D : BranchDraw hB hnull hχ d S.d_pos ω)
    (Q : Quiet hB χ K b d ω) {t : ℝ≥0} (ht : t ≤ 1)
    (hw : ω ∈ winEvent hB hnull hχ d S.d_pos 0) (hh : ω ∈ hitEvent hB hnull hχ d S.d_pos t) :
    ω ∈ compEvent hB χ t (79 / 210 + S.wbar * (20 + 9 * boxX χ K)) (1 / 5) := by
  obtain ⟨s, hs⟩ := (hit_iff S D ht).mp hh
  refine ⟨s, hs.trans ?_⟩
  have h := sought_below D hχ ht (fun _ ↦ 79 / 210 + S.wbar * (20 + 9 * boxX χ K))
    intervalIntegrable_const (fun u hu ↦ by
      have := branch_target_j S D Q hw ⟨hu.1, hu.2.trans (by exact_mod_cast ht)⟩
      linarith [(abs_le.mp this).2]) s
  rw [branch_x0, soughtComparison_read] at h
  exact h

/-- On `j`'s branch the comparison with `79/210 - w̄(20+9X)` hitting forces a hit by `t`. -/
theorem j_hit_lower (S : Small χ K b d) {ω : Ω} (D : BranchDraw hB hnull hχ d S.d_pos ω)
    (Q : Quiet hB χ K b d ω) {t : ℝ≥0} (ht : t ≤ 1)
    (hw : ω ∈ winEvent hB hnull hχ d S.d_pos 0)
    (hc : ω ∈ compEvent hB χ t (79 / 210 - S.wbar * (20 + 9 * boxX χ K)) (1 / 5)) :
    ω ∈ hitEvent hB hnull hχ d S.d_pos t := by
  obtain ⟨s, hs⟩ := hc
  refine (hit_iff S D ht).mpr ⟨s, hs.trans ?_⟩
  have h := sought_above D hχ ht (fun _ ↦ 79 / 210 - S.wbar * (20 + 9 * boxX χ K))
    intervalIntegrable_const (fun u hu ↦ by
      have := branch_target_j S D Q hw ⟨hu.1, hu.2.trans (by exact_mod_cast ht)⟩
      linarith [(abs_le.mp this).1]) s
  rw [branch_x0, soughtComparison_read] at h
  exact h

/-- The zero-target comparison hitting forces a hit by `t`, on every branch. -/
theorem zero_hit_lower (S : Small χ K b d) {ω : Ω} (D : BranchDraw hB hnull hχ d S.d_pos ω)
    {t : ℝ≥0} (ht : t ≤ 1) (hc : ω ∈ compEvent hB χ t 0 (1 / 5)) :
    ω ∈ hitEvent hB hnull hχ d S.d_pos t := by
  obtain ⟨s, hs⟩ := hc
  refine (hit_iff S D ht).mpr ⟨s, hs.trans ?_⟩
  have h := sought_above D hχ ht (fun _ ↦ 0) intervalIntegrable_const
    (fun u _ ↦ (D.real.path.target_bounds 2 u).1) s
  rw [branch_x0, soughtComparison_read] at h
  exact h

/-- On `ℓ`'s branch a hit by `t` forces the zero-target comparison to reach `1/5 - 9d/5`. -/
theorem l_hit_upper (S : Small χ K b d) {ω : Ω} (D : BranchDraw hB hnull hχ d S.d_pos ω)
    (Q : Quiet hB χ K b d ω) {t : ℝ≥0} (ht : t ≤ 1)
    (hw : ω ∈ winEvent hB hnull hχ d S.d_pos 1) (hh : ω ∈ hitEvent hB hnull hχ d S.d_pos t) :
    ω ∈ compEvent hB χ t 0 (1 / 5 - 9 / 5 * (d : ℝ)) := by
  set P := D.real.path
  have hg : P.data.activity.g = 1 / 10 := by
    rw [D.data]; exact mind_g (m := (d : ℝ) ^ 3) (χ := χ) (ς := (d : ℝ))
  have hd0 : (0 : ℝ) ≤ d := NNReal.coe_nonneg d
  have hT : ∀ x : ℝ, 0 ≤ x → IntervalIntegrable (P.target 2) volume 0 x :=
    fun x hx ↦ P.target_integrable 2 hx
  have hle : ∀ u, P.target 2 u ≤ 9 / 10 := fun u ↦ by
    have := (P.target_bounds 2 u).2; rw [hg] at this; linarith
  have hint : ∀ s ∈ Icc (0 : ℝ) t, ∫ u in (0 : ℝ)..s, P.target 2 u ≤ 9 / 10 * (d : ℝ) := by
    intro s hs
    have hs1 : s ≤ 1 := hs.2.trans (by exact_mod_cast ht)
    rcases le_total s d with hsd | hsd
    · have h := intervalIntegral.integral_mono_on hs.1 (hT s hs.1) intervalIntegrable_const
        (fun u _ ↦ hle u)
      rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at h
      nlinarith
    · rw [← intervalIntegral.integral_add_adjacent_intervals (b := (d : ℝ))
        (hT d hd0)
        ((hT s hs.1).mono_set (by
          rw [uIcc_of_le hsd, uIcc_of_le hs.1]; exact Icc_subset_Icc hd0 le_rfl))]
      have h1 := intervalIntegral.integral_mono_on hd0 (hT d hd0) intervalIntegrable_const
        (fun u _ ↦ hle u)
      rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at h1
      have h2 : (∫ u in (d : ℝ)..s, P.target 2 u) = 0 := by
        rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) (fun u hu ↦ by
          rw [uIcc_of_le hsd] at hu
          exact branch_target_l S D Q hw ⟨hd0.trans hu.1, hu.2.trans hs1⟩ hu.1)]
        simp
      rw [h2]
      linarith
  obtain ⟨s, hs⟩ := (hit_iff S D ht).mp hh
  refine ⟨s, ?_⟩
  have h := sought_near_zero D hχ ht (by positivity) hint s
  rw [branch_x0, soughtComparison_read] at h
  linarith

end
end MindFormal.A761WidthSharpness
