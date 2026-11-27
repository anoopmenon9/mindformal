import MindFormal.Chapters.Ch07Concepts.A695LearningValue.Signed
import MindFormal.Equations.PhysicalCoefficientRegularity

set_option linter.style.header false

namespace MindFormal.A695LearningValue
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E F : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)

def writePresence (a : A) (ω : Ω) (j : Fin (N a)) (t : ℝ) : ℝ :=
  (E.observed.member a).drift.presence
    (mindTrace (GivenCompleteHistory.state E.observed a ω t) j)

def writeDrive (a : A) (ω : Ω) (i : Fin (N a)) (t : ℝ) : ℝ :=
  (E.observed.member a).drift.drive (E.observed.input t.toNNReal ω a i)
    (E.observed.rawMode t.toNNReal ω a i)
    (mindValue (GivenCompleteHistory.state E.observed a ω t) i)

/-- The complete II equation at an actually zero row, with both writers. -/
theorem zero_row_writer (a : A) (ω : Ω) (i j : Fin (N a)) (t : ℝ)
    (hz : ∀ k, linkPath E a ω i k t = 0) :
    GivenCompleteHistory.writer E a ω t.toNNReal (.inl (i, j)) =
      writerForcing (E.observed.member a).drift.β (writeGain E a ω t)
        (writePresence E a ω j t) (writeDrive E a ω i t) 0
        (mindActivity (GivenCompleteHistory.state E.observed a ω t) i) := by
  rw [complete_writer]
  have hp : (∑ k ∈ Finset.univ.erase j,
      mindRelation (GivenCompleteHistory.state E.observed a ω t) i k *
        mindActivity (GivenCompleteHistory.state E.observed a ω t) k) = 0 := by
    apply Finset.sum_eq_zero
    intro k _
    rw [show mindRelation (GivenCompleteHistory.state E.observed a ω t) i k = 0 from hz k]
    exact zero_mul _
  simp only [completeSource, writeSource, hz j, mul_zero, sub_zero, hp,
    writePresence, writeDrive, writerForcing]
  ring

/-- Actual zero candidate rows give a strict incoming write direction
before a final link or a positive forcing gap has been assumed. -/
theorem zero_row_native_direction (a : A) (ω : Ω) (i j : Fin (N a)) (t : ℝ)
    (hβ : (E.observed.member a).drift.β = (F.observed.member a).drift.β)
    (hzE : ∀ k, linkPath E a ω i k t = 0)
    (hzF : ∀ k, linkPath F a ω i k t = 0)
    {b e mlo mhi cp cm : ℝ} (hb : 0 < b) (he : 0 ≤ e)
    (hxE : mindActivity (GivenCompleteHistory.state E.observed a ω t) i = b)
    (hxF : mindActivity (GivenCompleteHistory.state F.observed a ω t) i = b)
    (heE : writeDrive E a ω i t = e) (heF : writeDrive F a ω i t = e)
    (hlo : 0 < mlo) (hmE : mlo ≤ writeGain E a ω t)
    (hmFlo : mlo ≤ writeGain F a ω t) (hmF : writeGain F a ω t ≤ mhi)
    (hcp : cp ≤ writePresence E a ω j t) (hcm : writePresence F a ω j t ≤ cm)
    (hcp0 : 0 ≤ cp) (hc0 : 0 ≤ writePresence F a ω j t)
    (hgap : mhi * cm < mlo * cp) :
    0 < ((1 - (E.observed.member a).drift.β) * e +
        (E.observed.member a).drift.β * b) * (mlo * cp - mhi * cm) ∧
      ((1 - (E.observed.member a).drift.β) * e +
        (E.observed.member a).drift.β * b) * (mlo * cp - mhi * cm) ≤
        GivenCompleteHistory.writer E a ω t.toNNReal (.inl (i, j)) -
          GivenCompleteHistory.writer F a ω t.toNNReal (.inl (i, j)) := by
  rw [zero_row_writer E a ω i j t hzE, zero_row_writer F a ω i j t hzF,
    hxE, hxF, heE, heF, ← hβ]
  exact Concepts.L79.zero_row_seed_direction (E.admitted a).binding_positive
    (E.admitted a).binding_lt_one.le he hb hlo hmE hmFlo hmF hcp hcm hcp0 hgap hc0

/-- A blank return edge writes positively while every other learned link
remains in the complete prediction in its source term. -/
theorem blank_return_native_direction (a : A) (ω : Ω) (i j : Fin (N a)) (t : ℝ)
    (hz : linkPath E a ω i j t = 0) (hm : 0 < writeGain E a ω t)
    (hp : 0 < writePresence E a ω j t)
    (ht : 0 < (1 - (E.observed.member a).drift.β) *
      (writeDrive E a ω i t - ∑ k ∈ Finset.univ.erase j,
        linkPath E a ω i k t * mindActivity (GivenCompleteHistory.state E.observed a ω t) k) +
        (E.observed.member a).drift.β *
          mindActivity (GivenCompleteHistory.state E.observed a ω t) i) :
    0 < GivenCompleteHistory.writer E a ω t.toNNReal (.inl (i, j)) := by
  rw [complete_writer, hz, mul_zero, sub_zero]
  change 0 < writeGain E a ω t * writeSource E a ω i j t
  apply mul_pos hm
  change 0 < writerForcing _ 1 _ _ _ _
  exact Concepts.L79.blank_return_direction (by norm_num) hp ht

/-- The actual original equation supplies finite sufficient link levels
from a full drift bound and cumulative original innovation budget. -/
theorem native_write_lower (floor : A674GeneralNoise.FloorOnly E) :
    ∀ᵐ ω ∂μ, ∀ a (H : ℝ≥0), ∃ k : ℕ,
      H ≤ (E.equations.window k).time ω ∧ ∀ (i j : Fin (N a)) (d χ : ℝ),
      (∀ t ∈ Icc (0 : ℝ) H,
        d ≤ GivenCompleteHistory.writer E a ω t.toNNReal (.inl (i, j))) →
      (∀ t ∈ Icc (0 : ℝ) H,
        |GivenCompleteHistory.innovation E k a (.inl (i, j)) ω t| ≤ χ) →
      linkPath E a ω i j 0 + H * d - χ ≤ linkPath E a ω i j H := by
  filter_upwards [GivenCompleteHistory.coordinate_dynamics E, E.equations.coverage,
    A674GeneralNoise.floor_only_push E floor] with ω he hc hp a H
  obtain ⟨k, hk⟩ := hc H
  refine ⟨k, hk, ?_⟩
  intro i j d χ hd hn
  have heq := (he k a H hk (.inl (i, j))).2 H le_rfl
  rw [(hp a H).1 i j, add_zero] at heq
  have hi := intervalIntegral.integral_mono_on H.coe_nonneg
    (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ ↦ d) volume 0 H)
    (he k a H hk (.inl (i, j))).1 hd
  simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hi
  have hb := (abs_le.mp (hn H ⟨H.coe_nonneg, le_rfl⟩)).1
  simp only [linkPath, GivenCompleteHistory.state, mindRelation, Real.toNNReal_zero,
    Real.toNNReal_coe]
  linarith

/-- A strict full drift inequality persists on a short interval whenever
the original fixed-input/native-mode interval is supplied. -/
theorem strict_short_interval {f : ℝ → ℝ} {H : ℝ} (hH : 0 < H)
    (hc : ContinuousOn f (Icc 0 H)) (h0 : 0 < f 0) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ H ∧ ∀ t ∈ Icc 0 δ, f 0 / 2 < f t := by
  obtain ⟨r, hr, hb⟩ := Metric.continuousWithinAt_iff.mp
    (hc 0 ⟨le_rfl, hH.le⟩) (f 0 / 2) (half_pos h0)
  refine ⟨min (H / 2) (r / 2), lt_min (half_pos hH) (half_pos hr),
    (min_le_left _ _).trans (by linarith), ?_⟩
  intro t ht
  have htr : dist t 0 < r := by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
    exact (ht.2.trans (min_le_right _ _)).trans_lt (by linarith)
  have hft := hb ⟨ht.1, ht.2.trans ((min_le_left _ _).trans (by linarith))⟩ htr
  rw [Real.dist_eq] at hft
  have hlo := (abs_lt.mp hft).1
  linarith

/-- C1 makes the full writer continuous along the native path on a
clamped input/mode interval. No sign or final-bank condition is inserted. -/
theorem native_clamped_writer_continuous (a : A) (ω : Ω)
    (hp : ∀ t, PhysicalMindState (E.observed.path a t ω))
    (i j : Fin (N a)) (H : ℝ≥0) (u q : Fin (N a) → ℝ)
    (hu : ∀ t ∈ Icc (0 : ℝ) H, E.observed.input t.toNNReal ω a = u)
    (hq : ∀ t ∈ Icc (0 : ℝ) H, E.observed.rawMode t.toNNReal ω a = q) :
    ContinuousOn (fun t : ℝ ↦ GivenCompleteHistory.writer E a ω t.toNNReal
      (.inl (i, j))) (Icc 0 (H : ℝ)) := by
  let d := (E.observed.member a).drift
  have hc : Continuous (fun t : ℝ ↦ assembledDrift (extendMindData d) u q
      (E.observed.path a t.toNNReal ω) (.inl (i, j))) := by
    exact (continuous_apply (.inl (i, j))).comp
      (((assembledDrift_localLipschitz _ (extendMindData_regular _
        (E.admitted a).physical_regular)).continuous).comp
          (continuous_const.prodMk (continuous_const.prodMk
            ((E.observed.continuous a ω).comp continuous_real_toNNReal))))
  apply hc.continuousOn.congr
  intro t ht
  dsimp only [GivenCompleteHistory.writer]
  rw [← hu t ht, ← hq t ht, extendMindData_drift_eq d _ _ _
    (E.observed.input_nonnegative t.toNNReal ω a) (E.observed.rawMode_binary t.toNNReal ω a)
    (hp t.toNNReal).2]

end
end MindFormal.A695LearningValue
