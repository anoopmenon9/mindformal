import MindFormal.Chapters.Ch10.L82.PrimitiveRowNoise
import MindFormal.Tools.A630PaperPrograms.TailChoice

set_option linter.style.header false

/-! The literal constants of TM2, kept distinct from CR0's constants. -/
namespace MindFormal.A630TM2
noncomputable section
open Set Logic.L82.Paper
open scoped BigOperators

def activityFloor (n : ℝ) : ℝ := 1 / (16 * n)
def activityRoom (n : ℝ) : ℝ := 1 / (32 * n)
def activityNoiseRoom (n : ℝ) : ℝ := activityRoom n / 32
def rowDecayRoom (n : ℝ) : ℝ := activityRoom n / 4
def relationNoiseRoom (n K : ℝ) : ℝ := K * rowDecayRoom n / 64

theorem room_bounds {n : ℝ} (hn : 4 ≤ n) :
    0 < activityRoom n ∧ activityRoom n ≤ 1 / 128 := by
  unfold activityRoom
  constructor
  · positivity
  · apply (div_le_iff₀ (by positivity : 0 < 32 * n)).mpr
    linarith

theorem floor_upper {n : ℝ} (hn : 4 ≤ n) : activityFloor n ≤ 1 / 64 := by
  unfold activityFloor
  apply (div_le_iff₀ (by positivity : 0 < 16 * n)).mpr
  linarith

theorem activity_noise_room_positive {n : ℝ} (hn : 4 ≤ n) : 0 < activityNoiseRoom n :=
  div_pos (room_bounds hn).1 (by norm_num)

theorem relation_noise_room_positive {n K : ℝ} (hn : 4 ≤ n) (hK : 0 < K) :
    0 < relationNoiseRoom n K := by
  dsimp [relationNoiseRoom, rowDecayRoom]
  have hm := (room_bounds hn).1
  positivity

def preparedRowRadius (n : ℕ) : ℝ := 1 / (32 * (n + 4))
def preparedReadScale (n : ℕ) : ℝ := 1 / (1024 * (n + 4))
def preparedPresence (n : ℕ) : ℝ := 1 / (1048576 * (n + 4) ^ 3)

theorem prepared_radius_positive (n : ℕ) : 0 < preparedRowRadius n := by
  unfold preparedRowRadius; positivity

theorem prepared_radius_bound (n : ℕ) : preparedRowRadius n ≤ 1 / (32 * (n + 4)) :=
  le_rfl

theorem prepared_read_scale_bounds (n : ℕ) :
    0 < preparedReadScale n ∧ preparedReadScale n ≤ 1 / (1024 * (n + 4)) := by
  exact ⟨by unfold preparedReadScale; positivity, le_rfl⟩

theorem prepared_presence_bounds (n : ℕ) :
    0 < preparedPresence n ∧
      preparedPresence n ≤ activityRoom (n + 4) / (16 * (n + 4)) ∧
      preparedPresence n ≤ preparedRowRadius n * rowDecayRoom (n + 4) / (256 * (n + 4)) := by
  have hn : (0 : ℝ) < n + 4 := by positivity
  have he : preparedPresence n =
      preparedRowRadius n * rowDecayRoom (n + 4) / (256 * (n + 4)) := by
    dsimp [preparedPresence, preparedRowRadius, rowDecayRoom, activityRoom]
    field_simp
    ring
  refine ⟨by unfold preparedPresence; positivity, ?_, he.le⟩
  dsimp [preparedPresence, activityRoom]
  field_simp
  nlinarith [sq_nonneg ((n : ℝ) + 4), Nat.cast_nonneg (α := ℝ) n]

def sumPrice (N : ℕ) (σ : ℝ) : ℝ :=
  2 * N * Real.exp (-((activityNoiseRoom N) ^ 2 / (2 * σ ^ 2))) +
    2 * (N : ℝ) ^ 2 * Real.exp
      (-((relationNoiseRoom N (activityRoom N)) ^ 2 / (2 * σ ^ 2)))

theorem sum_price_mono (N : ℕ) {σ τ : ℝ} (hσ : 0 < σ) (hst : σ ≤ τ) :
    sumPrice N σ ≤ sumPrice N τ := by
  have htail (b : ℝ) : Real.exp (-(b ^ 2 / (2 * σ ^ 2))) ≤
      Real.exp (-(b ^ 2 / (2 * τ ^ 2))) := by
    apply Real.exp_le_exp.mpr
    exact neg_le_neg (div_le_div_of_nonneg_left (sq_nonneg b) (by positivity)
      (by nlinarith [sq_nonneg (τ - σ)]))
  exact add_le_add (mul_le_mul_of_nonneg_left (htail _) (by positivity))
    (mul_le_mul_of_nonneg_left (htail _) (by positivity))

def designBound (n : ℕ) : ℝ :=
  relationNoiseRoom (n + 4) (activityRoom (n + 4)) /
    Real.sqrt (2 * Real.log (4 * ((n + 4) + (n + 4) ^ 2)))

theorem design_bound_positive (n : ℕ) : 0 < designBound n := by
  have hn : (4 : ℝ) ≤ n + 4 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hl : 0 < Real.log (4 * ((n + 4) + (n + 4) ^ 2) : ℝ) :=
    Real.log_pos (by nlinarith [sq_nonneg ((n : ℝ) + 4)])
  exact div_pos (relation_noise_room_positive hn (room_bounds hn).1)
    (Real.sqrt_pos.mpr (mul_pos (by norm_num) hl))

theorem noise_exists (n : ℕ) :
    ∃ σ : ℝ, 0 < σ ∧ sumPrice (n + 4) σ < 1 / 2 ∧ σ ≤ designBound n := by
  have hn : (4 : ℝ) ≤ n + 4 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  obtain ⟨τ, hτ, ht⟩ :=
    A630PaperPrograms.positive_tail_choice (2 * (n + 4)) (2 * (n + 4) ^ 2)
      (activityNoiseRoom (n + 4)) (relationNoiseRoom (n + 4) (activityRoom (n + 4)))
      (1 / 2) (by positivity) (by positivity) (activity_noise_room_positive hn)
      (relation_noise_room_positive hn (room_bounds hn).1) (by norm_num)
  have hσ : 0 < min τ (designBound n) := lt_min hτ (design_bound_positive n)
  refine ⟨min τ (designBound n), hσ, ?_, min_le_right _ _⟩
  apply (sum_price_mono (n + 4) hσ (min_le_left _ _)).trans_lt
  simpa only [sumPrice, Nat.cast_add, Nat.cast_ofNat] using ht

def fixedNoise (n : ℕ) : ℝ := Classical.choose (noise_exists n)
theorem fixed_noise_positive (n : ℕ) : 0 < fixedNoise n :=
  (Classical.choose_spec (noise_exists n)).1
theorem fixed_noise_price (n : ℕ) : sumPrice (n + 4) (fixedNoise n) < 1 / 2 :=
  (Classical.choose_spec (noise_exists n)).2.1
theorem fixed_noise_design (n : ℕ) : fixedNoise n ≤ designBound n :=
  (Classical.choose_spec (noise_exists n)).2.2

theorem raw_discrepancy_small {n K χ : ℝ} (hn : 4 ≤ n)
    (hK : K ≤ 1 / (32 * n)) (hχ : χ ≤ 1 / (1024 * n)) : 4 * n * K + 5 * χ < 1 / 4 := by
  have hK' := (le_div_iff₀ (by positivity : 0 < 32 * n)).mp hK
  have hχ' := (le_div_iff₀ (by positivity : 0 < 1024 * n)).mp hχ
  have hχbound : χ ≤ 1 / 4096 := by
    by_cases hc : χ ≤ 0
    · linarith
    · nlinarith [mul_nonneg (sub_nonneg.mpr hn) (le_of_not_ge hc)]
  nlinarith

theorem full_pool_bounds {n pool : ℝ} (hn : 4 ≤ n)
    (hl : 1 + 5 * n - n / 4 ≤ pool) (hu : pool ≤ 1 + 5 * n + n / 4) :
    0 < pool ∧ (19 / 4) * n ≤ pool ∧ pool ≤ (23 / 4) * n := by
  constructor
  · linarith
  · constructor <;> linarith

end
end MindFormal.A630TM2
