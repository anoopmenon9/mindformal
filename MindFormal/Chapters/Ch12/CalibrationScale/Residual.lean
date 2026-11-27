import MindFormal.Chapters.Ch12.Calibration
set_option linter.style.header false

/-! U12 is a labelled settled comparison. Every unreported transformed
support remains in L; the benchmark uses that actual load. -/
namespace MindFormal.CalibrationScale
noncomputable section
open scoped BigOperators
variable {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]

def benchmarkPool (χ g L : ℝ) : ℝ := L / (1 - (Fintype.card A : ℝ) * g - χ)

def benchmarkSupport (χ g L : ℝ) (p : A → ℝ) (i : A) : ℝ :=
  benchmarkPool (A := A) χ g L * (g + χ * p i)

def supportDelta (χ g L : ℝ) (p Z : A → ℝ) (i : A) : ℝ :=
  Z i - benchmarkSupport χ g L p i

def residualNumerator (χ g L : ℝ) (p Z : A → ℝ) (i : A) : ℝ :=
  supportDelta χ g L p Z i - (g + χ * p i) * ∑ j, supportDelta χ g L p Z j

theorem benchmark_pool_identity (χ g L : ℝ) (p : A → ℝ) (hp : ∑ i, p i = 1)
    (hcap : χ + (Fintype.card A : ℝ) * g < 1) :
    pool L (benchmarkSupport χ g L p) = benchmarkPool (A := A) χ g L := by
  have hd : 1 - (Fintype.card A : ℝ) * g - χ ≠ 0 := by linarith
  have hs : (∑ i, benchmarkSupport χ g L p i) =
      benchmarkPool (A := A) χ g L * ((Fintype.card A : ℝ) * g + χ) := by
    unfold benchmarkSupport
    rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, hp]
    simp
  unfold pool
  rw [hs]
  unfold benchmarkPool
  field_simp
  ring

theorem pool_delta_identity (χ g L : ℝ) (p Z : A → ℝ) (hp : ∑ i, p i = 1)
    (hcap : χ + (Fintype.card A : ℝ) * g < 1) :
    pool L Z = benchmarkPool (A := A) χ g L + ∑ i, supportDelta χ g L p Z i := by
  have hb := benchmark_pool_identity χ g L p hp hcap
  unfold pool at hb ⊢
  simp only [supportDelta, Finset.sum_sub_distrib]
  linarith

theorem residual_share (χ g L : ℝ) (p Z : A → ℝ) (hp : ∑ i, p i = 1)
    (hcap : χ + (Fintype.card A : ℝ) * g < 1) (hP : pool L Z ≠ 0) (i : A) :
    Z i / pool L Z - g = χ * p i + residualNumerator χ g L p Z i / pool L Z := by
  have hd := pool_delta_identity χ g L p Z hp hcap
  have hm := congrArg (fun z : ℝ ↦ (g + χ * p i) * z) hd
  unfold residualNumerator supportDelta benchmarkSupport at hd ⊢
  unfold supportDelta benchmarkSupport at hm
  field_simp
  nlinarith only [hm]

theorem clipped_residual (χ g L : ℝ) (p Z : A → ℝ) (hp : ∑ i, p i = 1)
    (hcap : χ + (Fintype.card A : ℝ) * g < 1) (hP : pool L Z ≠ 0) (i : A) :
    normalizedTarget L g Z i / χ - p i =
      max (χ * p i + residualNumerator χ g L p Z i /
        (benchmarkPool (A := A) χ g L + ∑ j, supportDelta χ g L p Z j)) 0 / χ - p i := by
  rw [← pool_delta_identity χ g L p Z hp hcap]
  unfold normalizedTarget
  rw [residual_share χ g L p Z hp hcap hP]

theorem active_residual {χ g L : ℝ} (hχ : 0 < χ) (p Z : A → ℝ)
    (hp : ∑ i, p i = 1) (hcap : χ + (Fintype.card A : ℝ) * g < 1)
    (hP : pool L Z ≠ 0) (i : A) (ha : 0 < Z i / pool L Z - g) :
    normalizedTarget L g Z i / χ - p i = residualNumerator χ g L p Z i / (χ * pool L Z) := by
  unfold normalizedTarget
  rw [max_eq_left ha.le, residual_share χ g L p Z hp hcap hP]
  field_simp
  ring

theorem residual_signs {χ g L : ℝ} (hχ : 0 < χ) (p Z : A → ℝ)
    (hp : ∑ i, p i = 1) (hcap : χ + (Fintype.card A : ℝ) * g < 1)
    (hP : 0 < pool L Z) (i : A) (hpi : 0 < p i) :
    (p i < normalizedTarget L g Z i / χ ↔ 0 < residualNumerator χ g L p Z i) ∧
      (normalizedTarget L g Z i / χ < p i ↔ residualNumerator χ g L p Z i < 0) := by
  have hs := residual_share χ g L p Z hp hcap hP.ne' i
  have hbase : 0 < χ * p i := mul_pos hχ hpi
  unfold normalizedTarget
  rw [lt_div_iff₀ hχ, div_lt_iff₀ hχ]
  constructor
  · rw [lt_max_iff]
    have hd : 0 < residualNumerator χ g L p Z i / pool L Z ↔
        0 < residualNumerator χ g L p Z i := div_pos_iff_of_pos_right hP
    constructor
    · rintro (h | h)
      · exact hd.mp (by nlinarith)
      · nlinarith
    · intro h
      exact Or.inl (by have := hd.mpr h; nlinarith)
  · rw [max_lt_iff]
    have hd : residualNumerator χ g L p Z i / pool L Z < 0 ↔
        residualNumerator χ g L p Z i < 0 := by rw [div_lt_iff₀ hP]; simp
    constructor
    · rintro ⟨h, _⟩
      exact hd.mp (by nlinarith)
    · intro h
      exact ⟨by have := hd.mpr h; nlinarith, by nlinarith⟩

/-- The unique positive-atom benchmark, together with the solved residual
on every branch. This statement does not assert acquisition of any support. -/
structure SettledConclusions (χ g L : ℝ) (p Z : A → ℝ) : Prop where
  benchmark_positive : 0 < benchmarkPool (A := A) χ g L
  benchmark_pool : pool L (benchmarkSupport χ g L p) = benchmarkPool (A := A) χ g L
  benchmark_calibrated : ∀ i, normalizedTarget L g (benchmarkSupport χ g L p) i / χ = p i
  complete_pool_change : pool L Z = benchmarkPool (A := A) χ g L + ∑ i, supportDelta χ g L p Z i
  clipped : ∀ i, normalizedTarget L g Z i / χ - p i =
    max (χ * p i + residualNumerator χ g L p Z i /
      (benchmarkPool (A := A) χ g L + ∑ j, supportDelta χ g L p Z j)) 0 / χ - p i
  active : ∀ i, 0 < Z i / pool L Z - g → normalizedTarget L g Z i / χ - p i =
    residualNumerator χ g L p Z i / (χ * pool L Z)
  calibration_iff : (∀ i, normalizedTarget L g Z i / χ = p i) ↔
    ∀ i, supportDelta χ g L p Z i = 0
  signs : ∀ i,
    (p i < normalizedTarget L g Z i / χ ↔ 0 < residualNumerator χ g L p Z i) ∧
    (normalizedTarget L g Z i / χ < p i ↔ residualNumerator χ g L p Z i < 0)

theorem settled_conclusions {χ g L : ℝ} (hχ : 0 < χ) (hg : 0 ≤ g) (hL : 0 < L)
    (p Z : A → ℝ) (hp : ∑ i, p i = 1) (hpos : ∀ i, 0 < p i) (hZ : ∀ i, 0 ≤ Z i)
    (hcap : χ + (Fintype.card A : ℝ) * g < 1) : SettledConclusions χ g L p Z := by
  have hd : 0 < 1 - (Fintype.card A : ℝ) * g - χ := by linarith
  have hB : 0 < benchmarkPool (A := A) χ g L := div_pos hL hd
  have hP := pool_pos L Z hL hZ
  refine ⟨hB, benchmark_pool_identity χ g L p hp hcap, ?_,
    pool_delta_identity χ g L p Z hp hcap, clipped_residual χ g L p Z hp hcap hP.ne',
    active_residual hχ p Z hp hcap hP.ne', ?_, fun i ↦ residual_signs hχ p Z hp hcap hP i (hpos i)⟩
  · apply (Judgment.positive_support_iff hχ hL p (benchmarkSupport χ g L p) hp hpos
      (fun i ↦ mul_nonneg hB.le (add_nonneg hg (mul_nonneg hχ.le (hpos i).le)))).mpr
    exact ⟨hcap, fun _ ↦ rfl⟩
  · rw [Judgment.positive_support_iff hχ hL p Z hp hpos hZ]
    simp only [hcap, true_and, supportDelta, sub_eq_zero, benchmarkSupport, benchmarkPool]

/-- A disjoint enumeration of named and other contents retains the latter's
entire transformed load, even if its own reported probability is zero. -/
theorem complete_pool_split (σ : ℝ) (Z : A ⊕ B → ℝ) :
    pool σ Z = pool (σ + ∑ b, Z (.inr b)) (fun a ↦ Z (.inl a)) := by
  simp only [pool, Fintype.sum_sum_type]
  ring

theorem zero_probability_cutoff {χ σ g : ℝ} (hχ : 0 < χ) (Z : C → ℝ) (i : C) :
    normalizedTarget σ g Z i / χ = 0 ↔ Z i / pool σ Z ≤ g := by
  simpa using (SupportRead.settled_calibration_iff hχ (le_refl (0 : ℝ)) Z i)

/-- Complete recurrent expansion before applying the actual transform. -/
theorem recurrent_input_change (D R D' R' x x' : C → ℝ) (W W' : C → C → ℝ) (i : C) :
    rawInput D' R' W' x' i - rawInput D R W x i = D' i - D i + (R' i - R i) +
      ∑ j, ((W' i j - W i j) * x j + W i j * (x' j - x j) +
        (W' i j - W i j) * (x' j - x j)) := by
  unfold rawInput
  have hs : (∑ j, (W' i j * x' j - W i j * x j)) =
      ∑ j, ((W' i j - W i j) * x j + W i j * (x' j - x j) +
        (W' i j - W i j) * (x' j - x j)) := Finset.sum_congr rfl (fun _ _ ↦ by ring)
  rw [Finset.sum_sub_distrib] at hs
  linarith

theorem transformed_pool_change (σ σ' : ℝ) (ψ : ℝ → ℝ)
    (D R D' R' x x' : C → ℝ) (W W' : C → C → ℝ) :
    pool σ' (fun i ↦ ψ (rawInput D' R' W' x' i)) -
      pool σ (fun i ↦ ψ (rawInput D R W x i)) =
      σ' - σ + ∑ i, (ψ (rawInput D' R' W' x' i) - ψ (rawInput D R W x i)) := by
  simp only [pool, Finset.sum_sub_distrib]
  ring

end
end MindFormal.CalibrationScale
