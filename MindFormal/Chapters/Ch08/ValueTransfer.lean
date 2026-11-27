import MindFormal.Run.StateOwn
import MindFormal.Run.LearningCoordinates
set_option linter.style.header false
set_option linter.style.whitespace false

/-!
Chapter 8's and chapter 9's finite native margins (13.13 (22)–(24), 13.14 (H11), 13.16 VH3.4,
13.19 (VF10), 13.20 (MX10), 12.30 (RC10.19)–(RC10.20)): on the mind's own noise, with a verified
continuing reference and its corridor control, one event of mass at least 1−ε on which the run is
the mind's run on its own noise and every coordinate stays within the corridor's computed error
E=2(d₀+d_w+K(Δ_u+Δ_q))e^{2KH} of the reference (02.20 paragraph 4), and the sign transfers of a
coordinate, a contrast, a linear read and a Lipschitz read that follow. Nothing here is tagged.
-/

namespace MindFormal
noncomputable section
open Set MeasureTheory Filter
open scoped NNReal BigOperators Topology

/-! ### Real margins -/

/-- A value within E of a reference above E is positive; below −E, negative. -/
theorem sign_of_margin {x xr E : ℝ} (h : |x - xr| ≤ E) :
    (E < xr → 0 < x) ∧ (xr < -E → x < 0) := by
  have := abs_le.mp h
  exact ⟨fun h1 ↦ by linarith, fun h1 ↦ by linarith⟩

/-- Two values each within E of their references keep a reference gap above 2E. -/
theorem contrast_of_margin {x xr y yr E : ℝ} (hx : |x - xr| ≤ E) (hy : |y - yr| ≤ E)
    (h : 2 * E < xr - yr) : y < x := by
  have := abs_le.mp hx
  have := abs_le.mp hy
  linarith

/-- A linear read of coordinates each within E moves at most (Σ|ℓ_k|)E. -/
theorem read_of_margin {ι : Type*} [Fintype ι] (ℓ x xr : ι → ℝ) {E : ℝ}
    (h : ∀ k, |x k - xr k| ≤ E) :
    |∑ k, ℓ k * x k - ∑ k, ℓ k * xr k| ≤ (∑ k, |ℓ k|) * E := by
  rw [← Finset.sum_sub_distrib, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
  rw [← mul_sub, abs_mul]
  exact mul_le_mul_of_nonneg_left (h k) (abs_nonneg _)

/-- A double-indexed linear read of coordinates each within E moves at most (Σ|ℓ|)E. -/
theorem read2_of_margin {α β : Type*} [Fintype α] [Fintype β] (ℓ x xr : α → β → ℝ) {E : ℝ}
    (h : ∀ a b, |x a b - xr a b| ≤ E) :
    |∑ a, ∑ b, ℓ a b * x a b - ∑ a, ∑ b, ℓ a b * xr a b| ≤ (∑ a, ∑ b, |ℓ a b|) * E := by
  rw [← Finset.sum_sub_distrib, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ ↦ ?_)
  rw [← Finset.sum_sub_distrib, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ ↦ ?_)
  rw [← mul_sub, abs_mul]
  exact mul_le_mul_of_nonneg_left (h a b) (abs_nonneg _)

/-! ### The corridor on the mind's own noise -/

namespace StateLearning

variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*} [Fintype T] [Fintype Λ]
  [Fintype J] (C : StateLearning Ω N n T Λ J)

/-- 02.20 paragraph 4 on the mind's own noise: when the truncation contains the corridor and the
input is known within its bound (ε_u=0), the corridor's event is measurable, has mass at least 1−ε,
on it the run is (almost surely) the mind's run on its own noise through H, and every coordinate and
the full state stay within the computed error E of the verified continuing reference at every time
of [0,H]. -/
theorem own_tube (hC : C.Contained) (hεu : C.control.εu = 0) :
    MeasurableSet C.run.good ∧ 1 - C.run.control.failure ≤ C.run.data.μ.real C.run.good ∧
    (∀ᵐ z ∂C.run.data.μ, z ∈ C.run.good → C.experiment.OnOwnNoise z C.horizon) ∧
    ∀ z ∈ C.run.good, ∀ t ∈ Icc 0 (C.horizon : ℝ),
      ‖(C.run.data.toPhysicalNoiseData.globalData z).state t -
        (C.reference z).path.IccExtend C.horizon.coe_nonneg t‖ ≤ C.run.control.error ∧
      ∀ j, |C.run.coordinate z j t - C.run.refCoordinate z j t| ≤ C.run.control.error := by
  have : IsProbabilityMeasure C.experiment.data.toPhysicalNoiseData.μ :=
    C.experiment.ground.probability
  obtain ⟨hm, hp, -⟩ := learningRun_good_spec C.run
  refine ⟨hm, hp, C.onOwnNoise_of_good_of_exit hC hεu, fun z hz t ht ↦ ⟨?_, fun j ↦
    learningRun_coordinate_distance C.run z hz j t ht⟩⟩
  exact ((learning_good_spec C.control).2.2 z hz t ht).1

end StateLearning

end
end MindFormal
