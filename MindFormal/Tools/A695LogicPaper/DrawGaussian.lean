import MindFormal.Tools.ScalarExit.GaussianIntegral
import MindFormal.Tools.A617Market.Gaussian

set_option linter.style.header false

namespace MindFormal.A695LogicPaper.PrivatePaper
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal

/-- The actual centered Gaussian comparison has a fair strict sign. -/
theorem fair_sign {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {Z : Ω → ℝ} {v : ℝ≥0} (hZ : HasLaw Z (gaussianReal 0 v) μ) (hv : v ≠ 0) :
    μ.real {ω | 0 < Z ω} = 1/2 := by
  rw [A617Market.gaussian_positive_chance hZ hv,zero_div,A617Market.normalCDF_zero]

/-- Density bound for the ambiguity slab. It is charged jointly with the
full computing-envelope exit event, rather than used as marginal fairness. -/
theorem gaussian_slab {v : ℝ≥0} (hv : v ≠ 0) {b : ℝ} (hb : 0 ≤ b) :
    (gaussianReal 0 v).real (Icc (-b) b) ≤ 2*b/Real.sqrt (2*Real.pi*v) := by
  rw [ScalarExit.gaussian_window v hv b hb]
  apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
  calc
    (∫ z in (-b)..b, Real.exp (-(z^2)/(2*v))) ≤ ∫ _z in (-b)..b, (1 : ℝ) := by
      apply intervalIntegral.integral_mono_on (by linarith)
        ((by fun_prop : Continuous (fun z : ℝ ↦ Real.exp (-(z^2)/(2*v)))).intervalIntegrable
          (-b) b) intervalIntegrable_const
      intro z _
      apply Real.exp_le_one_iff.mpr
      exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg z))
        (by positivity)
    _ = 2*b := by simp; ring

theorem sign_stable {z e b : ℝ} (hb : 0 ≤ b) (he : |e| ≤ b) (hz : b < |z|) :
    (0 < z+e ↔ 0 < z) := by
  rcases lt_or_ge z 0 with h | h
  · rw [abs_of_neg h] at hz
    have he' := (abs_le.mp he).2
    constructor <;> intro h' <;> linarith
  · rw [abs_of_nonneg h] at hz
    have he' := (abs_le.mp he).1
    constructor <;> intro h' <;> linarith

/-- On every successful full exit outside the comparison slab, the native
winner has precisely the fresh Gaussian sign. No independence of the exit
and the comparison is required. -/
theorem disagreement_subset {Ω : Type*} (good : Set Ω) (Z E : Ω → ℝ)
    (bit : Ω → Bool) {b : ℝ} (hb : 0 ≤ b)
    (error : ∀ ω ∈ good, |E ω| ≤ b)
    (native : ∀ ω ∈ good, bit ω = decide (0 < Z ω + E ω)) :
    {ω | bit ω ≠ decide (0 < Z ω)} ⊆ goodᶜ ∪ {ω | |Z ω| ≤ b} := by
  intro ω hω
  by_cases hg : ω ∈ good
  · right
    by_contra hn
    have hs := sign_stable hb (error ω hg) (lt_of_not_ge hn)
    have hd : decide (0 < Z ω+E ω) = decide (0 < Z ω) := by simp only [hs]
    exact hω ((native ω hg).trans hd)
  · exact Or.inl hg

end
end MindFormal.A695LogicPaper.PrivatePaper
