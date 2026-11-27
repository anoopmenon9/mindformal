import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic
set_option linter.style.header false

/-! The nondegenerate Gaussian density in orthonormal covariance
coordinates. The box is integrated under the unconditioned comparison law.
No native path is identified with this held linear comparison. -/

namespace MindFormal.A595Trade
noncomputable section
open Set MeasureTheory
open scoped BigOperators ENNReal
attribute [local instance] Classical.decEq Classical.propDecidable

def spectralGaussianDensity {ι : Type*} [Fintype ι] (mean eigen : ι → ℝ)
    (U : EuclideanSpace ℝ ι ≃ₗᵢ[ℝ] EuclideanSpace ℝ ι)
    (x : ι → ℝ) : ℝ :=
  Real.exp (-(∑ i, (U (WithLp.toLp 2 (x-mean)) i)^2 / (2*eigen i))) /
    Real.sqrt ((2*Real.pi)^Fintype.card ι * ∏ i, eigen i)

def releaseCenter {ι : Type*} (j : ι) (ω d : ℝ) (i : ι) : ℝ :=
  if i=j then ω+4*d else ω-2*d

def releaseBox {ι : Type*} (j : ι) (ω d : ℝ) : Set (ι → ℝ) :=
  Set.pi Set.univ (fun i ↦ Icc (releaseCenter j ω d i-d) (releaseCenter j ω d i+d))

def gaussianBoxLower (J : ℕ) (ω d bμ vmin vmax : ℝ) : ℝ :=
  (2*d)^J / (2*Real.pi*vmax)^((J:ℝ)/2) *
    Real.exp (-((J:ℝ)*(|ω|+5*d+bμ)^2/(2*vmin)))

theorem releaseBox_measurable {ι : Type*} [Finite ι] (j : ι) (ω d : ℝ) :
    MeasurableSet (releaseBox j ω d) :=
  MeasurableSet.univ_pi (fun _ ↦ measurableSet_Icc)

theorem releaseBox_volume {ι : Type*} [Fintype ι] (j : ι) (ω d : ℝ) (hd : 0 ≤ d) :
    volume (releaseBox j ω d) = ENNReal.ofReal ((2*d)^Fintype.card ι) := by
  rw [releaseBox, volume_pi_pi]
  simp only [Real.volume_Icc]
  simp_rw [show ∀ i : ι,
    releaseCenter j ω d i+d-(releaseCenter j ω d i-d) = 2*d by intro i; ring]
  simp only [Finset.prod_const, Finset.card_univ]
  exact (ENNReal.ofReal_pow (by positivity : 0 ≤ 2*d) (Fintype.card ι)).symm

theorem releaseBox_deviation {ι : Type*} {j : ι} {ω d bμ : ℝ}
    {mean x : ι → ℝ} (hd : 0 ≤ d) (hm : ∀ i, |mean i| ≤ bμ)
    (hx : x ∈ releaseBox j ω d) (i : ι) : |x i-mean i| ≤ |ω|+5*d+bμ := by
  have hi := hx i (Set.mem_univ i)
  change releaseCenter j ω d i-d ≤ x i ∧ x i ≤ releaseCenter j ω d i+d at hi
  have hc : |x i-ω| ≤ 5*d := by
    rw [abs_le]
    by_cases hij : i=j <;> simp only [releaseCenter, hij, ite_true, ite_false] at hi ⊢ <;>
      constructor <;> linarith
  calc
    _ ≤ |x i-ω| + |ω-mean i| := by
      convert abs_add_le (x i-ω) (ω-mean i) using 1
      ring_nf
    _ ≤ 5*d+(|ω|+bμ) := add_le_add hc ((abs_sub _ _).trans (add_le_add_right (hm i) _))
    _ = _ := by ring

theorem gaussian_density_lower {ι : Type*} [Fintype ι] (mean eigen : ι → ℝ)
    (U : EuclideanSpace ℝ ι ≃ₗᵢ[ℝ] EuclideanSpace ℝ ι)
    {vmin vmax B : ℝ} (hv : 0 < vmin)
    (he : ∀ i, vmin ≤ eigen i ∧ eigen i ≤ vmax)
    (hB : 0 ≤ B) {x : ι → ℝ} (hx : ∀ i, |x i - mean i| ≤ B) :
    Real.exp (-((Fintype.card ι:ℝ)*B^2/(2*vmin))) /
      Real.sqrt ((2*Real.pi*vmax)^Fintype.card ι) ≤
      spectralGaussianDensity mean eigen U x := by
  let z := U (WithLp.toLp 2 (x-mean))
  have hs : (∑ i, (z i)^2) = ∑ i, (x i-mean i)^2 := by
    rw [← EuclideanSpace.real_norm_sq_eq, U.norm_map,
      EuclideanSpace.real_norm_sq_eq]
    rfl
  have hq : (∑ i, (z i)^2/(2*eigen i)) ≤ (Fintype.card ι:ℝ)*B^2/(2*vmin) := by
    have hsquare : (∑ i, (x i-mean i)^2) ≤ (Fintype.card ι:ℝ)*B^2 := by
      calc
        _ ≤ ∑ _ : ι, B^2 := Finset.sum_le_sum (fun i _ ↦ by
          simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) hB).mpr (hx i))
        _ = _ := by simp
    calc
      _ ≤ ∑ i, (z i)^2/(2*vmin) := Finset.sum_le_sum (fun i _ ↦
        div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith [(he i).1]))
      _ = (∑ i, (x i-mean i)^2)/(2*vmin) := by rw [← Finset.sum_div, hs]
      _ ≤ _ := div_le_div_of_nonneg_right hsquare (by positivity)
  have hprod : (∏ i, eigen i) ≤ vmax^Fintype.card ι := by
    simpa using Finset.prod_le_prod₀ (s := Finset.univ)
      (fun i _ ↦ hv.le.trans (he i).1) (fun i _ ↦ (he i).2)
  have hpos : 0 < (2*Real.pi)^Fintype.card ι * ∏ i, eigen i :=
    mul_pos (pow_pos (by positivity) _) (Finset.prod_pos (fun i _ ↦ hv.trans_le (he i).1))
  have hden : Real.sqrt ((2*Real.pi)^Fintype.card ι * ∏ i, eigen i) ≤
      Real.sqrt ((2*Real.pi*vmax)^Fintype.card ι) := by
    apply Real.sqrt_le_sqrt
    rw [show (2*Real.pi*vmax)^Fintype.card ι =
      (2*Real.pi)^Fintype.card ι*vmax^Fintype.card ι by rw [mul_pow]]
    exact mul_le_mul_of_nonneg_left hprod
      (by positivity : 0 ≤ (2*Real.pi)^Fintype.card ι)
  exact div_le_div₀ (Real.exp_nonneg _) (Real.exp_le_exp.mpr (neg_le_neg hq))
    (Real.sqrt_pos.mpr hpos) hden

/-- A comparison law specified by its full nondegenerate Gaussian density
in an arbitrary orthonormal eigenbasis. Its eigenvalue enclosure, rather
than independence of the coordinate scores, controls the mass. -/
theorem gaussian_box_probability {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {ι : Type*} [Fintype ι]
    (Z : Ω → ι → ℝ) (hZ : Measurable Z)
    (mean eigen : ι → ℝ)
    (U : EuclideanSpace ℝ ι ≃ₗᵢ[ℝ] EuclideanSpace ℝ ι)
    (hlaw : μ.map Z = volume.withDensity (fun x ↦
      ENNReal.ofReal (spectralGaussianDensity mean eigen U x)))
    (j : ι) {ω d bμ vmin vmax : ℝ} (hd : 0 < d) (hb : 0 ≤ bμ)
    (hm : ∀ i, |mean i| ≤ bμ) (hv : 0 < vmin)
    (he : ∀ i, vmin ≤ eigen i ∧ eigen i ≤ vmax) :
    gaussianBoxLower (Fintype.card ι) ω d bμ vmin vmax ≤
      μ.real (Z ⁻¹' releaseBox j ω d) := by
  let c := Real.exp (-((Fintype.card ι:ℝ)*(|ω|+5*d+bμ)^2/(2*vmin))) /
    Real.sqrt ((2*Real.pi*vmax)^Fintype.card ι)
  have hc : 0 ≤ c := div_nonneg (Real.exp_nonneg _) (Real.sqrt_nonneg _)
  have hl : ENNReal.ofReal c * volume (releaseBox j ω d) ≤
      (μ.map Z) (releaseBox j ω d) := by
    rw [hlaw, withDensity_apply _ (releaseBox_measurable j ω d), ← setLIntegral_const]
    exact setLIntegral_mono' (releaseBox_measurable j ω d) (fun x hx ↦
      ENNReal.ofReal_le_ofReal (gaussian_density_lower mean eigen U hv he
        (by positivity) (releaseBox_deviation hd.le hm hx)))
  have hvmax : 0 < vmax := (hv.trans_le (he j).1).trans_le (he j).2
  have hsqrt : Real.sqrt ((2*Real.pi*vmax)^Fintype.card ι) =
      (2*Real.pi*vmax)^((Fintype.card ι:ℝ)/2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast_mul (by positivity : 0 ≤ 2*Real.pi*vmax)]
    congr 1
    ring
  have hid : c * (2*d)^Fintype.card ι =
      gaussianBoxLower (Fintype.card ι) ω d bμ vmin vmax := by
    dsimp only [c, gaussianBoxLower]
    rw [hsqrt]
    ring
  rw [Measure.map_apply hZ (releaseBox_measurable j ω d), releaseBox_volume j ω d hd.le,
    ← ENNReal.ofReal_mul hc, hid] at hl
  have hn : 0 ≤ gaussianBoxLower (Fintype.card ι) ω d bμ vmin vmax :=
    hid ▸ mul_nonneg hc (by positivity)
  simpa only [measureReal_def, ENNReal.toReal_ofReal hn] using
    ENNReal.toReal_mono (measure_ne_top μ _) hl

end
end MindFormal.A595Trade
