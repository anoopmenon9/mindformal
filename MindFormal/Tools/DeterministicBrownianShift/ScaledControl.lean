import MindFormal.Tools.DeterministicBrownianShift.AnisotropicTube
set_option linter.style.header false

/-! CT1's original scalar amplitudes, activity-only control energy and exact
unequal-amplitude product. All derivatives and normalizations are calculated. -/

namespace MindFormal.DeterministicBrownianShift.Joint
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal
open ItoFiltration

variable {J : Type*}

/-- CT1 C6: normalize the raw innovation control by its own positive
scalar loading. This keeps each relation/value zero control exactly zero. -/
def normalizedControl (s : J → ℝ) (h : J → ℝ → ℝ) (j : J) (t : ℝ) : ℝ :=
  h j t / s j

/-- CT1 C6: normalizing an absolutely continuous raw path by a constant
loading preserves absolute continuity on the declared finite horizon. -/
theorem normalizedControl_ac (H : ℝ≥0) (s : J → ℝ) (h : J → ℝ → ℝ)
    (hac : ∀ j, AbsolutelyContinuousOnInterval (h j) 0 (H : ℝ)) (j : J) :
    AbsolutelyContinuousOnInterval (normalizedControl s h j) 0 (H : ℝ) := by
  change AbsolutelyContinuousOnInterval (fun t ↦ h j t / s j) 0 (H : ℝ)
  simpa only [div_eq_mul_inv, mul_comm] using
    (hac j).const_mul (s j)⁻¹

/-- CT1 C6: the normalized derivative is the raw derivative divided by
the same scalar loading, including the nondifferentiable null exceptions. -/
theorem normalizedControl_deriv (s : J → ℝ) (h : J → ℝ → ℝ) (j : J) (t : ℝ) :
    deriv (normalizedControl s h j) t = deriv (h j) t / s j := by
  exact deriv_div_const (s j)

/-- CT1 C6: raw finite energy constructs the time-L² normalized
derivative, without taking an energy identity as a certificate premise. -/
theorem normalizedControl_memLp (H : ℝ≥0) (s : J → ℝ) (h : J → ℝ → ℝ)
    (hc : ∀ j, MemLp (deriv (h j)) 2 (volume.restrict (Ioc (0 : ℝ) (H : ℝ))))
    (j : J) :
    MemLp (deriv (normalizedControl s h j)) 2
      (volume.restrict (Ioc (0 : ℝ) (H : ℝ))) := by
  have he : deriv (normalizedControl s h j) = fun t ↦ deriv (h j) t / s j :=
    funext (normalizedControl_deriv s h j)
  rw [he]
  simpa only [div_eq_mul_inv] using (hc j).mul_const (s j)⁻¹

/-- CT1 C6: the standard-source radius b/s has exactly the printed
spectral parameter pi²*s²*T/(8*b²), with no maximum-loading relaxation. -/
theorem scaled_spectral_parameter (H s b : ℝ) :
    BrownianAbsorption.ell H (b / s) = Real.pi ^ 2 * s ^ 2 * H / (8 * b ^ 2) := by
  unfold BrownianAbsorption.ell
  rw [div_pow]
  simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
  ring

/-- CT1 C6: the original loaded strict tube and the normalized strict
tube are pointwise equivalent. The radius and the control use the same
coordinate's loading; contact and the complete time interval are preserved. -/
theorem scaled_tube_iff {s b B h : ℝ} (hs : 0 < s) :
    |B - h / s| < b / s ↔ |s * B - h| < b := by
  have he : B - h / s = (s * B - h) / s := by
    field_simp
  rw [he, abs_div, abs_of_pos hs]
  exact div_lt_div_iff_of_pos_right hs

variable [Fintype J]

/-- CT1 C6: exact likelihood energy is the sum over controlled activity
coordinates of the raw derivative square divided by its own loading square.
Zero relation/value controls remove only their control energy, not their noise. -/
theorem normalizedControl_energy (H : ℝ≥0) (s : J → ℝ) (h : J → ℝ → ℝ)
    (hc : ∀ j, MemLp (deriv (h j)) 2 (volume.restrict (Ioc (0 : ℝ) (H : ℝ))))
    (activity : Finset J) (hzero : ∀ j, j ∉ activity → h j = fun _ ↦ 0) :
    (∫ t in Ioc (0 : ℝ) (H : ℝ), ∑ j, (deriv (normalizedControl s h j) t) ^ 2) =
      ∑ j ∈ activity, ∫ t in Ioc (0 : ℝ) (H : ℝ), (deriv (h j) t) ^ 2 / (s j) ^ 2 := by
  classical
  have hi (j) : Integrable (fun t ↦ (deriv (normalizedControl s h j) t) ^ 2)
      (volume.restrict (Ioc (0 : ℝ) (H : ℝ))) :=
    (memLp_two_iff_integrable_sq (normalizedControl_memLp H s h hc j).aestronglyMeasurable).mp
      (normalizedControl_memLp H s h hc j)
  rw [integral_finsetSum Finset.univ (fun j _ ↦ hi j)]
  simp_rw [normalizedControl_deriv, div_pow]
  symm
  apply Finset.sum_subset (Finset.subset_univ activity)
  intro j _ hj
  rw [hzero j hj]
  simp

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›} {B : J → ℝ≥0 → Ω → ℝ}

/-- CT1 C6: exact positive printed price on the original independent
Brownian ground, with every scalar innovation present, individual amplitudes,
finite-energy zero-start activity controls and zero nonactivity controls.
The full native certificate is a separate event inclusion, not a premise here. -/
theorem ct1_scaled_tube_price (hB : BrownianFiltration μ ℱ B)
    {H : ℝ≥0} (hH : 0 < H) (s : J → ℝ) (hs : ∀ j, 0 < s j)
    (h : J → ℝ → ℝ)
    (hac : ∀ j, AbsolutelyContinuousOnInterval (h j) 0 (H : ℝ))
    (h₀ : ∀ j, h j 0 = 0)
    (hc : ∀ j, MemLp (deriv (h j)) 2 (volume.restrict (Ioc (0 : ℝ) (H : ℝ))))
    (activity : Finset J) (hzero : ∀ j, j ∉ activity → h j = fun _ ↦ 0)
    {b : ℝ} (hb : 0 < b) :
    let p₀ := ∏ j, BrownianAbsorption.lowerFactor
      (Real.pi ^ 2 * (s j) ^ 2 * (H : ℝ) / (8 * b ^ 2))
    let Econtrol := ∑ j ∈ activity, ∫ t in Ioc (0 : ℝ) (H : ℝ),
      (deriv (h j) t) ^ 2 / (s j) ^ 2
    0 < p₀ ^ 2 * Real.exp (-Econtrol) ∧
      p₀ ^ 2 * Real.exp (-Econtrol) ≤
        μ.real {ω | ∀ j, ∀ t ≤ H, |s j * B j t ω - h j (t : ℝ)| < b} := by
  have hh₀ (j) : normalizedControl s h j 0 = 0 := by
    simp only [normalizedControl, h₀, zero_div]
  have hp := absolutelyContinuous_anisotropic_lower_bound hB hH
    (normalizedControl s h) (normalizedControl_ac H s h hac) hh₀
    (normalizedControl_memLp H s h hc) (fun j ↦ b / s j) (fun j ↦ div_pos hb (hs j))
  simp_rw [scaled_spectral_parameter] at hp
  rw [normalizedControl_energy H s h hc activity hzero] at hp
  have he : {ω | ∀ j, ∀ t ≤ H,
      |B j t ω - normalizedControl s h j (t : ℝ)| < b / s j} =
      {ω | ∀ j, ∀ t ≤ H, |s j * B j t ω - h j (t : ℝ)| < b} := by
    ext ω
    simp only [mem_ofPred_eq, normalizedControl]
    exact forall_congr' fun j ↦ forall_congr' fun t ↦
      forall_congr' fun _ ↦ scaled_tube_iff (hs j)
  rwa [he] at hp

end
end MindFormal.DeterministicBrownianShift.Joint
