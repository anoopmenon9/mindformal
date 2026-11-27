import MindFormal.Tools.ScalarExit.Asymmetric
set_option linter.style.header false

namespace MindFormal.A699Shared
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology ScalarExit
open scoped NNReal ENNReal

/-- The OU scale grows without bound at the upper natural boundary. This
uniform positive density lower bound also covers zero restoring rate. -/
theorem ou_scale_lower {K : ℝ} (hK : 0 ≤ K) (d a b : ℝ) (hab : a ≤ b) :
    Real.exp (-K * d ^ 2) * (b - a) ≤ scale K d a b := by
  calc
    _ = ∫ y in a..b, Real.exp (-K * d ^ 2) := by
      simp only [intervalIntegral.integral_const, smul_eq_mul]
      ring
    _ ≤ scale K d a b := by
      apply intervalIntegral.integral_mono_on hab
        (intervalIntegrable_const) ((density_continuous K d).intervalIntegrable a b)
      intro y _
      apply Real.exp_le_exp.mpr
      nlinarith [mul_nonneg hK (sq_nonneg (y - d))]

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Takes a genuine scalar Brownian motion, measurable at each time and
continuous on every path, and any nonzero constant loading/nonnegative
restoring rate. Provides an almost surely finite downcrossing of every real
level by the constructed unreflected OU path, from any finite start. The
proof derives finite exits from Gaussian blocks and sends the upper
absorbing boundary to infinity using its proved scale law. Sol uses this
as the comparison in a perpetual native-survival contradiction; it assumes
neither an exit law nor recurrence of the state. -/
theorem ae_ou_downcross {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B μ)
    (hm : ∀ t, Measurable (B t)) (hc : ∀ ω, Continuous fun t ↦ B t ω)
    (h0 : ∀ ω, B 0 ω = 0) {ν σ : ℝ} (hν : 0 ≤ ν) (hσ : σ ≠ 0)
    (d x₀ a : ℝ) :
    ∀ᵐ ω ∂μ, ∃ t : ℝ≥0, ouPath ν d x₀ σ B t ω ≤ a := by
  by_cases hxa : x₀ ≤ a
  · exact .of_forall fun ω ↦ ⟨0, (ouPath_zero ν d x₀ σ B h0 ω).trans_le hxa⟩
  have hax : a < x₀ := lt_of_not_ge hxa
  let F := BrownianFiltration.singleton_natural hB hm
  let X := ouPath ν d x₀ σ B
  let K := ν / (4 * (σ / 2) ^ 2)
  have hK : 0 ≤ K := div_nonneg hν (by positivity)
  have hhalf : 2 * (σ / 2) = σ := by ring
  have hυ : σ / 2 ≠ 0 := div_ne_zero hσ (by norm_num)
  have hXc := ouPath_continuous ν d x₀ σ B hc
  have hXa := ouPath_adapted ν d x₀ σ B (F.adapted ()) hc
  have hX0 (ω) : X 0 ω = x₀ := ouPath_zero ν d x₀ σ B h0 ω
  have hXe := ouPath_equation ν d x₀ σ B hc
  let A : Set Ω := {ω | ∀ t : ℝ≥0, a < X t ω}
  have hb (b : ℝ) (hxb : x₀ < b) : μ.real A ≤ probability K d a b x₀ := by
    let c := (a + b) / 2
    let L := (b - a) / 2
    let Z := fun t ω ↦ X t ω - c
    have hab : a < b := hax.trans hxb
    have hL : 0 < L := by dsimp [L]; linarith
    have hZc (ω) : Continuous fun t ↦ Z t ω := (hXc ω).sub continuous_const
    have hZa : StronglyAdapted _ Z := fun t ↦ (hXa t).sub stronglyMeasurable_const
    have hZe := shifted_equation (fun _ : Unit ↦ B) () X ν d x₀ σ c hXe
    have hf := finite_exit_ae F () Z hZa hZc (L := L) hν hσ
      (fun ω s t _ ↦ ou_increments (fun _ : Unit ↦ B) () Z hZc
        ν (d - c) (x₀ - c) σ hZe ω s t)
    have hp := constructed_exit_probability F () hc h0 (d := d) hν hυ hab ⟨hax.le, hxb.le⟩
    simp only [hhalf] at hp
    apply (ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono_ae ?_)).trans_eq hp
    filter_upwards [hf] with ω hfin hA
    obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.mp hfin
    have hi : |Z 0 ω| ≤ L := by
      change |X 0 ω - c| ≤ L
      rw [hX0 ω]
      apply abs_le.mpr
      dsimp [c, L]
      constructor <;> linarith
    have hcontact := levelHit_contact (X := fun t ω ↦ |Z t ω|)
      (ω := ω) (hZc ω).abs hi ht.symm
    have hv : X t ω = b := by
      rcases (abs_eq hL.le).mp hcontact with hpos | hneg
      · dsimp [Z, c, L] at hpos
        linarith
      · have ha := hA t
        dsimp [Z, c, L] at hneg
        linarith
    change stoppedValue X (levelHit (fun t ω ↦ |X t ω - (a + b) / 2|)
      ((b - a) / 2)) ω = b
    change X (levelHit (fun t ω ↦ |Z t ω|) L ω).untopA ω = b
    rw [← ht]
    exact hv
  have hz : μ.real A = 0 := by
    by_contra hn
    have hpos : 0 < μ.real A := lt_of_le_of_ne measureReal_nonneg (Ne.symm hn)
    let C := Real.exp (-K * d ^ 2)
    have hC : 0 < C := Real.exp_pos _
    obtain ⟨b, hlarge⟩ := exists_gt (max x₀ (a + scale K d a x₀ / (μ.real A * C)))
    have hxb : x₀ < b := (le_max_left _ _).trans_lt hlarge
    have hab : a < b := hax.trans hxb
    have hd : scale K d a x₀ / (μ.real A * C) < b - a := by
      have hh := (le_max_right _ _).trans_lt hlarge
      linarith
    have hnumer := (div_lt_iff₀ (mul_pos hpos hC)).mp hd
    have hlower := ou_scale_lower hK d a b hab.le
    have hmul := mul_le_mul_of_nonneg_left hlower hpos.le
    have hlt : probability K d a b x₀ < μ.real A := by
      apply (div_lt_iff₀ (scale_pos K d hab)).mpr
      dsimp only [C] at hnumer
      nlinarith
    exact (not_lt_of_ge (hb b hxb)) hlt
  rw [measureReal_eq_zero_iff] at hz
  apply ae_iff.mpr
  simpa only [not_exists, not_le, A, X] using hz

end
end MindFormal.A699Shared
