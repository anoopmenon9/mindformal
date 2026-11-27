import MindFormal.Tools.A726AnalyticReference.Picard
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Calculus.Deriv.Prod

set_option linter.style.header false
set_option linter.style.longLine false

/-!
G19, the analytic reference on one patch. Under RC9.9's convergence certificate, the evaluated
coefficients of the recursion are the Taylor coefficients of the holomorphic solution, so the
evaluated series converges for |t| < 2R, solves the field's equation there, stays within |t|K of
the entering state, has Cauchy's coefficient bound ‖s_m‖ ≤ 2RK/(2R)^m and the remainder bound
2RK(|t|/2R)^{m+1}/(1-|t|/2R) after degree m. Pure analysis, no mind.
-/

namespace MindFormal.A726AnalyticReference
noncomputable section
open Finset Filter Metric Set Polynomial
open scoped Nat Topology

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] [DecidableEq ι] in
theorem truncPoly_congr {R : Type*} [CommSemiring R] {c c' : ℕ → R} (m : ℕ)
    (h : ∀ p, 1 ≤ p → p ≤ m → c p = c' p) : truncPoly c m = truncPoly c' m :=
  sum_congr rfl fun p hp ↦ by
    rw [h p (Finset.mem_Icc.mp hp).1 (Finset.mem_Icc.mp hp).2]

omit [Fintype ι] [DecidableEq ι] in
theorem truncPoly_map (c : ℕ → ℝ) (m : ℕ) :
    truncPoly (fun p ↦ (c p : ℂ)) m = (truncPoly c m).map (algebraMap ℝ ℂ) := by
  simp [truncPoly, Polynomial.map_sum]

/-- The evaluated coefficients are the Taylor coefficients of the holomorphic solution. -/
theorem jet_solution {b : ℕ → (ι → ℕ) → ι → ℝ} {s₀ : ι → ℝ} {R Rs K L : ℝ}
    (hc : ConvergenceCertificate b s₀ R Rs K L) {sol : ℂ → ι → ℂ}
    (hsold : DifferentiableOn ℂ sol (ball 0 (2 * R))) (hsol0 : sol 0 = startC s₀)
    (hsolb : ∀ w ∈ ball (0 : ℂ) (2 * R), ‖sol w - startC s₀‖ ≤ ‖w‖ * K)
    (hsole : ∀ w ∈ ball (0 : ℂ) (2 * R), HasDerivAt sol (complexField b s₀ w (sol w)) w) :
    ∀ m h, jet (fun w ↦ sol w h) m = (seriesCoeff b s₀ m h : ℂ) := by
  have hρ : 0 < 2 * R := by have := hc.radius_pos; positivity
  have hRs := hc.state_radius_pos
  have hK : 0 ≤ K := hc.bound_nonneg
  have hin : 2 * R * K < 2 * Rs := by have := hc.inside; linarith
  have hb : ∀ w ∈ ball (0 : ℂ) (2 * R), ∀ h, ‖sol w h - s₀ h‖ ≤ 2 * Rs := fun w hw h ↦
    norm_sub_start_le ((hsolb w hw).trans ((mul_le_mul_of_nonneg_right
      (mem_ball_zero_iff.mp hw).le hK).trans hin.le)) h
  have hcomp : ∀ h, DifferentiableOn ℂ (fun w ↦ sol w h) (ball 0 (2 * R)) := differentiableOn_pi.mp hsold
  have han : ∀ h, AnalyticAt ℂ (fun w ↦ sol w h) 0 := fun h ↦
    (hcomp h).analyticAt (ball_mem_nhds 0 hρ)
  have hy : DifferentiableOn ℂ (fun w h ↦ sol w h - s₀ h) (ball 0 (2 * R)) :=
    hsold.sub (differentiableOn_const (startC s₀))
  -- the jets of the displaced coordinates are those of the coordinates, from order one
  have hjy : ∀ h p, 1 ≤ p → jet (fun w ↦ sol w h - s₀ h) p = jet (fun w ↦ sol w h) p := by
    intro h p hp
    simp only [jet]
    rw [iteratedDeriv_fun_sub (han h).contDiffAt contDiffAt_const, iteratedDeriv_const]
    simp [show p ≠ 0 by omega]
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro h
    rcases m with _ | m
    · simp [jet, hsol0, startC, seriesCoeff_zero]
    · -- sol_h' is the field's h-th component along the curve
      have hderiv : deriv (fun w ↦ sol w h) =ᶠ[𝓝 0] curveField b (fun w e ↦ sol w e - s₀ e) h := by
        filter_upwards [ball_mem_nhds (0 : ℂ) hρ] with w hw
        exact ((hasDerivAt_pi.mp (hsole w hw)) h).deriv
      have hstep : jet (fun w ↦ sol w h) (m + 1) =
          ((m : ℂ) + 1)⁻¹ * jet (curveField b (fun w e ↦ sol w e - s₀ e) h) m := by
        simp only [jet]
        rw [iteratedDeriv_succ', hderiv.iteratedDeriv_eq m, Nat.factorial_succ]
        push_cast
        have : (m ! : ℂ) ≠ 0 := by exact_mod_cast m.factorial_ne_zero
        have : (m : ℂ) + 1 ≠ 0 := by exact_mod_cast m.succ_ne_zero
        field_simp
      rw [hstep, jet_curveField b h hc.summable hρ le_rfl (by positivity) hy hb
        (by funext e; simp [hsol0, startC]) m, seriesCoeff_succ]
      have htr : ∀ e, truncPoly (jet fun w ↦ sol w e - s₀ e) m =
          (truncPoly (fun p ↦ seriesCoeff b s₀ p e) m).map (algebraMap ℝ ℂ) := by
        intro e
        rw [← truncPoly_map]
        refine truncPoly_congr m fun p hp hpm ↦ ?_
        rw [hjy e p hp, ih p (by omega) e]
      simp only [htr, ← Polynomial.map_pow, ← Polynomial.map_prod, coeff_map]
      push_cast
      rfl

omit [DecidableEq ι] in
/-- At real arguments the complex extension is the real field. -/
theorem complexField_ofReal (b : ℕ → (ι → ℕ) → ι → ℝ) (s₀ : ι → ℝ) (t : ℝ) (z : ι → ℝ) :
    complexField b s₀ t (fun h ↦ (z h : ℂ)) = fun l ↦ (realField b s₀ t z l : ℂ) := by
  funext l
  have hterm : ∀ p : ℕ × (ι → ℕ), ((b p.1 p.2 l : ℂ) * (t : ℂ) ^ p.1 *
      ∏ e, ((z e : ℂ) - (s₀ e : ℂ)) ^ p.2 e) =
      ((b p.1 p.2 l * t ^ p.1 * ∏ e, (z e - s₀ e) ^ p.2 e : ℝ) : ℂ) := by
    intro p; push_cast; ring
  simp only [complexField, realField, hterm, ← Complex.ofReal_tsum]

omit [DecidableEq ι] in
theorem norm_ofReal_vec (v : ι → ℝ) : ‖fun h ↦ (v h : ℂ)‖ = ‖v‖ := by
  apply le_antisymm
  · exact (pi_norm_le_iff_of_nonneg (norm_nonneg v)).mpr fun h ↦ by
      rw [Complex.norm_real]; exact norm_le_pi_norm v h
  · exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun h ↦ by
      rw [← Complex.norm_real]; exact norm_le_pi_norm (fun h ↦ (v h : ℂ)) h

omit [DecidableEq ι] in
/-- On the real polydisc the real field is L-Lipschitz in the state, from the certificate. -/
theorem realField_lipschitz {b : ℕ → (ι → ℕ) → ι → ℝ} {s₀ : ι → ℝ} {R Rs K L : ℝ}
    (hc : ConvergenceCertificate b s₀ R Rs K L) {t : ℝ} (ht : |t| ≤ 2 * R) {z z' : ι → ℝ}
    (hz : ‖z - s₀‖ ≤ 2 * Rs) (hz' : ‖z' - s₀‖ ≤ 2 * Rs) :
    ‖realField b s₀ t z - realField b s₀ t z'‖ ≤ L * ‖z - z'‖ := by
  have hb : ∀ v : ι → ℝ, ‖v - s₀‖ ≤ 2 * Rs → ∀ h, ‖(v h : ℂ) - (s₀ h : ℂ)‖ ≤ 2 * Rs :=
    fun v hv h ↦ by
      rw [← Complex.ofReal_sub, Complex.norm_real]
      exact (norm_le_pi_norm (v - s₀) h).trans hv
  have h := hc.lipschitz t (fun h ↦ (z h : ℂ)) (fun h ↦ (z' h : ℂ))
    (by rw [Complex.norm_real, Real.norm_eq_abs]; exact ht) (hb z hz) (hb z' hz')
  rw [complexField_ofReal, complexField_ofReal] at h
  have e1 : (fun l ↦ (realField b s₀ t z l : ℂ)) - (fun l ↦ (realField b s₀ t z' l : ℂ)) =
      fun l ↦ ((realField b s₀ t z - realField b s₀ t z') l : ℂ) := by
    funext l; simp
  have e2 : (fun h ↦ (z h : ℂ)) - (fun h ↦ (z' h : ℂ)) = fun h ↦ ((z - z') h : ℂ) := by
    funext l; simp
  rwa [e1, e2, norm_ofReal_vec, norm_ofReal_vec] at h

/-- **G19 on one patch.** RC9.9's convergence certificate for the field's series about (0, s₀):
the evaluated series s̄(t) = Σ s_m t^m converges for |t| < 2R and solves s̄' = 𝔟(t, s̄) there with
s̄(0) = s₀; it stays within |t|K of s₀; Cauchy's estimate bounds ‖s_m‖ ≤ 2RK/(2R)^m for m ≥ 1;
and the remainder after degree m is at most 2RK(|t|/2R)^{m+1}/(1-|t|/2R). -/
theorem analytic_patch {b : ℕ → (ι → ℕ) → ι → ℝ} {s₀ : ι → ℝ} {R Rs K L : ℝ}
    (hc : ConvergenceCertificate b s₀ R Rs K L) :
    (∀ m, 1 ≤ m → ‖seriesCoeff b s₀ m‖ ≤ 2 * R * K / (2 * R) ^ m) ∧
    (∀ t : ℝ, |t| < 2 * R → HasSum (fun m ↦ t ^ m • seriesCoeff b s₀ m) (seriesPath b s₀ t)) ∧
    seriesPath b s₀ 0 = s₀ ∧
    (∀ t : ℝ, |t| < 2 * R → ‖seriesPath b s₀ t - s₀‖ ≤ |t| * K) ∧
    (∀ t : ℝ, |t| < 2 * R → ∀ m, ‖seriesPath b s₀ t -
        ∑ k ∈ range (m + 1), t ^ k • seriesCoeff b s₀ k‖ ≤
      2 * R * K * (|t| / (2 * R)) ^ (m + 1) / (1 - |t| / (2 * R))) ∧
    (∀ t : ℝ, |t| < 2 * R →
      HasDerivAt (seriesPath b s₀) (realField b s₀ t (seriesPath b s₀ t)) t) := by
  obtain ⟨sol, hsold, hsol0, hsolb, hsole⟩ := holomorphic_solution hc
  have hρ : 0 < 2 * R := by have := hc.radius_pos; positivity
  have hRs := hc.state_radius_pos
  have hK : 0 ≤ K := hc.bound_nonneg
  have hjet := jet_solution hc hsold hsol0 hsolb hsole
  have hcomp : ∀ h, DifferentiableOn ℂ (fun w ↦ sol w h) (ball 0 (2 * R)) := differentiableOn_pi.mp hsold
  -- the complex Taylor series
  have hsumC : ∀ z ∈ ball (0 : ℂ) (2 * R), ∀ h,
      HasSum (fun n ↦ z ^ n * (seriesCoeff b s₀ n h : ℂ)) (sol z h) := by
    intro z hz h
    have := Complex.hasSum_taylorSeries_on_ball (hcomp h) hz
    convert this using 1
    funext n
    rw [← hjet n h, jet, sub_zero, smul_eq_mul, smul_eq_mul]
    field_simp
  -- at a real time the series is real and is the real part of sol
  have hreal : ∀ t : ℝ, |t| < 2 * R →
      HasSum (fun m ↦ t ^ m • seriesCoeff b s₀ m) (fun h ↦ (sol t h).re) ∧
        ∀ h, sol t h = ((sol t h).re : ℂ) := by
    intro t ht
    have hz : (t : ℂ) ∈ ball (0 : ℂ) (2 * R) := by
      rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]; exact ht
    refine ⟨Pi.hasSum.mpr fun h ↦ ?_, fun h ↦ ?_⟩
    · have := Complex.reCLM.hasSum (hsumC t hz h)
      simpa [← Complex.ofReal_pow] using this
    · have := Complex.imCLM.hasSum (hsumC t hz h)
      simp only [Complex.imCLM_apply, ← Complex.ofReal_pow, ← Complex.ofReal_mul,
        Complex.ofReal_im] at this
      exact Complex.ext rfl (by simpa using this.unique hasSum_zero)
  have hpath : ∀ t : ℝ, |t| < 2 * R → seriesPath b s₀ t = fun h ↦ (sol t h).re := fun t ht ↦
    (hreal t ht).1.tsum_eq
  have hcast : ∀ t : ℝ, |t| < 2 * R → ∀ h, sol t h = (seriesPath b s₀ t h : ℂ) := by
    intro t ht h
    rw [hpath t ht]; exact (hreal t ht).2 h
  have hS : ∀ t : ℝ, |t| < 2 * R → HasSum (fun m ↦ t ^ m • seriesCoeff b s₀ m) (seriesPath b s₀ t) :=
    fun t ht ↦ by rw [hpath t ht]; exact (hreal t ht).1
  have h0 : |(0 : ℝ)| < 2 * R := by simpa using hρ
  -- Cauchy's estimate
  have hcoef : ∀ m, 1 ≤ m → ‖seriesCoeff b s₀ m‖ ≤ 2 * R * K / (2 * R) ^ m := by
    intro m hm
    have hRHS : 0 ≤ 2 * R * K / (2 * R) ^ m := by positivity
    refine (pi_norm_le_iff_of_nonneg hRHS).mpr fun h ↦ ?_
    have hr : ∀ r ∈ Ioo 0 (2 * R), ‖seriesCoeff b s₀ m h‖ ≤ r * K / r ^ m := by
      intro r hr
      have hd : DiffContOnCl ℂ (fun w ↦ sol w h - s₀ h) (ball 0 r) := by
        apply DifferentiableOn.diffContOnCl
        rw [closure_ball 0 hr.1.ne']
        exact ((hcomp h).sub (differentiableOn_const _)).mono (closedBall_subset_ball hr.2)
      have hs : ∀ z ∈ sphere (0 : ℂ) r, ‖sol z h - s₀ h‖ ≤ r * K := by
        intro z hz
        have hz' : ‖z‖ = r := by simpa using hz
        have hzb : z ∈ ball (0 : ℂ) (2 * R) := by rw [mem_ball_zero_iff, hz']; exact hr.2
        exact (norm_sub_start_le (hsolb z hzb) h).trans (by rw [hz'])
      have hC := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le m hr.1 hd hs
      have hsame : iteratedDeriv m (fun w ↦ sol w h - s₀ h) 0 = iteratedDeriv m (fun w ↦ sol w h) 0 := by
        rw [iteratedDeriv_fun_sub ((hcomp h).analyticAt (ball_mem_nhds 0 hρ)).contDiffAt
          contDiffAt_const, iteratedDeriv_const]
        simp [show m ≠ 0 by omega]
      have hj := hjet m h
      rw [jet, ← hsame] at hj
      have hmf : (0 : ℝ) < m ! := by exact_mod_cast m.factorial_pos
      have : ‖(seriesCoeff b s₀ m h : ℂ)‖ ≤ r * K / r ^ m := by
        rw [← hj, norm_div, Complex.norm_natCast, div_le_iff₀ hmf]
        calc _ ≤ m ! * (r * K) / r ^ m := hC
          _ = r * K / r ^ m * m ! := by ring
      simpa [Complex.norm_real] using this
    have hlim : Tendsto (fun r : ℝ ↦ r * K / r ^ m) (𝓝[<] (2 * R)) (𝓝 (2 * R * K / (2 * R) ^ m)) := by
      have hcont : ContinuousAt (fun r : ℝ ↦ r * K / r ^ m) (2 * R) :=
        (continuousAt_id.mul continuousAt_const).div (continuousAt_id.pow m) (pow_ne_zero m hρ.ne')
      exact hcont.tendsto.mono_left nhdsWithin_le_nhds
    exact ge_of_tendsto hlim (Filter.eventually_of_mem (Ioo_mem_nhdsLT hρ) hr)
  refine ⟨hcoef, hS, ?_, ?_, ?_, ?_⟩
  · -- the start
    funext h
    rw [hpath 0 h0]
    have := congrFun hsol0 h
    simp only [Complex.ofReal_zero] at this ⊢
    rw [this]; simp [startC]
  · -- within |t|K of the start
    intro t ht
    have hz : (t : ℂ) ∈ ball (0 : ℂ) (2 * R) := by
      rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]; exact ht
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun h ↦ ?_
    have := norm_sub_start_le (hsolb t hz) h
    rw [hcast t ht h, Complex.norm_real] at this
    simpa [Real.norm_eq_abs, ← Complex.ofReal_sub] using this
  · -- the remainder after degree m
    intro t ht m
    set q : ℝ := |t| / (2 * R)
    have hq0 : 0 ≤ q := by positivity
    have hq1 : q < 1 := (div_lt_one hρ).mpr ht
    have hsplit := (hS t ht).summable.sum_add_tsum_nat_add (m + 1)
    rw [(hS t ht).tsum_eq] at hsplit
    rw [← hsplit, add_sub_cancel_left]
    have hgeo : HasSum (fun k ↦ 2 * R * K * q ^ (m + 1) * q ^ k)
        (2 * R * K * q ^ (m + 1) * (1 - q)⁻¹) :=
      (hasSum_geometric_of_lt_one hq0 hq1).mul_left _
    refine (tsum_of_norm_bounded hgeo fun k ↦ ?_).trans_eq (by rw [div_eq_mul_inv])
    rw [norm_smul, norm_pow, Real.norm_eq_abs]
    have hk := hcoef (k + (m + 1)) (by omega)
    calc |t| ^ (k + (m + 1)) * ‖seriesCoeff b s₀ (k + (m + 1))‖
        ≤ |t| ^ (k + (m + 1)) * (2 * R * K / (2 * R) ^ (k + (m + 1))) :=
          mul_le_mul_of_nonneg_left hk (by positivity)
      _ = 2 * R * K * q ^ (m + 1) * q ^ k := by
          simp only [q, div_pow, pow_add]
          field_simp
  · -- the equation
    intro t ht
    have hz : (t : ℂ) ∈ ball (0 : ℂ) (2 * R) := by
      rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]; exact ht
    refine hasDerivAt_pi.mpr fun h ↦ ?_
    have hd := ((hasDerivAt_pi.mp (hsole t hz)) h).real_of_complex
    have hev : (fun x : ℝ ↦ (sol x h).re) =ᶠ[𝓝 t] fun x ↦ seriesPath b s₀ x h := by
      have hopen : IsOpen {x : ℝ | |x| < 2 * R} := isOpen_lt continuous_abs continuous_const
      filter_upwards [hopen.mem_nhds ht] with x hx
      rw [hcast x hx h, Complex.ofReal_re]
    refine (hd.congr_of_eventuallyEq hev.symm).congr_deriv ?_
    have hterm : ∀ p : ℕ × (ι → ℕ), ((b p.1 p.2 h : ℂ) * (t : ℂ) ^ p.1 *
        ∏ e, ((seriesPath b s₀ t e : ℂ) - (s₀ e : ℂ)) ^ p.2 e) =
        ((b p.1 p.2 h * t ^ p.1 * ∏ e, (seriesPath b s₀ t e - s₀ e) ^ p.2 e : ℝ) : ℂ) := by
      intro p; push_cast; ring
    simp only [complexField, realField, hcast t ht, hterm, ← Complex.ofReal_tsum, Complex.ofReal_re]

end
end MindFormal.A726AnalyticReference
