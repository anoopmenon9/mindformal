import MindFormal.Tools.A726AnalyticReference.Composition
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecificLimits.Basic

set_option linter.style.header false
set_option linter.style.longLine false

/-!
G19: RC9.9's convergence step. Under the certificate, successive integration on the complex time
disc |w| < 2R, starting from the entering state, stays in the state ball of radius R_s and is a
contraction there; its limit is holomorphic, satisfies the ODE with the field, and stays within
|w|K of the start. Pure analysis, no mind.
-/

namespace MindFormal.A726AnalyticReference
noncomputable section
open Finset Filter Metric Set
open scoped Topology

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A primitive on the disc of radius ρ vanishing at zero (Morera's theorem gives one). -/
def discPrimitive {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (g : ℂ → E) (ρ : ℝ) :
    ℂ → E :=
  open scoped Classical in
  if h : ∃ G : ℂ → E, G 0 = 0 ∧ ∀ z ∈ ball (0 : ℂ) ρ, HasDerivAt G (g z) z then
    Classical.choose h else 0

theorem discPrimitive_spec {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {g : ℂ → E} {ρ : ℝ} (hg : DifferentiableOn ℂ g (ball 0 ρ)) :
    discPrimitive g ρ 0 = 0 ∧ ∀ z ∈ ball (0 : ℂ) ρ, HasDerivAt (discPrimitive g ρ) (g z) z := by
  have h : ∃ G : ℂ → E, G 0 = 0 ∧ ∀ z ∈ ball (0 : ℂ) ρ, HasDerivAt G (g z) z :=
    hg.isExactOn_ball.with_val_at 0 0
  classical
  rw [discPrimitive, dite_eq_left h]
  exact Classical.choose_spec h

/-- On the disc, a function with derivative g and value zero at zero is at most C|w| when |g| ≤ C. -/
theorem norm_le_of_deriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {G g : ℂ → E} {ρ C : ℝ} (h0 : G 0 = 0)
    (hd : ∀ z ∈ ball (0 : ℂ) ρ, HasDerivAt G (g z) z) (hb : ∀ z ∈ ball (0 : ℂ) ρ, ‖g z‖ ≤ C)
    {w : ℂ} (hw : w ∈ ball (0 : ℂ) ρ) : ‖G w‖ ≤ C * ‖w‖ := by
  have h0m : (0 : ℂ) ∈ ball (0 : ℂ) ρ := mem_ball_self (pos_of_mem_ball hw)
  have h := (convex_ball (0 : ℂ) ρ).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun z hz ↦ (hd z hz).hasDerivWithinAt) hb h0m hw
  simpa [h0] using h

/-- The entering state as a complex vector. -/
def startC (s₀ : ι → ℝ) : ι → ℂ := fun h ↦ (s₀ h : ℂ)

omit [DecidableEq ι] in
/-- The certificate's norm bound is nonnegative: the polydisc contains its center. -/
theorem ConvergenceCertificate.bound_nonneg {b : ℕ → (ι → ℕ) → ι → ℝ} {s₀ : ι → ℝ}
    {R Rs K L : ℝ} (hc : ConvergenceCertificate b s₀ R Rs K L) : 0 ≤ K := by
  have hR := hc.radius_pos
  have hRs := hc.state_radius_pos
  exact (norm_nonneg _).trans (hc.bound 0 (startC s₀) (by rw [norm_zero]; positivity)
    fun h ↦ by simp only [startC, sub_self, norm_zero]; positivity)

omit [DecidableEq ι] in
/-- Along a holomorphic curve within the state polydisc, the field is holomorphic. -/
theorem field_along_differentiableOn (b : ℕ → (ι → ℕ) → ι → ℝ) (s₀ : ι → ℝ) {R Rs : ℝ}
    (hsum : Summable fun p : ℕ × (ι → ℕ) ↦ ‖b p.1 p.2‖ * (2 * R) ^ p.1 * (2 * Rs) ^ degree p.2)
    {φ : ℂ → ι → ℂ} (hφ : DifferentiableOn ℂ φ (ball 0 (2 * R)))
    (hφb : ∀ w ∈ ball (0 : ℂ) (2 * R), ∀ h, ‖φ w h - s₀ h‖ ≤ 2 * Rs) :
    DifferentiableOn ℂ (fun w ↦ complexField b s₀ w (φ w)) (ball 0 (2 * R)) := by
  refine differentiableOn_pi.mpr fun l ↦ ?_
  have hy : DifferentiableOn ℂ (fun w h ↦ φ w h - s₀ h) (ball 0 (2 * R)) :=
    hφ.sub (differentiableOn_const (startC s₀))
  exact curveField_differentiableOn b l hsum le_rfl hy hφb

/-- The successive integrations: φ₀ = s₀ and φ_{k+1}(w) = s₀ + ∫₀^w F(ζ, φ_k(ζ)) dζ. -/
def picardIterate (b : ℕ → (ι → ℕ) → ι → ℝ) (s₀ : ι → ℝ) (R : ℝ) : ℕ → ℂ → ι → ℂ
  | 0 => fun _ ↦ startC s₀
  | k + 1 => fun w ↦ startC s₀ +
      discPrimitive (fun z ↦ complexField b s₀ z (picardIterate b s₀ R k z)) (2 * R) w

omit [DecidableEq ι] in
theorem norm_sub_start_le {s₀ : ι → ℝ} {z : ι → ℂ} {r : ℝ} (hz : ‖z - startC s₀‖ ≤ r) (h : ι) :
    ‖z h - s₀ h‖ ≤ r :=
  (norm_le_pi_norm (z - startC s₀) h).trans hz

omit [DecidableEq ι] in
/-- RC9.9's convergence certificate yields a holomorphic solution on the disc |w| < 2R, starting
at s₀ and within |w|K of it: successive integration is a contraction into the state ball. -/
theorem holomorphic_solution {b : ℕ → (ι → ℕ) → ι → ℝ} {s₀ : ι → ℝ} {R Rs K L : ℝ}
    (hc : ConvergenceCertificate b s₀ R Rs K L) :
    ∃ φ : ℂ → ι → ℂ, DifferentiableOn ℂ φ (ball 0 (2 * R)) ∧ φ 0 = startC s₀ ∧
      (∀ w ∈ ball (0 : ℂ) (2 * R), ‖φ w - startC s₀‖ ≤ ‖w‖ * K) ∧
      ∀ w ∈ ball (0 : ℂ) (2 * R), HasDerivAt φ (complexField b s₀ w (φ w)) w := by
  have hρ : 0 < 2 * R := by have := hc.radius_pos; positivity
  have hRs := hc.state_radius_pos
  have hK : 0 ≤ K := hc.bound_nonneg
  set L' : ℝ := max L 0
  have hL' : 0 ≤ L' := le_max_right _ _
  have hq : (2 * R) * L' < 1 := by
    rcases le_total L 0 with h | h
    · simp [L', max_eq_right h]
    · simpa [L', max_eq_left h] using hc.contraction
  set q : ℝ := (2 * R) * L'
  have hq0 : 0 ≤ q := mul_nonneg hρ.le hL'
  have hlip : ∀ (w : ℂ) (z z' : ι → ℂ), ‖w‖ ≤ (2 * R) → (∀ h, ‖z h - s₀ h‖ ≤ 2 * Rs) →
      (∀ h, ‖z' h - s₀ h‖ ≤ 2 * Rs) →
      ‖complexField b s₀ w z - complexField b s₀ w z'‖ ≤ L' * ‖z - z'‖ := fun w z z' hw hz hz' ↦
    (hc.lipschitz w z z' hw hz hz').trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (norm_nonneg _))
  have hinside : (2 * R) * K ≤ 2 * Rs := by have := hc.inside; linarith
  set φ := picardIterate b s₀ R
  -- the iterates are holomorphic and stay within |w|K of the start
  have hinv : ∀ k, DifferentiableOn ℂ (φ k) (ball 0 (2 * R)) ∧
      ∀ w ∈ ball (0 : ℂ) (2 * R), ‖φ k w - startC s₀‖ ≤ ‖w‖ * K := by
    intro k
    induction k with
    | zero => exact ⟨differentiableOn_const _, fun w _ ↦ by
        simp only [φ, picardIterate, sub_self, norm_zero]; exact mul_nonneg (norm_nonneg _) hK⟩
    | succ k ih =>
      have hb : ∀ w ∈ ball (0 : ℂ) (2 * R), ∀ h, ‖φ k w h - s₀ h‖ ≤ 2 * Rs := fun w hw h ↦
        norm_sub_start_le ((ih.2 w hw).trans ((mul_le_mul_of_nonneg_right
          (mem_ball_zero_iff.mp hw).le hK).trans hinside)) h
      have hg := field_along_differentiableOn b s₀ hc.summable ih.1 hb
      obtain ⟨h0, hd⟩ := discPrimitive_spec hg
      refine ⟨(differentiableOn_const _).add fun z hz ↦ (hd z hz).differentiableAt.differentiableWithinAt,
        fun w hw ↦ ?_⟩
      have := norm_le_of_deriv h0 hd (fun z hz ↦ hc.bound z (φ k z)
        (mem_ball_zero_iff.mp hz).le (hb z hz)) hw
      simpa [φ, picardIterate, mul_comm] using this
  have hbk : ∀ k, ∀ w ∈ ball (0 : ℂ) (2 * R), ∀ h, ‖φ k w h - s₀ h‖ ≤ 2 * Rs := fun k w hw h ↦
    norm_sub_start_le (((hinv k).2 w hw).trans ((mul_le_mul_of_nonneg_right
      (mem_ball_zero_iff.mp hw).le hK).trans hinside)) h
  have hgk : ∀ k, DifferentiableOn ℂ (fun z ↦ complexField b s₀ z (φ k z)) (ball 0 (2 * R)) := fun k ↦
    field_along_differentiableOn b s₀ hc.summable (hinv k).1 (hbk k)
  -- successive differences shrink geometrically
  have hdiff : ∀ k, ∀ w ∈ ball (0 : ℂ) (2 * R), ‖φ (k + 1) w - φ k w‖ ≤ q ^ k * ((2 * R) * K) := by
    intro k
    induction k with
    | zero =>
      intro w hw
      have h := (hinv 1).2 w hw
      simp only [pow_zero, one_mul]
      have hw' := (mem_ball_zero_iff.mp hw).le
      calc ‖φ 1 w - φ 0 w‖ = ‖φ 1 w - startC s₀‖ := rfl
        _ ≤ ‖w‖ * K := h
        _ ≤ (2 * R) * K := mul_le_mul_of_nonneg_right hw' hK
    | succ k ih =>
      intro w hw
      obtain ⟨h0a, hda⟩ := discPrimitive_spec (hgk (k + 1))
      obtain ⟨h0b, hdb⟩ := discPrimitive_spec (hgk k)
      have hD : ∀ z ∈ ball (0 : ℂ) (2 * R), HasDerivAt
          (fun z ↦ discPrimitive (fun z ↦ complexField b s₀ z (φ (k + 1) z)) (2 * R) z -
            discPrimitive (fun z ↦ complexField b s₀ z (φ k z)) (2 * R) z)
          (complexField b s₀ z (φ (k + 1) z) - complexField b s₀ z (φ k z)) z :=
        fun z hz ↦ (hda z hz).sub (hdb z hz)
      have hB : ∀ z ∈ ball (0 : ℂ) (2 * R),
          ‖complexField b s₀ z (φ (k + 1) z) - complexField b s₀ z (φ k z)‖ ≤ L' * (q ^ k * ((2 * R) * K)) :=
        fun z hz ↦ (hlip z _ _ (mem_ball_zero_iff.mp hz).le (hbk (k + 1) z hz) (hbk k z hz)).trans
          (mul_le_mul_of_nonneg_left (ih z hz) hL')
      have h := norm_le_of_deriv (by simp [h0a, h0b]) hD hB hw
      have he : φ (k + 2) w - φ (k + 1) w =
          discPrimitive (fun z ↦ complexField b s₀ z (φ (k + 1) z)) (2 * R) w -
            discPrimitive (fun z ↦ complexField b s₀ z (φ k z)) (2 * R) w := by
        simp only [φ, picardIterate]; abel
      rw [he]
      calc _ ≤ L' * (q ^ k * ((2 * R) * K)) * ‖w‖ := h
        _ ≤ L' * (q ^ k * ((2 * R) * K)) * (2 * R) :=
          mul_le_mul_of_nonneg_left (mem_ball_zero_iff.mp hw).le (by positivity)
        _ = q ^ (k + 1) * ((2 * R) * K) := by rw [pow_succ]; ring
  -- the limit
  have hgeo : HasSum (fun k ↦ q ^ k * ((2 * R) * K)) ((1 - q)⁻¹ * ((2 * R) * K)) :=
    (hasSum_geometric_of_lt_one hq0 hq).mul_right _
  set ψ : ℂ → ι → ℂ := fun w ↦ startC s₀ + ∑' k, (φ (k + 1) w - φ k w)
  have hsumw : ∀ w ∈ ball (0 : ℂ) (2 * R), Summable fun k ↦ φ (k + 1) w - φ k w := fun w hw ↦
    Summable.of_norm_bounded hgeo.summable fun k ↦ hdiff k w hw
  have hψd : DifferentiableOn ℂ ψ (ball 0 (2 * R)) := by
    refine (differentiableOn_const _).add (Complex.differentiableOn_tsum_of_summable_norm
      hgeo.summable (fun k ↦ (hinv (k + 1)).1.sub (hinv k).1) isOpen_ball fun k w hw ↦ hdiff k w hw)
  have htail : ∀ n, ∀ w ∈ ball (0 : ℂ) (2 * R), ‖ψ w - φ n w‖ ≤ q ^ n * ((1 - q)⁻¹ * ((2 * R) * K)) := by
    intro n w hw
    have hs := hsumw w hw
    have hsplit : ψ w - φ n w = ∑' k, (φ (k + n + 1) w - φ (k + n) w) := by
      have h1 := hs.sum_add_tsum_nat_add n
      have h2 : ∑ k ∈ range n, (φ (k + 1) w - φ k w) = φ n w - startC s₀ := by
        rw [sum_range_sub (fun k ↦ φ k w)]; rfl
      change startC s₀ + ∑' k, (φ (k + 1) w - φ k w) - φ n w = _
      rw [← h1, h2]
      abel
    rw [hsplit]
    refine tsum_of_norm_bounded (hgeo.mul_left (q ^ n)) fun k ↦ ?_
    · have := hdiff (k + n) w hw
      calc ‖φ (k + n + 1) w - φ (k + n) w‖ ≤ q ^ (k + n) * ((2 * R) * K) := this
        _ = q ^ n * (q ^ k * ((2 * R) * K)) := by rw [pow_add]; ring
  have hε : Tendsto (fun n ↦ q ^ n * ((1 - q)⁻¹ * ((2 * R) * K))) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq).mul_const ((1 - q)⁻¹ * ((2 * R) * K))
  have hψb : ∀ w ∈ ball (0 : ℂ) (2 * R), ‖ψ w - startC s₀‖ ≤ ‖w‖ * K := by
    intro w hw
    have hlim : Tendsto (fun n ↦ φ n w - startC s₀) atTop (𝓝 (ψ w - startC s₀)) := by
      have h := (hsumw w hw).hasSum.tendsto_sum_nat
      have he : ∀ n, ∑ k ∈ range n, (φ (k + 1) w - φ k w) = φ n w - startC s₀ := fun n ↦ by
        rw [sum_range_sub (fun k ↦ φ k w)]; rfl
      simp only [he] at h
      simpa [ψ] using h
    exact le_of_tendsto' hlim.norm fun n ↦ (hinv n).2 w hw
  have hψbh : ∀ w ∈ ball (0 : ℂ) (2 * R), ∀ h, ‖ψ w h - s₀ h‖ ≤ 2 * Rs := fun w hw h ↦
    norm_sub_start_le ((hψb w hw).trans ((mul_le_mul_of_nonneg_right
      (mem_ball_zero_iff.mp hw).le hK).trans hinside)) h
  -- the limit is a fixed point of successive integration
  have hg := field_along_differentiableOn b s₀ hc.summable hψd hψbh
  obtain ⟨hG0, hGd⟩ := discPrimitive_spec hg
  set G := discPrimitive (fun z ↦ complexField b s₀ z (ψ z)) (2 * R)
  have hfix : ∀ w ∈ ball (0 : ℂ) (2 * R), ψ w = startC s₀ + G w := by
    intro w hw
    have hbound : ∀ n, ‖ψ w - (startC s₀ + G w)‖ ≤
        q ^ (n + 1) * ((1 - q)⁻¹ * ((2 * R) * K)) + L' * (q ^ n * ((1 - q)⁻¹ * ((2 * R) * K))) * (2 * R) := by
      intro n
      obtain ⟨h0n, hdn⟩ := discPrimitive_spec (hgk n)
      have hD : ∀ z ∈ ball (0 : ℂ) (2 * R), HasDerivAt
          (fun z ↦ discPrimitive (fun z ↦ complexField b s₀ z (φ n z)) (2 * R) z - G z)
          (complexField b s₀ z (φ n z) - complexField b s₀ z (ψ z)) z :=
        fun z hz ↦ (hdn z hz).sub (hGd z hz)
      have hB : ∀ z ∈ ball (0 : ℂ) (2 * R), ‖complexField b s₀ z (φ n z) - complexField b s₀ z (ψ z)‖ ≤
          L' * (q ^ n * ((1 - q)⁻¹ * ((2 * R) * K))) := fun z hz ↦
        (hlip z _ _ (mem_ball_zero_iff.mp hz).le (hbk n z hz) (hψbh z hz)).trans
          (mul_le_mul_of_nonneg_left (by rw [norm_sub_rev]; exact htail n z hz) hL')
      have h := norm_le_of_deriv (by simp [h0n, hG0]) hD hB hw
      have he : φ (n + 1) w - (startC s₀ + G w) =
          discPrimitive (fun z ↦ complexField b s₀ z (φ n z)) (2 * R) w - G w := by
        simp only [φ, picardIterate]; abel
      calc ‖ψ w - (startC s₀ + G w)‖ ≤ ‖ψ w - φ (n + 1) w‖ + ‖φ (n + 1) w - (startC s₀ + G w)‖ :=
            norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ ≤ _ := by
          rw [he]
          refine add_le_add (htail (n + 1) w hw) (h.trans ?_)
          exact mul_le_mul_of_nonneg_left (mem_ball_zero_iff.mp hw).le
            (mul_nonneg hL' (by have := htail n w hw; exact (norm_nonneg _).trans this))
    have hlim : Tendsto (fun n ↦ q ^ (n + 1) * ((1 - q)⁻¹ * ((2 * R) * K)) +
        L' * (q ^ n * ((1 - q)⁻¹ * ((2 * R) * K))) * (2 * R)) atTop (𝓝 0) := by
      have h1 := hε.comp (tendsto_add_atTop_nat 1)
      have h2 := (hε.const_mul L').mul_const (2 * R)
      simpa using h1.add h2
    exact sub_eq_zero.mp (norm_le_zero_iff.mp (ge_of_tendsto' hlim hbound))
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) (2 * R) := mem_ball_self hρ
  refine ⟨ψ, hψd, by rw [hfix 0 h0, hG0, add_zero], hψb, fun w hw ↦ ?_⟩
  have heq : (fun z ↦ startC s₀ + G z) =ᶠ[𝓝 w] ψ :=
    Filter.eventually_of_mem (isOpen_ball.mem_nhds hw) fun z hz ↦ (hfix z hz).symm
  exact ((hGd w hw).const_add (startC s₀)).congr_of_eventuallyEq heq.symm

end
end MindFormal.A726AnalyticReference
