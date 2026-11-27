import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Ring.Lemmas
import Mathlib.Topology.Algebra.InfiniteSum.Real

set_option linter.style.header false
set_option linter.style.longLine false

/-!
G19's evaluated coefficients (RC9.9, RC10.4). A vector field on a finite coordinate list is given
on its patch by the multivariate power series `Σ_{j,m} b_{j,m} w^j (s - s₀)^m`, with numerical
coefficient vectors `b_{j,m}`; the state coefficients `s_m` of its solution are the finite
recursion (RC9.9), each a finite sum of numbers already evaluated. Pure analysis, no mind.
-/

namespace MindFormal.A726AnalyticReference
noncomputable section
open Finset Polynomial

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- RC9.9: the total degree |m| = Σ_h m_h of a state multi-index. -/
def degree (m : ι → ℕ) : ℕ := ∑ h, m h

/-- RC9.9: the state multi-indices of total degree at most k (a finite set). -/
def lowIndices (k : ℕ) : Finset (ι → ℕ) :=
  (Fintype.piFinset fun _ ↦ range (k + 1)).filter fun m ↦ degree m ≤ k

theorem mem_lowIndices {k : ℕ} {m : ι → ℕ} : m ∈ lowIndices k ↔ degree m ≤ k := by
  simp only [lowIndices, mem_filter, Fintype.mem_piFinset, mem_range, and_iff_right_iff_imp]
  intro hm h
  have : m h ≤ degree m := single_le_sum (fun _ _ ↦ Nat.zero_le _) (mem_univ h)
  omega

/-- RC9.9: the polynomial Σ_{p=1}^{m} c_p z^p. -/
def truncPoly {R : Type*} [CommSemiring R] (c : ℕ → R) (m : ℕ) : R[X] :=
  ∑ p ∈ Icc 1 m, C (c p) * X ^ p

/-- RC9.9, the evaluated state coefficients: s₀ is the entering state and
s_{m+1} = (m+1)⁻¹ Σ_{j=0}^{m} Σ_{|m'|≤m-j} b_{j,m'} [z^{m-j}] Π_h (Σ_{p=1}^{m} s_{h,p} z^p)^{m'_h},
the bracket the ordinary coefficient of a polynomial. Every coefficient is a finite sum of numbers
already evaluated; no future path or operator exponential is an argument. -/
def seriesCoeff (b : ℕ → (ι → ℕ) → ι → ℝ) (s₀ : ι → ℝ) : ℕ → ι → ℝ
  | 0 => s₀
  | m + 1 => fun l ↦ ((m : ℝ) + 1)⁻¹ * ∑ j ∈ range (m + 1), ∑ e ∈ lowIndices (m - j),
      b j e l * (∏ h, (∑ p ∈ (Icc 1 m).attach,
        C (seriesCoeff b s₀ p.1 h) * X ^ p.1) ^ e h).coeff (m - j)
decreasing_by exact Nat.lt_succ_of_le (mem_Icc.mp p.2).2

theorem seriesCoeff_zero (b : ℕ → (ι → ℕ) → ι → ℝ) (s₀ : ι → ℝ) : seriesCoeff b s₀ 0 = s₀ := by
  rw [seriesCoeff]

theorem seriesCoeff_succ (b : ℕ → (ι → ℕ) → ι → ℝ) (s₀ : ι → ℝ) (m : ℕ) (l : ι) :
    seriesCoeff b s₀ (m + 1) l = ((m : ℝ) + 1)⁻¹ * ∑ j ∈ range (m + 1), ∑ e ∈ lowIndices (m - j),
      b j e l * (∏ h, truncPoly (fun p ↦ seriesCoeff b s₀ p h) m ^ e h).coeff (m - j) := by
  rw [seriesCoeff]
  simp only [truncPoly]
  congr 1
  refine sum_congr rfl fun j _ ↦ sum_congr rfl fun e _ ↦ ?_
  congr 3
  exact prod_congr rfl fun h _ ↦ by
    rw [sum_attach (Icc 1 m) fun p ↦ C (seriesCoeff b s₀ p h) * X ^ p]

/-- RC9.9: the evaluated series s̄(w) = Σ_m s_m w^m at a real local time. -/
def seriesPath (b : ℕ → (ι → ℕ) → ι → ℝ) (s₀ : ι → ℝ) (t : ℝ) : ι → ℝ :=
  ∑' m, t ^ m • seriesCoeff b s₀ m

theorem seriesPath_zero (b : ℕ → (ι → ℕ) → ι → ℝ) (s₀ : ι → ℝ) : seriesPath b s₀ 0 = s₀ := by
  rw [seriesPath, tsum_eq_single 0 fun m hm ↦ by simp [zero_pow hm]]
  simp [seriesCoeff_zero]

/-- The patch's field at a real time and state: Σ_{j,m} b_{j,m} t^j (s - s₀)^m. -/
def realField (b : ℕ → (ι → ℕ) → ι → ℝ) (s₀ : ι → ℝ) (t : ℝ) (s : ι → ℝ) : ι → ℝ :=
  fun l ↦ ∑' p : ℕ × (ι → ℕ), b p.1 p.2 l * t ^ p.1 * ∏ h, (s h - s₀ h) ^ p.2 h

/-- Its holomorphic extension: the same series at a complex time and state. -/
def complexField (b : ℕ → (ι → ℕ) → ι → ℝ) (s₀ : ι → ℝ) (w : ℂ) (z : ι → ℂ) : ι → ℂ :=
  fun l ↦ ∑' p : ℕ × (ι → ℕ), (b p.1 p.2 l : ℂ) * w ^ p.1 * ∏ h, (z h - s₀ h) ^ p.2 h

/-- RC9.9's convergence certificate, in the book's terms: on the closed complex polydisc of radii
2R > 0 and 2R_s > 0 about (0, s₀) the field's series converges absolutely (there it is
holomorphic), its norm is at most K and its state Lipschitz constant at most L, with 2RK < R_s
and 2RL < 1. -/
structure ConvergenceCertificate (b : ℕ → (ι → ℕ) → ι → ℝ) (s₀ : ι → ℝ) (R Rs K L : ℝ) :
    Prop where
  radius_pos : 0 < R
  state_radius_pos : 0 < Rs
  summable : Summable fun p : ℕ × (ι → ℕ) ↦ ‖b p.1 p.2‖ * (2 * R) ^ p.1 * (2 * Rs) ^ degree p.2
  bound : ∀ (w : ℂ) (z : ι → ℂ), ‖w‖ ≤ 2 * R → (∀ h, ‖z h - s₀ h‖ ≤ 2 * Rs) →
    ‖complexField b s₀ w z‖ ≤ K
  lipschitz : ∀ (w : ℂ) (z z' : ι → ℂ), ‖w‖ ≤ 2 * R → (∀ h, ‖z h - s₀ h‖ ≤ 2 * Rs) →
    (∀ h, ‖z' h - s₀ h‖ ≤ 2 * Rs) → ‖complexField b s₀ w z - complexField b s₀ w z'‖ ≤ L * ‖z - z'‖
  inside : 2 * R * K < Rs
  contraction : 2 * R * L < 1

end
end MindFormal.A726AnalyticReference
