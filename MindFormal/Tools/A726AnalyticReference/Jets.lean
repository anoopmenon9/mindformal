import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Algebra.Polynomial.Coeff

set_option linter.style.header false
set_option linter.style.longLine false

/-!
G19: Taylor coefficients at zero of holomorphic functions of one complex variable, and their
algebra. Up to a fixed order the coefficients of a product, sum or power are those of the
corresponding polynomials (Leibniz's rule), and a function of order `w^{m+1}` has no coefficient
below `m+1` (Cauchy's estimate on small circles). Pure analysis, no mind.
-/

namespace MindFormal.A726AnalyticReference
noncomputable section
open Polynomial Finset Filter Asymptotics Metric Set
open scoped Nat Topology

/-- The n-th Taylor coefficient of f at zero, f⁽ⁿ⁾(0)/n!. -/
def jet (f : ℂ → ℂ) (n : ℕ) : ℂ := iteratedDeriv n f 0 / n !

/-- f is analytic at zero and its Taylor coefficients of order at most m are P's. -/
def JetAgrees (f : ℂ → ℂ) (P : ℂ[X]) (m : ℕ) : Prop :=
  AnalyticAt ℂ f 0 ∧ ∀ k ≤ m, jet f k = P.coeff k

/-- Leibniz's rule in Taylor coefficients: those of a product are the Cauchy product. -/
theorem jet_mul {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) (n : ℕ) :
    jet (f * g) n = ∑ x ∈ antidiagonal n, jet f x.1 * jet g x.2 := by
  rw [Nat.sum_antidiagonal_eq_sum_range_succ_mk, jet,
    iteratedDeriv_mul hf.contDiffAt hg.contDiffAt, sum_div]
  refine sum_congr rfl fun i hi ↦ ?_
  have hin : i ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hi)
  have hc : ((n.choose i : ℕ) : ℂ) * (i ! : ℂ) * ((n - i)! : ℂ) = n ! := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hin
  have h1 : (i ! : ℂ) ≠ 0 := by exact_mod_cast i.factorial_ne_zero
  have h2 : ((n - i)! : ℂ) ≠ 0 := by exact_mod_cast (n - i).factorial_ne_zero
  have h3 : ((n.choose i : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hin).ne'
  simp only [jet]
  rw [← hc]
  field_simp

theorem JetAgrees.mul {f g : ℂ → ℂ} {P Q : ℂ[X]} {m : ℕ} (hf : JetAgrees f P m)
    (hg : JetAgrees g Q m) : JetAgrees (f * g) (P * Q) m := by
  refine ⟨hf.1.mul hg.1, fun k hk ↦ ?_⟩
  rw [jet_mul hf.1 hg.1, coeff_mul]
  refine sum_congr rfl fun x hx ↦ ?_
  have hx' := mem_antidiagonal.mp hx
  rw [hf.2 x.1 (by omega), hg.2 x.2 (by omega)]

theorem jetAgrees_const (c : ℂ) (m : ℕ) : JetAgrees (fun _ ↦ c) (C c) m := by
  refine ⟨analyticAt_const, fun k _ ↦ ?_⟩
  rw [jet, iteratedDeriv_const, coeff_C]
  split_ifs <;> simp_all

theorem JetAgrees.pow {f : ℂ → ℂ} {P : ℂ[X]} {m : ℕ} (hf : JetAgrees f P m) (e : ℕ) :
    JetAgrees (f ^ e) (P ^ e) m := by
  induction e with
  | zero =>
    have h := jetAgrees_const 1 m
    rw [map_one] at h
    exact h
  | succ e ih => rw [pow_succ, pow_succ]; exact ih.mul hf

theorem JetAgrees.prod {α : Type*} (s : Finset α) {f : α → ℂ → ℂ} {P : α → ℂ[X]} {m : ℕ}
    (hf : ∀ a ∈ s, JetAgrees (f a) (P a) m) : JetAgrees (∏ a ∈ s, f a) (∏ a ∈ s, P a) m := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h := jetAgrees_const 1 m
    rw [map_one] at h
    exact h
  | insert a s ha ih =>
    rw [prod_insert ha, prod_insert ha]
    exact (hf a (mem_insert_self a s)).mul (ih fun b hb ↦ hf b (mem_insert_of_mem hb))

theorem JetAgrees.add {f g : ℂ → ℂ} {P Q : ℂ[X]} {m : ℕ} (hf : JetAgrees f P m)
    (hg : JetAgrees g Q m) : JetAgrees (f + g) (P + Q) m := by
  refine ⟨hf.1.add hg.1, fun k hk ↦ ?_⟩
  rw [jet, iteratedDeriv_add hf.1.contDiffAt hg.1.contDiffAt, add_div, coeff_add,
    ← hf.2 k hk, ← hg.2 k hk, jet, jet]

theorem JetAgrees.sum {α : Type*} (s : Finset α) {f : α → ℂ → ℂ} {P : α → ℂ[X]} {m : ℕ}
    (hf : ∀ a ∈ s, JetAgrees (f a) (P a) m) : JetAgrees (∑ a ∈ s, f a) (∑ a ∈ s, P a) m := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h := jetAgrees_const 0 m
    rw [map_zero] at h
    exact h
  | insert a s ha ih =>
    rw [sum_insert ha, sum_insert ha]
    exact (hf a (mem_insert_self a s)).add (ih fun b hb ↦ hf b (mem_insert_of_mem hb))

theorem jetAgrees_pow (j m : ℕ) : JetAgrees (fun w ↦ w ^ j) (X ^ j) m := by
  refine ⟨(analyticAt_id).pow j, fun k _ ↦ ?_⟩
  rw [jet, iteratedDeriv_fun_pow_zero, coeff_X_pow]
  split_ifs with h
  · subst h; exact div_self (Nat.cast_ne_zero.mpr k.factorial_ne_zero)
  · simp

/-- A function holomorphic near zero and of order w^{m+1} there has no Taylor coefficient of
order at most m: Cauchy's estimate on circles of radius ε gives |f⁽ᵏ⁾(0)| ≤ k! c ε^{m+1-k}. -/
theorem iteratedDeriv_eq_zero_of_isBigO {f : ℂ → ℂ} {r : ℝ} {m : ℕ} (hr : 0 < r)
    (hf : DifferentiableOn ℂ f (ball 0 r)) (ho : f =O[𝓝 0] fun w ↦ w ^ (m + 1)) :
    ∀ k ≤ m, iteratedDeriv k f 0 = 0 := by
  intro k hk
  obtain ⟨c, hc⟩ := ho.bound
  obtain ⟨ε₀, hε₀, hb⟩ := Metric.eventually_nhds_iff.mp hc
  have hbound : ∀ ε ∈ Ioo 0 (min ε₀ r),
      ‖iteratedDeriv k f 0‖ ≤ k ! * c * ε ^ (m + 1 - k) := by
    intro ε hε
    have hε₁ : ε < ε₀ := hε.2.trans_le (min_le_left _ _)
    have hε₂ : ε < r := hε.2.trans_le (min_le_right _ _)
    have hd : DiffContOnCl ℂ f (ball 0 ε) := by
      apply DifferentiableOn.diffContOnCl
      rw [closure_ball 0 hε.1.ne']
      exact hf.mono (closedBall_subset_ball hε₂)
    have hs : ∀ z ∈ sphere (0 : ℂ) ε, ‖f z‖ ≤ c * ε ^ (m + 1) := by
      intro z hz
      have hz' : ‖z‖ = ε := by simpa using hz
      have := hb (show dist z 0 < ε₀ by rw [dist_zero_right, hz']; exact hε₁)
      simpa [norm_pow, hz'] using this
    have h := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le k hε.1 hd hs
    calc ‖iteratedDeriv k f 0‖ ≤ k ! * (c * ε ^ (m + 1)) / ε ^ k := h
      _ = k ! * c * ε ^ (m + 1 - k) := by
        have hε0 : ε ^ k ≠ 0 := pow_ne_zero k hε.1.ne'
        have he : ε ^ (m + 1) = ε ^ (m + 1 - k) * ε ^ k := by
          rw [← pow_add, Nat.sub_add_cancel (by omega)]
        rw [he]
        field_simp
  have hlim : Tendsto (fun ε : ℝ ↦ (k ! : ℝ) * c * ε ^ (m + 1 - k)) (𝓝[>] 0) (𝓝 0) := by
    have hcont : Continuous fun ε : ℝ ↦ (k ! : ℝ) * c * ε ^ (m + 1 - k) := by fun_prop
    have h0 : (k ! : ℝ) * c * (0 : ℝ) ^ (m + 1 - k) = 0 := by
      rw [zero_pow (by omega), mul_zero]
    have ht := (hcont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    rwa [h0] at ht
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ‖iteratedDeriv k f 0‖ ≤ (k ! : ℝ) * c * ε ^ (m + 1 - k) := by
    have hpos : 0 < min ε₀ r := lt_min hε₀ hr
    filter_upwards [Ioo_mem_nhdsGT hpos] with ε hε using hbound ε hε
  exact norm_le_zero_iff.mp (ge_of_tendsto hlim hev)

end
end MindFormal.A726AnalyticReference
