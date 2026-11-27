import MindFormal.Tools.A726AnalyticReference.Coefficients
import MindFormal.Tools.A726AnalyticReference.Jets
import Mathlib.Analysis.Complex.LocallyUniformLimit

set_option linter.style.header false
set_option linter.style.longLine false

/-!
G19: the field's series composed with a holomorphic curve s₀ + y(w), y(0) = 0. The composite is
holomorphic, and its m-th Taylor coefficient is the finite sum of RC9.9: the terms with
j + |m'| ≤ m contribute b_{j,m'} [z^{m-j}] Π_h (Σ_{p=1}^{m} y_{h,p} z^p)^{m'_h}; the rest of the
series is of order w^{m+1}, since y is of order w. Pure analysis, no mind.
-/

namespace MindFormal.A726AnalyticReference
noncomputable section
open Polynomial Finset Filter Asymptotics Metric Set
open scoped Nat Topology

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The l-th component of the field's series along the curve s₀ + y(w). -/
def curveField (b : ℕ → (ι → ℕ) → ι → ℝ) (y : ℂ → ι → ℂ) (l : ι) (w : ℂ) : ℂ :=
  ∑' p : ℕ × (ι → ℕ), (b p.1 p.2 l : ℂ) * w ^ p.1 * ∏ h, y w h ^ p.2 h

omit [DecidableEq ι] in
/-- One term of the series is bounded by its coefficient's norm times the polyradius powers. -/
theorem term_norm_le (b : ℕ → (ι → ℕ) → ι → ℝ) (p : ℕ × (ι → ℕ)) (l : ι) {w : ℂ} {y : ι → ℂ}
    {ρw ρs : ℝ} (hw : ‖w‖ ≤ ρw) (hy : ∀ h, ‖y h‖ ≤ ρs) :
    ‖(b p.1 p.2 l : ℂ) * w ^ p.1 * ∏ h, y h ^ p.2 h‖ ≤ ‖b p.1 p.2‖ * ρw ^ p.1 * ρs ^ degree p.2 := by
  rw [norm_mul, norm_mul, norm_pow, norm_prod]
  have hb : ‖(b p.1 p.2 l : ℂ)‖ ≤ ‖b p.1 p.2‖ := by
    rw [Complex.norm_real]; exact norm_le_pi_norm (b p.1 p.2) l
  have hp : ∏ h, ‖y h ^ p.2 h‖ ≤ ρs ^ degree p.2 := by
    rw [degree, ← prod_pow_eq_pow_sum]
    exact Finset.prod_le_prod₀ (fun h _ ↦ norm_nonneg _) fun h _ ↦ by
      rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (hy h) _
  have h0 : 0 ≤ ρw := (norm_nonneg w).trans hw
  gcongr

omit [DecidableEq ι] in
theorem curveField_summable (b : ℕ → (ι → ℕ) → ι → ℝ) (y : ℂ → ι → ℂ) (l : ι) {w : ℂ}
    {ρw ρs : ℝ}
    (hsum : Summable fun p : ℕ × (ι → ℕ) ↦ ‖b p.1 p.2‖ * ρw ^ p.1 * ρs ^ degree p.2)
    (hw : ‖w‖ ≤ ρw) (hy : ∀ h, ‖y w h‖ ≤ ρs) :
    Summable fun p : ℕ × (ι → ℕ) ↦ (b p.1 p.2 l : ℂ) * w ^ p.1 * ∏ h, y w h ^ p.2 h :=
  Summable.of_norm_bounded hsum fun p ↦ term_norm_le b p l hw hy

omit [DecidableEq ι] in
/-- The composite is holomorphic on the disc where the curve stays in the polydisc. -/
theorem curveField_differentiableOn (b : ℕ → (ι → ℕ) → ι → ℝ) {y : ℂ → ι → ℂ} (l : ι)
    {r ρw ρs : ℝ}
    (hsum : Summable fun p : ℕ × (ι → ℕ) ↦ ‖b p.1 p.2‖ * ρw ^ p.1 * ρs ^ degree p.2)
    (hr : r ≤ ρw) (hy : DifferentiableOn ℂ y (ball 0 r))
    (hyb : ∀ w ∈ ball (0 : ℂ) r, ∀ h, ‖y w h‖ ≤ ρs) :
    DifferentiableOn ℂ (curveField b y l) (ball 0 r) := by
  have hyc : ∀ h, DifferentiableOn ℂ (fun w ↦ y w h) (ball 0 r) := differentiableOn_pi.mp hy
  refine Complex.differentiableOn_tsum_of_summable_norm hsum (fun p ↦ ?_) isOpen_ball fun p w hw ↦
    term_norm_le b p l ((mem_ball_zero_iff.mp hw).le.trans hr) (hyb w hw)
  exact (differentiableOn_const _).mul (differentiableOn_id.pow _) |>.mul
    (DifferentiableOn.fun_finsetProd fun h _ ↦ (hyc h).pow _)

/-- The pairs (j, m') with j + |m'| ≤ m, in the book's double-sum form. -/
def lowPairs (m : ℕ) : Finset (ℕ × (ι → ℕ)) :=
  (range (m + 1) ×ˢ lowIndices m).filter fun p ↦ degree p.2 ≤ m - p.1

theorem mem_lowPairs {m : ℕ} {p : ℕ × (ι → ℕ)} :
    p ∈ lowPairs m ↔ p.1 ∈ range (m + 1) ∧ p.2 ∈ lowIndices (m - p.1) := by
  simp only [lowPairs, mem_filter, mem_product, mem_lowIndices, Finset.mem_range]
  omega

theorem not_mem_lowPairs {m : ℕ} {p : ℕ × (ι → ℕ)} :
    p ∉ lowPairs m ↔ m + 1 ≤ p.1 + degree p.2 := by
  rw [mem_lowPairs, Finset.mem_range, mem_lowIndices]
  omega

theorem truncPoly_coeff {R : Type*} [CommSemiring R] (c : ℕ → R) (m k : ℕ) :
    (truncPoly c m).coeff k = if k ∈ Finset.Icc 1 m then c k else 0 := by
  simp only [truncPoly, finsetSum_coeff, coeff_C_mul_X_pow]
  rw [sum_ite_eq]

/-- A holomorphic coordinate vanishing at zero has the jets of its truncated Taylor polynomial. -/
theorem jetAgrees_truncPoly {f : ℂ → ℂ} {r : ℝ} (hr : 0 < r) (hf : DifferentiableOn ℂ f (ball 0 r))
    (h0 : f 0 = 0) (m : ℕ) : JetAgrees f (truncPoly (jet f) m) m := by
  refine ⟨hf.analyticAt (ball_mem_nhds 0 hr), fun k hk ↦ ?_⟩
  rw [truncPoly_coeff]
  split_ifs with h
  · rfl
  · have hk0 : k = 0 := by
      by_contra hne
      exact h (Finset.mem_Icc.mpr ⟨Nat.one_le_iff_ne_zero.mpr hne, hk⟩)
    subst hk0
    simp [jet, h0]

theorem tsum_split_indicator {β : Type*} {f : β → ℂ} (hf : Summable f) (s : Finset β) :
    ∑' x, f x = ∑ x ∈ s, f x + ∑' x, ((↑s : Set β)ᶜ).indicator f x := by
  rw [← _root_.tsum_subtype, hf.sum_add_tsum_compl]

/-- RC9.9's composition step: the m-th Taylor coefficient of the field along s₀ + y is the finite
sum Σ_{j=0}^{m} Σ_{|m'|≤m-j} b_{j,m'} [z^{m-j}] Π_h (Σ_{p=1}^{m} y_{h,p} z^p)^{m'_h}. -/
theorem jet_curveField (b : ℕ → (ι → ℕ) → ι → ℝ) {y : ℂ → ι → ℂ} (l : ι) {r ρw ρs : ℝ}
    (hsum : Summable fun p : ℕ × (ι → ℕ) ↦ ‖b p.1 p.2‖ * ρw ^ p.1 * ρs ^ degree p.2)
    (hr : 0 < r) (hrw : r ≤ ρw) (hs : 0 < ρs) (hy : DifferentiableOn ℂ y (ball 0 r))
    (hyb : ∀ w ∈ ball (0 : ℂ) r, ∀ h, ‖y w h‖ ≤ ρs) (hy0 : y 0 = 0) (m : ℕ) :
    jet (curveField b y l) m = ∑ j ∈ range (m + 1), ∑ e ∈ lowIndices (m - j),
      (b j e l : ℂ) * (∏ h, truncPoly (jet fun w ↦ y w h) m ^ e h).coeff (m - j) := by
  have hyc : ∀ h, DifferentiableOn ℂ (fun w ↦ y w h) (ball 0 r) := differentiableOn_pi.mp hy
  set A : Finset (ℕ × (ι → ℕ)) := lowPairs m
  let term : ℕ × (ι → ℕ) → ℂ → ℂ := fun p w ↦ (b p.1 p.2 l : ℂ) * w ^ p.1 * ∏ h, y w h ^ p.2 h
  let fin : ℂ → ℂ := fun w ↦ ∑ p ∈ A, term p w
  let Y : ι → ℂ[X] := fun h ↦ truncPoly (jet fun w ↦ y w h) m
  let PA : ℂ[X] := ∑ p ∈ A, C (b p.1 p.2 l : ℂ) * X ^ p.1 * ∏ h, Y h ^ p.2 h
  -- the finite part has the jets of the polynomial PA up to order m
  have hfin : JetAgrees fin PA m := by
    have hY : ∀ h, JetAgrees (fun w ↦ y w h) (Y h) m := fun h ↦
      jetAgrees_truncPoly hr (hyc h) (by simp [hy0]) m
    have ht : ∀ p ∈ A, JetAgrees (term p) (C (b p.1 p.2 l : ℂ) * X ^ p.1 * ∏ h, Y h ^ p.2 h) m := by
      intro p _
      have hprod := JetAgrees.prod univ (fun h _ ↦ (hY h).pow (p.2 h))
      have h := ((jetAgrees_const (b p.1 p.2 l : ℂ) m).mul (jetAgrees_pow p.1 m)).mul hprod
      convert h using 1
      funext w
      simp [term, prod_apply, mul_assoc]
    have hs := JetAgrees.sum A ht
    convert hs using 1
    funext w
    simp [fin, Finset.sum_apply]
  -- the composite is holomorphic, and differs from the finite part by O(w^{m+1})
  have hdiff := curveField_differentiableOn b l hsum hrw hy hyb
  have hfin_diff : DifferentiableOn ℂ fin (ball 0 r) := by
    refine DifferentiableOn.fun_sum fun p _ ↦ ?_
    exact (differentiableOn_const _).mul (differentiableOn_id.pow _) |>.mul
      (DifferentiableOn.fun_finsetProd fun h _ ↦ (hyc h).pow _)
  have htail : (fun w ↦ curveField b y l w - fin w) =O[𝓝 0] fun w ↦ w ^ (m + 1) := by
    obtain ⟨c, hc⟩ := ((hy.differentiableAt (ball_mem_nhds 0 hr)).isBigO_sub).bound
    obtain ⟨δ₀, hδ₀, hb⟩ := Metric.eventually_nhds_iff.mp hc
    set C1 : ℝ := max c 0 + 1
    have hC1 : 0 < C1 := by positivity
    have hρw : 0 < ρw := hr.trans_le hrw
    set M : ℝ := min (min δ₀ r) (min ρw (ρs / C1))
    have hM : 0 < M := by positivity
    set δ : ℝ := M / 2 with hδM
    have hδ : 0 < δ := by positivity
    have hδ₀' : δ < δ₀ := by
      have : M ≤ δ₀ := (min_le_left _ _).trans (min_le_left _ _)
      linarith [hδM]
    have hδr : δ < r := by
      have : M ≤ r := (min_le_left _ _).trans (min_le_right _ _)
      linarith [hδM]
    have hδw : δ ≤ ρw := by
      have : M ≤ ρw := (min_le_right _ _).trans (min_le_left _ _)
      linarith [hδM]
    have hδs : C1 * δ ≤ ρs := by
      have : M ≤ ρs / C1 := (min_le_right _ _).trans (min_le_right _ _)
      rw [← le_div_iff₀' hC1]; linarith [hδM]
    set S : ℝ := ∑' p : ℕ × (ι → ℕ), ‖b p.1 p.2‖ * ρw ^ p.1 * ρs ^ degree p.2
    refine IsBigO.of_bound ((δ ^ (m + 1))⁻¹ * S) ?_
    filter_upwards [ball_mem_nhds (0 : ℂ) hδ] with w hw
    have hw' : ‖w‖ < δ := mem_ball_zero_iff.mp hw
    have hyw : ‖y w‖ ≤ C1 * ‖w‖ := by
      have := hb (show dist w 0 < δ₀ by rw [dist_zero_right]; exact hw'.trans hδ₀')
      simp only [hy0, sub_zero] at this
      exact this.trans (mul_le_mul_of_nonneg_right ((le_max_left c 0).trans (by linarith))
        (norm_nonneg _))
    have hywh : ∀ h, ‖y w h‖ ≤ C1 * ‖w‖ := fun h ↦ (norm_le_pi_norm (y w) h).trans hyw
    have hwr : w ∈ ball (0 : ℂ) r := mem_ball_zero_iff.mpr (hw'.trans hδr)
    have hsumw := curveField_summable b y l hsum ((mem_ball_zero_iff.mp hwr).le.trans hrw)
      (hyb w hwr)
    have hsplit : curveField b y l w - fin w =
        ∑' p, ((↑A : Set (ℕ × (ι → ℕ)))ᶜ).indicator (fun p ↦ term p w) p := by
      change (∑' p, term p w) - fin w = _
      rw [tsum_split_indicator hsumw A]
      simp only [fin, term, add_sub_cancel_left]
    rw [hsplit, norm_pow, mul_comm _ (‖w‖ ^ (m + 1)), ← mul_assoc]
    refine tsum_of_norm_bounded ((hsum.hasSum).mul_left (‖w‖ ^ (m + 1) * (δ ^ (m + 1))⁻¹))
      fun p ↦ ?_
    by_cases hp : p ∈ A
    · rw [indicator_of_notMem (by simpa using hp), norm_zero]
      exact mul_nonneg (by positivity) (by positivity)
    · rw [indicator_of_mem (by simpa using hp)]
      have hD := not_mem_lowPairs.mp hp
      set D := p.1 + degree p.2
      have ha := norm_nonneg w
      have hterm : ‖term p w‖ ≤ ‖b p.1 p.2‖ * ‖w‖ ^ p.1 * (C1 * ‖w‖) ^ degree p.2 := by
        have := term_norm_le b p l (le_refl ‖w‖) (y := y w) (ρs := C1 * ‖w‖) hywh
        exact this
      have hpow : ‖w‖ ^ p.1 * (C1 * ‖w‖) ^ degree p.2 ≤
          ‖w‖ ^ (m + 1) * (δ ^ (m + 1))⁻¹ * (ρw ^ p.1 * ρs ^ degree p.2) := by
        have h1 : ‖w‖ ^ p.1 * (C1 * ‖w‖) ^ degree p.2 = C1 ^ degree p.2 * ‖w‖ ^ D := by
          rw [mul_pow, pow_add]; ring
        have h2 : ‖w‖ ^ D ≤ ‖w‖ ^ (m + 1) * δ ^ (D - (m + 1)) := by
          rw [show D = (m + 1) + (D - (m + 1)) by omega, pow_add, Nat.add_sub_cancel_left]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha hw'.le _) (by positivity)
        have h3 : C1 ^ degree p.2 * δ ^ (D - (m + 1)) * δ ^ (m + 1) ≤ ρw ^ p.1 * ρs ^ degree p.2 := by
          have : C1 ^ degree p.2 * δ ^ (D - (m + 1)) * δ ^ (m + 1) = δ ^ p.1 * (C1 * δ) ^ degree p.2 := by
            rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hD, mul_pow, pow_add]; ring
          rw [this]
          exact mul_le_mul (pow_le_pow_left₀ hδ.le hδw _) (pow_le_pow_left₀ (by positivity) hδs _)
            (by positivity) (by positivity)
        rw [h1]
        calc C1 ^ degree p.2 * ‖w‖ ^ D
            ≤ C1 ^ degree p.2 * (‖w‖ ^ (m + 1) * δ ^ (D - (m + 1))) :=
              mul_le_mul_of_nonneg_left h2 (by positivity)
          _ = ‖w‖ ^ (m + 1) * (δ ^ (m + 1))⁻¹ *
                (C1 ^ degree p.2 * δ ^ (D - (m + 1)) * δ ^ (m + 1)) := by
              field_simp
          _ ≤ _ := mul_le_mul_of_nonneg_left h3 (by positivity)
      calc ‖term p w‖ ≤ ‖b p.1 p.2‖ * ‖w‖ ^ p.1 * (C1 * ‖w‖) ^ degree p.2 := hterm
        _ = ‖b p.1 p.2‖ * (‖w‖ ^ p.1 * (C1 * ‖w‖) ^ degree p.2) := by ring
        _ ≤ ‖b p.1 p.2‖ * (‖w‖ ^ (m + 1) * (δ ^ (m + 1))⁻¹ * (ρw ^ p.1 * ρs ^ degree p.2)) :=
          mul_le_mul_of_nonneg_left hpow (norm_nonneg _)
        _ = _ := by ring
  -- the m-th coefficient
  have hzero := iteratedDeriv_eq_zero_of_isBigO hr (hdiff.sub hfin_diff) htail m le_rfl
  have hA : AnalyticAt ℂ (curveField b y l) 0 := hdiff.analyticAt (ball_mem_nhds 0 hr)
  have hsub : iteratedDeriv m (curveField b y l - fin) 0 =
      iteratedDeriv m (curveField b y l) 0 - iteratedDeriv m fin 0 :=
    iteratedDeriv_sub hA.contDiffAt hfin.1.contDiffAt
  have hjet : jet (curveField b y l) m = PA.coeff m := by
    rw [← hfin.2 m le_rfl, jet, jet]
    rw [hsub, sub_eq_zero] at hzero
    rw [hzero]
  rw [hjet]
  simp only [PA, finsetSum_coeff, mul_assoc, coeff_C_mul]
  rw [sum_finset_product A (range (m + 1)) (fun j ↦ lowIndices (m - j)) fun p ↦ mem_lowPairs]
  refine sum_congr rfl fun j hj ↦ sum_congr rfl fun e _ ↦ ?_
  rw [coeff_X_pow_mul', ite_eq_left (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))]

end
end MindFormal.A726AnalyticReference
