import Mathlib.Probability.Moments.Variance
import MindFormal.Run.StateAdapter
import MindTag

set_option linter.style.header false
set_option linter.style.longLine false

/-! 19.38's reference arithmetic: the finite closeness game (SD17–SD19) and the four-node
centipede (SD20–SD22). -/
namespace MindFormal.A705SupportPrograms
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped BigOperators

/-- SD17: own squared-distance loss when the target is `γ` times the actual group mean of `N`
numbers, own number `z` included, the others' mean `zbar`. -/
def closenessLoss (N : ℕ) (γ z zbar : ℝ) : ℝ := (z - γ / N * (z + (N - 1) * zbar)) ^ 2

/-- SD17's reply coefficient `h_N = γ(N-1)/(N-γ)`. -/
def replyCoeff (N : ℕ) (γ : ℝ) : ℝ := γ * (N - 1) / (N - γ)

/-- SD17: the loss factors through the reply coefficient. -/
theorem closenessLoss_eq {N : ℕ} (hN : 2 ≤ N) {γ : ℝ} (hγ1 : γ < 1) (z zbar : ℝ) :
    closenessLoss N γ z zbar = (1 - γ / N) ^ 2 * (z - replyCoeff N γ * zbar) ^ 2 := by
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hNγ : (N : ℝ) - γ ≠ 0 := by linarith
  have hN0 : (N : ℝ) ≠ 0 := by linarith
  unfold closenessLoss replyCoeff
  rw [← mul_pow]
  congr 1
  field_simp
  ring

theorem replyCoeff_mem {N : ℕ} (hN : 2 ≤ N) {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    0 < replyCoeff N γ ∧ replyCoeff N γ < 1 := by
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  unfold replyCoeff
  constructor
  · exact div_pos (mul_pos hγ0 (by linarith)) (by linarith)
  · rw [div_lt_one (by linarith)]
    nlinarith

/-- 19.38, clause 4 (SD17–SD19): the finite closeness game's nearest-menu response, its
specified depth-dependent losses and the explicit gap `2800/81`. Hypotheses: `N ≥ 2` players, a
target coefficient `0 < γ < 1`. With `L(z; z̄) = (z - (γ/N)(z + (N-1)z̄))²` (own number in the
actual mean) and `h_N = γ(N-1)/(N-γ)`: (SD17) `L = (1-γ/N)²(z - h_N z̄)²` with `0 < h_N < 1`; on
every finite nonempty menu the minimizers of `L(·; z̄)` are exactly the menu points nearest to
`h_N z̄`, and one exists (any declared tie rule among them is a best reply); for stochastic
opponents, on any probability space and any square-integrable opponents' mean `z̄` (correlations
among opponents included, no independence of levels), `𝔼L(z; z̄) = (1-γ/N)²[(z - h_N𝔼z̄)² +
h_N² Var z̄]`, so the expected-loss minimizers on the menu are exactly the points nearest to
`h_N𝔼z̄`. (SD18) for anchor `z₀ > 0` and depths `z_d = z₀h_N^d`, against opponents using `z_h` the
loss of `z_d` is `(1-γ/N)² z₀² (h_N^d - h_N^{h+1})²`, strictly decreasing in `d` up to `h+1` and
strictly increasing from `h+1`. (SD19) at `N = 3`, `γ = 2/3`, opponents both at 20: `h_N = 4/7`,
the simple response 20, the zero prescription 0 and the correct response `80/7` lose `400/9`,
`6400/81` and `0`, the gap `L(0) - L(20) = 2800/81 > 0`, one level past the correct response,
`320/49`, loses `6400/441`; and all-zero is a Nash profile on every menu containing 0: against
all zero every nonzero number has strictly positive loss. Supplied steps: none. -/
@[clause "19.38" 4]
theorem result_19_38_4_L706 {N : ℕ} (hN : 2 ≤ N) {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    (∀ z zbar, closenessLoss N γ z zbar = (1 - γ / N) ^ 2 * (z - replyCoeff N γ * zbar) ^ 2) ∧
    (0 < replyCoeff N γ ∧ replyCoeff N γ < 1) ∧
    (∀ (M : Finset ℝ) (zbar zstar : ℝ), zstar ∈ M →
      ((∀ z ∈ M, closenessLoss N γ zstar zbar ≤ closenessLoss N γ z zbar) ↔
        ∀ z ∈ M, |zstar - replyCoeff N γ * zbar| ≤ |z - replyCoeff N γ * zbar|)) ∧
    (∀ (M : Finset ℝ), M.Nonempty → ∀ zbar, ∃ zstar ∈ M,
      ∀ z ∈ M, |zstar - replyCoeff N γ * zbar| ≤ |z - replyCoeff N γ * zbar|) ∧
    (∀ {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (zbar : Ω → ℝ), MemLp zbar 2 μ → ∀ z,
      ∫ ω, closenessLoss N γ z (zbar ω) ∂μ = (1 - γ / N) ^ 2 *
        ((z - replyCoeff N γ * ∫ ω, zbar ω ∂μ) ^ 2 + replyCoeff N γ ^ 2 * variance zbar μ)) ∧
    (∀ {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (zbar : Ω → ℝ), MemLp zbar 2 μ → ∀ (M : Finset ℝ) (zstar : ℝ), zstar ∈ M →
      ((∀ z ∈ M, ∫ ω, closenessLoss N γ zstar (zbar ω) ∂μ ≤ ∫ ω, closenessLoss N γ z (zbar ω) ∂μ) ↔
        ∀ z ∈ M, |zstar - replyCoeff N γ * ∫ ω, zbar ω ∂μ| ≤
          |z - replyCoeff N γ * ∫ ω, zbar ω ∂μ|)) ∧
    (∀ (z₀ : ℝ) (d h : ℕ), closenessLoss N γ (z₀ * replyCoeff N γ ^ d) (z₀ * replyCoeff N γ ^ h) =
      (1 - γ / N) ^ 2 * z₀ ^ 2 * (replyCoeff N γ ^ d - replyCoeff N γ ^ (h + 1)) ^ 2) ∧
    (∀ (z₀ : ℝ), 0 < z₀ → ∀ h d d' : ℕ, d < d' →
      (d' ≤ h + 1 → closenessLoss N γ (z₀ * replyCoeff N γ ^ d') (z₀ * replyCoeff N γ ^ h) <
        closenessLoss N γ (z₀ * replyCoeff N γ ^ d) (z₀ * replyCoeff N γ ^ h)) ∧
      (h + 1 ≤ d → closenessLoss N γ (z₀ * replyCoeff N γ ^ d) (z₀ * replyCoeff N γ ^ h) <
        closenessLoss N γ (z₀ * replyCoeff N γ ^ d') (z₀ * replyCoeff N γ ^ h))) ∧
    (replyCoeff 3 (2/3) = 4/7 ∧ closenessLoss 3 (2/3) 20 20 = 400/9 ∧
      closenessLoss 3 (2/3) 0 20 = 6400/81 ∧ closenessLoss 3 (2/3) (80/7) 20 = 0 ∧
      closenessLoss 3 (2/3) 0 20 - closenessLoss 3 (2/3) 20 20 = 2800/81 ∧
      0 < closenessLoss 3 (2/3) 0 20 - closenessLoss 3 (2/3) 20 20 ∧
      closenessLoss 3 (2/3) (320/49) 20 = 6400/441) ∧
    (closenessLoss N γ 0 0 = 0 ∧ ∀ z, z ≠ 0 → 0 < closenessLoss N γ z 0) := by
  have hc : 0 < 1 - γ / N := by
    have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
    rw [sub_pos, div_lt_one (by linarith)]
    linarith
  have hloss := closenessLoss_eq hN hγ1
  obtain ⟨hh0, hh1⟩ := replyCoeff_mem hN hγ0 hγ1
  set h := replyCoeff N γ with hdef
  have hsq (a b : ℝ) : (1 - γ / N) ^ 2 * a ^ 2 ≤ (1 - γ / N) ^ 2 * b ^ 2 ↔ |a| ≤ |b| := by
    rw [mul_le_mul_iff_right₀ (pow_pos hc 2), sq_le_sq]
  have hmean {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (zbar : Ω → ℝ) (hz : MemLp zbar 2 μ) (z : ℝ) :
      ∫ ω, closenessLoss N γ z (zbar ω) ∂μ = (1 - γ / N) ^ 2 *
        ((z - h * ∫ ω, zbar ω ∂μ) ^ 2 + h ^ 2 * variance zbar μ) := by
    have hi : Integrable zbar μ := hz.integrable one_le_two
    have hi2 : Integrable (fun ω ↦ zbar ω ^ 2) μ := hz.integrable_sq
    have hexp : (fun ω ↦ closenessLoss N γ z (zbar ω)) = fun ω ↦
        (1 - γ / N) ^ 2 * z ^ 2 - (1 - γ / N) ^ 2 * (2 * z * h) * zbar ω +
          (1 - γ / N) ^ 2 * h ^ 2 * zbar ω ^ 2 := by
      funext ω
      rw [hloss]
      ring
    have hA : Integrable (fun ω ↦ (1 - γ / N) ^ 2 * z ^ 2 -
        (1 - γ / N) ^ 2 * (2 * z * h) * zbar ω) μ := (integrable_const _).sub (hi.const_mul _)
    have hB : Integrable (fun ω ↦ (1 - γ / N) ^ 2 * h ^ 2 * zbar ω ^ 2) μ := hi2.const_mul _
    have hC : Integrable (fun _ : Ω ↦ (1 - γ / N) ^ 2 * z ^ 2) μ := integrable_const _
    have hD : Integrable (fun ω ↦ (1 - γ / N) ^ 2 * (2 * z * h) * zbar ω) μ := hi.const_mul _
    rw [hexp, integral_add hA hB, integral_sub hC hD, variance_eq_sub hz]
    simp only [integral_const_mul, integral_const, probReal_univ, smul_eq_mul, one_mul,
      Pi.pow_apply]
    ring
  refine ⟨hloss, ⟨hh0, hh1⟩, ?_, ?_, hmean, ?_, ?_, ?_, ?_, ?_⟩
  · intro M zbar zstar _
    simp only [hloss, hsq]
  · intro M hM zbar
    obtain ⟨zstar, hz, hmin⟩ := M.exists_min_image (fun z ↦ |z - h * zbar|) hM
    exact ⟨zstar, hz, hmin⟩
  · intro Ω _ μ _ zbar hz M zstar _
    simp only [hmean μ zbar hz]
    constructor
    · intro hle z hzM
      have := hle z hzM
      rw [mul_le_mul_iff_right₀ (pow_pos hc 2), add_le_add_iff_right, sq_le_sq] at this
      exact this
    · intro hle z hzM
      rw [mul_le_mul_iff_right₀ (pow_pos hc 2), add_le_add_iff_right, sq_le_sq]
      exact hle z hzM
  · intro z₀ d k
    rw [hloss, pow_succ]
    ring
  · intro z₀ hz₀ k d d' hdd'
    have hdepth (e : ℕ) : closenessLoss N γ (z₀ * h ^ e) (z₀ * h ^ k) =
        (1 - γ / N) ^ 2 * z₀ ^ 2 * (h ^ e - h ^ (k + 1)) ^ 2 := by
      rw [hloss, pow_succ]
      ring
    have hpos : 0 < (1 - γ / N) ^ 2 * z₀ ^ 2 := by positivity
    have hanti : StrictAnti (fun e : ℕ ↦ h ^ e) := pow_right_strictAnti₀ hh0 hh1
    constructor
    · intro hd'
      rw [hdepth, hdepth, mul_lt_mul_iff_right₀ hpos]
      have h1 : h ^ (k + 1) ≤ h ^ d' := hanti.antitone hd'
      have h2 : h ^ d' < h ^ d := hanti hdd'
      nlinarith
    · intro hd
      rw [hdepth, hdepth, mul_lt_mul_iff_right₀ hpos]
      have h1 : h ^ d ≤ h ^ (k + 1) := hanti.antitone hd
      have h2 : h ^ d' < h ^ d := hanti hdd'
      nlinarith
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num [closenessLoss, replyCoeff]
  · refine ⟨by simp [closenessLoss], fun z hz ↦ ?_⟩
    rw [hloss]
    simp only [mul_zero, sub_zero]
    exact mul_pos (pow_pos hc 2) (lt_of_le_of_ne (sq_nonneg z) (Ne.symm (pow_ne_zero 2 hz)))

/-- SD20's four-node centipede, focal player 1: the focal gross payment of the contingent plan
(pass at node 1?, pass at node 3?) against a partner whose own contingent plan passes node 2
(`s2`) and node 4 (`s4`). Terminal cells: take at 1 `(2,1)`, partner takes at 2 `(1,3)`, take at
3 `(4,2)`, partner takes at 4 `(3,5)`, pass at 4 `(6,4)`. Only reached moves pay. -/
def centipedeFocal (pass1 pass3 s2 s4 : Bool) : ℝ :=
  if pass1 then (if s2 then (if pass3 then (if s4 then 6 else 3) else 4) else 1) else 2

/-- The partner's gross payment in the same cells. -/
def centipedePartner (pass1 pass3 s2 s4 : Bool) : ℝ :=
  if pass1 then (if s2 then (if pass3 then (if s4 then 4 else 5) else 2) else 3) else 1

/-- 19.38, clause 7 (SD20–SD22): the four-node centipede's conditional continuation values and
pass thresholds, and the gross payments 3, 2, 4 at `(θ₂,θ₄) = (1,0)`. The game is the displayed
two-player game; the partner's contingent plan `(s2, s4)` has an arbitrary joint law `q` on the
four plans (nonnegative, total one; correlation between its two choices allowed). `θ₂` is the
actual probability that the partner passes node 2 and `θ₄` its conditional probability of passing
node 4 given that node is reached under the focal continuation (`q(pass,pass) = θ₂θ₄`, `θ₄` in
`[0,1]`; at `θ₂ = 0` any such `θ₄`). Conclusions: backward induction under certainty of selfish
maximization takes at node 4 (5 > 4), node 3 (4 > 3), node 2 (3 > 2) and node 1 (2 > 1); the focal
expected gross payments are `1 + θ₂(3+3θ₄-1)` for pass-both, `1 + θ₂(4-1)` for pass-then-take and
`2` for a first take whatever the later choice; when node 3 is reached with positive probability
the conditional continuation values there are `V₃(pass) = 3 + 3θ₄` and `V₃(take) = 4`; the first-node
pass with optimal later play earns `V₁ = 1 + θ₂(max(4, 3+3θ₄) - 1)`; later passing is preferable
iff `θ₄ > 1/3`; first-node passing is preferable iff `θ₂ > 1/(max(4,3+3θ₄)-1)`. Against the partner
that passes node 2 and takes node 4 (`θ₂ = 1`, `θ₄ = 0`), pass-both, first-take and pass-then-take
earn 3, 2 and 4, adjacent differences of magnitude one; against the partner that passes both, two
passing players earn `(6,4)` while a first take earns `(2,1)`. Supplied steps: none. -/
@[clause "19.38" 7]
theorem result_19_38_7_L706 :
    (5 > (4 : ℝ) ∧ 4 > (3 : ℝ) ∧ 3 > (2 : ℝ) ∧ 2 > (1 : ℝ)) ∧
    (∀ (q : Bool × Bool → ℝ) (θ₂ θ₄ : ℝ), (∀ s, 0 ≤ q s) → ∑ s, q s = 1 →
      θ₂ = q (true, true) + q (true, false) → q (true, true) = θ₂ * θ₄ → θ₄ ∈ Set.Icc 0 1 →
      let V : Bool → Bool → ℝ := fun pass1 pass3 ↦
        ∑ s, q s * centipedeFocal pass1 pass3 s.1 s.2
      V true true = 1 + θ₂ * ((3 + 3 * θ₄) - 1) ∧
      V true false = 1 + θ₂ * (4 - 1) ∧
      (∀ pass3, V false pass3 = 2) ∧
      (0 < θ₂ → (q (true, false) * 3 + q (true, true) * 6) / θ₂ = 3 + 3 * θ₄ ∧
        (q (true, false) * 4 + q (true, true) * 4) / θ₂ = 4) ∧
      max (V true true) (V true false) = 1 + θ₂ * (max 4 (3 + 3 * θ₄) - 1) ∧
      (3 + 3 * θ₄ > 4 ↔ θ₄ > 1/3) ∧
      (max (V true true) (V true false) > V false false ↔
        θ₂ > (max 4 (3 + 3 * θ₄) - 1)⁻¹)) ∧
    (centipedeFocal true true true false = 3 ∧ centipedeFocal false true true false = 2 ∧
      centipedeFocal false false true false = 2 ∧ centipedeFocal true false true false = 4 ∧
      centipedeFocal true false true false - centipedeFocal true true true false = 1 ∧
      centipedeFocal true true true false - centipedeFocal false true true false = 1) ∧
    (centipedeFocal true true true true = 6 ∧ centipedePartner true true true true = 4 ∧
      centipedeFocal false true true true = 2 ∧ centipedePartner false true true true = 1) := by
  refine ⟨by norm_num, ?_, by norm_num [centipedeFocal], by norm_num [centipedeFocal, centipedePartner]⟩
  intro q θ₂ θ₄ _ hsum h2 h4 hθ₄
  have hsum' : q (true, true) + q (true, false) + q (false, true) + q (false, false) = 1 := by
    rw [← hsum, Fintype.sum_prod_type]
    simp only [Fintype.univ_bool, Finset.mem_singleton, reduceCtorEq,
      not_false_eq_true, Finset.sum_insert, Finset.sum_singleton]
    ring
  have hV (pass1 pass3 : Bool) : ∑ s, q s * centipedeFocal pass1 pass3 s.1 s.2 =
      q (true, true) * centipedeFocal pass1 pass3 true true +
        q (true, false) * centipedeFocal pass1 pass3 true false +
        q (false, true) * centipedeFocal pass1 pass3 false true +
        q (false, false) * centipedeFocal pass1 pass3 false false := by
    rw [Fintype.sum_prod_type]
    simp only [Fintype.univ_bool, Finset.mem_singleton, reduceCtorEq,
      not_false_eq_true, Finset.sum_insert, Finset.sum_singleton]
    ring
  have hTT : ∑ s, q s * centipedeFocal true true s.1 s.2 = 1 + θ₂ * ((3 + 3 * θ₄) - 1) := by
    rw [hV]; simp only [centipedeFocal, ite_true, Bool.false_eq_true, ite_false]
    nlinarith
  have hTF : ∑ s, q s * centipedeFocal true false s.1 s.2 = 1 + θ₂ * (4 - 1) := by
    rw [hV]; simp only [centipedeFocal, ite_true, Bool.false_eq_true, ite_false]
    nlinarith
  have hF (pass3 : Bool) : ∑ s, q s * centipedeFocal false pass3 s.1 s.2 = 2 := by
    rw [hV]; simp only [centipedeFocal, Bool.false_eq_true, ite_false]
    linarith
  have hmax : max (1 + θ₂ * ((3 + 3 * θ₄) - 1)) (1 + θ₂ * (4 - 1)) =
      1 + θ₂ * (max 4 (3 + 3 * θ₄) - 1) := by
    have hθ₂ : 0 ≤ θ₂ := by rw [h2]; linarith [‹∀ s, 0 ≤ q s› (true, true), ‹∀ s, 0 ≤ q s› (true, false)]
    rcases le_total (3 + 3 * θ₄) 4 with h | h
    · rw [max_eq_left h, max_eq_right (by nlinarith)]
    · rw [max_eq_right h, max_eq_left (by nlinarith)]
  refine ⟨hTT, hTF, hF, fun hpos ↦ ⟨?_, ?_⟩, by dsimp only; rw [hTT, hTF, hmax], ?_, ?_⟩
  · rw [div_eq_iff hpos.ne', h4]
    have : q (true, false) = θ₂ - θ₂ * θ₄ := by linarith
    rw [this]; ring
  · rw [div_eq_iff hpos.ne', h2]; ring
  · constructor <;> intro h <;> linarith
  · dsimp only
    rw [hTT, hTF, hmax, hF]
    have hm : 0 < max 4 (3 + 3 * θ₄) - 1 := by linarith [le_max_left (4 : ℝ) (3 + 3 * θ₄)]
    rw [gt_iff_lt, gt_iff_lt, inv_lt_iff_one_lt_mul₀ hm]
    constructor <;> intro h <;> linarith

/-- SD23's coupling transfer: a bounded native payment equal to its certified reference on an
event of failure at most `ε` has expectation within `R ε` of the reference. -/
theorem payment_transfer {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (pay : Ω → ℝ) (hpay : Measurable pay) {lo R ref ε : ℝ}
    (hbound : ∀ ω, pay ω ∈ Set.Icc lo (lo + R)) (href : ref ∈ Set.Icc lo (lo + R))
    (good : Set Ω) (hgood : MeasurableSet good) (hfail : μ.real goodᶜ ≤ ε)
    (hcert : ∀ ω ∈ good, pay ω = ref) :
    |∫ ω, pay ω ∂μ - ref| ≤ R * ε := by
  obtain ⟨ω₀, -⟩ := nonempty_of_measure_ne_zero (μ := μ) (s := Set.univ) (by simp)
  have hR : 0 ≤ R := by linarith [(hbound ω₀).1, (hbound ω₀).2]
  have hint : Integrable pay μ := Integrable.of_bound hpay.aestronglyMeasurable (|lo| + |R|)
    (Filter.Eventually.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs, abs_le]
      constructor <;> linarith [(hbound ω).1, (hbound ω).2, abs_nonneg lo, abs_nonneg R,
        neg_abs_le lo, le_abs_self lo, le_abs_self R])
  have hdiff : ∫ ω, pay ω ∂μ - ref = ∫ ω, goodᶜ.indicator (fun ω ↦ pay ω - ref) ω ∂μ := by
    have h1 : ∫ ω, pay ω ∂μ - ref = ∫ ω, (pay ω - ref) ∂μ := by
      rw [integral_sub hint (integrable_const ref)]
      simp
    rw [h1]
    congr 1
    funext ω
    by_cases hω : ω ∈ good
    · simp [hω, hcert ω hω]
    · simp [hω]
  rw [hdiff]
  have hgi : Integrable (goodᶜ.indicator (fun _ ↦ R)) μ :=
    (integrable_const R).indicator hgood.compl
  have hle := norm_integral_le_of_norm_le (f := goodᶜ.indicator (fun ω ↦ pay ω - ref)) hgi
    (Filter.Eventually.of_forall fun ω ↦ by
      by_cases hω : ω ∈ good
      · simp [hω]
      · simp only [Set.indicator_of_mem (Set.mem_compl hω), Real.norm_eq_abs, abs_le]
        constructor <;> linarith [(hbound ω).1, (hbound ω).2, href.1, href.2])
  rw [integral_indicator_const R hgood.compl, smul_eq_mul, Real.norm_eq_abs] at hle
  nlinarith [measureReal_nonneg (μ := μ) (s := goodᶜ)]

/-- 19.38, clause 5 (SD23–SD25): the payment gaps survive the complete native run, its noise and
the computation-cost bill. Hypotheses: the two compared arms are original admitted own-noise
`StateExperiment`s `E₁` (the arm whose certified reference pays more) and `E₀`, with every writer,
gain, value, focus, act and return native and possibly different spaces; `pay₁`, `pay₀` are their
actual game payments, measurable reads of the run with oscillation at most `R` (`[lo, lo+R]`,
aborted or malformed submissions included), equal to the certified reference payments `ref₁`,
`ref₀` on measurable certified events whose complete population failures are at most `ε₁`, `ε₀`
(this is the native coupling of the actual records to the certified prescribed records, every
partner, mark, disclosure and initial error included); `cost₁`, `cost₀` are the actual delivered
processing payments, integrable, with `ΔC` their expected difference; `Λ > 0` scales game payments.
Conclusions: (SD23) each arm's expected payment is within `R ε_e` of its reference; (SD25) the
native advantage is at least `Λ(Δ - R(ε₁+ε₀)) - ΔC`, `Δ = ref₁ - ref₀`; for total signed deliveries,
whatever the additional measurable processing deliveries `D_e` with `|D_e| ≤ B` on every branch,
once `R(ε₁+ε₀) < Δ` (noise chosen first) every `Λ > (2B + |ΔC|)/(Δ - R(ε₁+ε₀))` gives the same strict
ranking. And the numerical bill: with `N ≥ 1` participants each charged `.001/N` the arm's total
is `.001`; at beauty range `1225` the losing-zero contrast `2800/81` keeps at least
`2800/81 - 2.45 = 52031/1620 > 32.11`; at centipede range `6` each unit contrast keeps
`1 - .012 = .988`. These are margins, not equalities of native means with the reference.
Supplied steps: none. -/
@[clause "19.38" 5]
theorem result_19_38_5_L706 {Ω₁ Ω₀ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₀]
    {N₁ n₁ N₀ n₀ : ℕ} {T₁ Λ₁ J₁ T₀ Λ₀ J₀ : Type*} [Fintype T₁] [Fintype Λ₁] [Fintype J₁]
    [Fintype T₀] [Fintype Λ₀] [Fintype J₀]
    (E₁ : StateExperiment Ω₁ N₁ n₁ T₁ Λ₁ J₁) (E₀ : StateExperiment Ω₀ N₀ n₀ T₀ Λ₀ J₀)
    (pay₁ : Ω₁ → ℝ) (pay₀ : Ω₀ → ℝ) (hm₁ : Measurable pay₁) (hm₀ : Measurable pay₀)
    {lo R ref₁ ref₀ ε₁ ε₀ : ℝ}
    (hb₁ : ∀ ω, pay₁ ω ∈ Set.Icc lo (lo + R)) (hb₀ : ∀ ω, pay₀ ω ∈ Set.Icc lo (lo + R))
    (hr₁ : ref₁ ∈ Set.Icc lo (lo + R)) (hr₀ : ref₀ ∈ Set.Icc lo (lo + R))
    (good₁ : Set Ω₁) (good₀ : Set Ω₀) (hg₁ : MeasurableSet good₁) (hg₀ : MeasurableSet good₀)
    (hf₁ : E₁.ground.μ.real good₁ᶜ ≤ ε₁) (hf₀ : E₀.ground.μ.real good₀ᶜ ≤ ε₀)
    (hc₁ : ∀ ω ∈ good₁, pay₁ ω = ref₁) (hc₀ : ∀ ω ∈ good₀, pay₀ ω = ref₀)
    (cost₁ : Ω₁ → ℝ) (cost₀ : Ω₀ → ℝ) (Λ : ℝ) (hΛ : 0 < Λ) :
    let ΔC := ∫ ω, cost₁ ω ∂E₁.ground.μ - ∫ ω, cost₀ ω ∂E₀.ground.μ
    (|∫ ω, pay₁ ω ∂E₁.ground.μ - ref₁| ≤ R * ε₁ ∧ |∫ ω, pay₀ ω ∂E₀.ground.μ - ref₀| ≤ R * ε₀) ∧
    Λ * (ref₁ - ref₀ - R * (ε₁ + ε₀)) - ΔC ≤
      (Λ * ∫ ω, pay₁ ω ∂E₁.ground.μ - ∫ ω, cost₁ ω ∂E₁.ground.μ) -
        (Λ * ∫ ω, pay₀ ω ∂E₀.ground.μ - ∫ ω, cost₀ ω ∂E₀.ground.μ) ∧
    (∀ (D₁ : Ω₁ → ℝ) (D₀ : Ω₀ → ℝ) (B : ℝ), Measurable D₁ → Measurable D₀ →
      (∀ ω, |D₁ ω| ≤ B) → (∀ ω, |D₀ ω| ≤ B) → R * (ε₁ + ε₀) < ref₁ - ref₀ →
      (2 * B + |ΔC|) / (ref₁ - ref₀ - R * (ε₁ + ε₀)) < Λ →
      Λ * ∫ ω, pay₀ ω ∂E₀.ground.μ + ∫ ω, D₀ ω ∂E₀.ground.μ - ∫ ω, cost₀ ω ∂E₀.ground.μ <
        Λ * ∫ ω, pay₁ ω ∂E₁.ground.μ + ∫ ω, D₁ ω ∂E₁.ground.μ - ∫ ω, cost₁ ω ∂E₁.ground.μ) ∧
    (∀ Np : ℕ, 1 ≤ Np → (Np : ℝ) * ((1/1000 : ℝ) / Np) = 1/1000) ∧
    ((2800/81 : ℝ) - 1225 * (1/1000 + 1/1000) = 52031/1620 ∧ (3211/100 : ℝ) < 52031/1620 ∧
      (1 : ℝ) - 6 * (1/1000 + 1/1000) = 988/1000) := by
  intro ΔC
  have : IsProbabilityMeasure E₁.ground.μ := E₁.ground.probability
  have : IsProbabilityMeasure E₀.ground.μ := E₀.ground.probability
  have t₁ := payment_transfer E₁.ground.μ pay₁ hm₁ hb₁ hr₁ good₁ hg₁ hf₁ hc₁
  have t₀ := payment_transfer E₀.ground.μ pay₀ hm₀ hb₀ hr₀ good₀ hg₀ hf₀ hc₀
  have hgap : ref₁ - ref₀ - R * (ε₁ + ε₀) ≤ ∫ ω, pay₁ ω ∂E₁.ground.μ - ∫ ω, pay₀ ω ∂E₀.ground.μ := by
    have a₁ := (abs_le.mp t₁).1
    have a₀ := (abs_le.mp t₀).2
    linarith
  have hscaled : Λ * (ref₁ - ref₀ - R * (ε₁ + ε₀)) - ΔC ≤
      (Λ * ∫ ω, pay₁ ω ∂E₁.ground.μ - ∫ ω, cost₁ ω ∂E₁.ground.μ) -
        (Λ * ∫ ω, pay₀ ω ∂E₀.ground.μ - ∫ ω, cost₀ ω ∂E₀.ground.μ) := by
    have := mul_le_mul_of_nonneg_left hgap hΛ.le
    simp only [ΔC]
    linarith
  refine ⟨⟨t₁, t₀⟩, hscaled, ?_, fun Np hNp ↦ ?_, by norm_num⟩
  · intro D₁ D₀ B hD₁ hD₀ hB₁ hB₀ hpos hΛbig
    have hd₁ : -B ≤ ∫ ω, D₁ ω ∂E₁.ground.μ := by
      have := norm_integral_le_of_norm_le_const (μ := E₁.ground.μ) (C := B)
        (Filter.Eventually.of_forall fun ω ↦ (show ‖D₁ ω‖ ≤ B by rw [Real.norm_eq_abs]; exact hB₁ ω))
      rw [Real.norm_eq_abs, probReal_univ, mul_one] at this
      exact (abs_le.mp this).1
    have hd₀ : ∫ ω, D₀ ω ∂E₀.ground.μ ≤ B := by
      have := norm_integral_le_of_norm_le_const (μ := E₀.ground.μ) (C := B)
        (Filter.Eventually.of_forall fun ω ↦ (show ‖D₀ ω‖ ≤ B by rw [Real.norm_eq_abs]; exact hB₀ ω))
      rw [Real.norm_eq_abs, probReal_univ, mul_one] at this
      exact (abs_le.mp this).2
    have hbig : 2 * B + |ΔC| < Λ * (ref₁ - ref₀ - R * (ε₁ + ε₀)) := by
      rwa [div_lt_iff₀ (by linarith)] at hΛbig
    have hΔ : ΔC ≤ |ΔC| := le_abs_self _
    simp only [ΔC] at hΔ hbig
    linarith
  · have : (Np : ℝ) ≠ 0 := by exact_mod_cast (show Np ≠ 0 by omega)
    field_simp

end
end MindFormal.A705SupportPrograms
