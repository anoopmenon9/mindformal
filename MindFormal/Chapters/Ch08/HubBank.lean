import Mathlib
set_option linter.style.header false
set_option linter.style.whitespace false

/-!
13.18's separately presented comparison (VH5) as algebra: m goods each presented with the hub,
context i having presence 𝔥 on the hub and 𝔭 on good i; the calibrated bank selected by the
conserved null contrast, its common shift in the hub's presence, the local sign test, hub
dominance, the diagnostic context, two worlds and the price-only witness, the social feature, and
the share-difference test. They name no object of the equations. Nothing here is tagged.
-/

namespace MindFormal
noncomputable section
open Set Real
open scoped BigOperators

/-! ### The calibrated bank -/

/-- 13.18 (P2): the hub's selected value (𝔭𝔧+τ𝔥𝔰)/𝔡, 𝔡=𝔭²+m𝔥², 𝔰=ΣK. -/
def hubStar (m : ℕ) (p h τ jb : ℝ) (K : Fin m → ℝ) : ℝ :=
  (p * jb + τ * h * ∑ i, K i) / (p ^ 2 + m * h ^ 2)

/-- 13.18 (P2): good i's selected value (τK_i−𝔥v_h*)/𝔭. -/
def goodStar (m : ℕ) (p h τ jb : ℝ) (K : Fin m → ℝ) (i : Fin m) : ℝ :=
  (τ * K i - h * hubStar m p h τ jb K) / p

/-- 13.18 (P2): for 𝔭,𝔥>0, a bank (v_h,v) calibrates every context (𝔥v_h+𝔭v_i=τK_i) and carries the
conserved null contrast 𝔭v_h−𝔥Σv_i=𝔧 exactly when it is the selected bank (P2); goods' differences
are τ(K_i−K_k)/𝔭. -/
theorem hub_bank_unique {m : ℕ} {p h τ jb : ℝ} (hp : 0 < p) (hh : 0 < h) (K : Fin m → ℝ)
    (vh : ℝ) (v : Fin m → ℝ) :
    ((∀ i, h * vh + p * v i = τ * K i) ∧ p * vh - h * ∑ i, v i = jb) ↔
      (vh = hubStar m p h τ jb K ∧ ∀ i, v i = goodStar m p h τ jb K i) := by
  have hd : 0 < p ^ 2 + m * h ^ 2 := by positivity
  constructor
  · rintro ⟨hcal, hnull⟩
    have hv : ∀ i, v i = (τ * K i - h * vh) / p := fun i ↦ by
      field_simp; linarith [hcal i]
    have hsum : ∑ i, v i = (τ * ∑ i, K i - m * h * vh) / p := by
      simp only [hv, ← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.mul_sum,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    have hvh : vh = hubStar m p h τ jb K := by
      simp only [hubStar]
      rw [eq_div_iff hd.ne']
      rw [hsum] at hnull
      field_simp at hnull
      linarith
    exact ⟨hvh, fun i ↦ by rw [hv i, goodStar, hvh]⟩
  · rintro ⟨hvh, hv⟩
    refine ⟨fun i ↦ ?_, ?_⟩
    · rw [hv i, goodStar, ← hvh]; field_simp; ring
    · simp only [hv, goodStar, ← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.mul_sum,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [hvh, hubStar]
      field_simp
      ring

/-- 13.18 (P2): goods' selected differences are τ(K_i−K_k)/𝔭. -/
theorem goodStar_diff {m : ℕ} {p h τ jb : ℝ} (hp : p ≠ 0) (K : Fin m → ℝ) (i k : Fin m) :
    goodStar m p h τ jb K i - goodStar m p h τ jb K k = τ * (K i - K k) / p := by
  simp only [goodStar]; field_simp; ring

/-- 13.18 (P2a): at a fixed entering bank (v⁰_h,v⁰), with 𝔧=𝔭v⁰_h−𝔥Σv⁰,
v_h*(𝔥)=(𝔭²v⁰_h+𝔥(τ𝔰−𝔭Σv⁰))/(𝔭²+m𝔥²), and changing the hub's presence shifts every good by the same
−Δ(𝔥v_h*)/𝔭. -/
theorem hub_shift {m : ℕ} {p τ v0h : ℝ} (hp : 0 < p) (K v0 : Fin m → ℝ) (h1 h2 : ℝ)
    (i : Fin m) :
    hubStar m p h1 τ (p * v0h - h1 * ∑ j, v0 j) K =
        (p ^ 2 * v0h + h1 * (τ * ∑ j, K j - p * ∑ j, v0 j)) / (p ^ 2 + m * h1 ^ 2) ∧
      goodStar m p h2 τ (p * v0h - h2 * ∑ j, v0 j) K i -
          goodStar m p h1 τ (p * v0h - h1 * ∑ j, v0 j) K i =
        -(h2 * hubStar m p h2 τ (p * v0h - h2 * ∑ j, v0 j) K -
          h1 * hubStar m p h1 τ (p * v0h - h1 * ∑ j, v0 j) K) / p := by
  refine ⟨by simp only [hubStar]; ring_nf, ?_⟩
  simp only [goodStar]; field_simp; ring

/-- 13.18 (P2b): the local sign test: d v_i*/d𝔥 = −𝔭[v⁰_h(𝔭²−m𝔥²)+2𝔥(τ𝔰−𝔭Σv⁰)]/(𝔭²+m𝔥²)². -/
theorem good_star_deriv {m : ℕ} {p τ v0h : ℝ} (hp : 0 < p) (K v0 : Fin m → ℝ) (i : Fin m)
    (h : ℝ) :
    HasDerivAt (fun h ↦ (τ * K i - h * ((p ^ 2 * v0h + h * (τ * ∑ j, K j - p * ∑ j, v0 j)) /
        (p ^ 2 + m * h ^ 2))) / p)
      (-(p * (v0h * (p ^ 2 - m * h ^ 2) + 2 * h * (τ * ∑ j, K j - p * ∑ j, v0 j))) /
        (p ^ 2 + m * h ^ 2) ^ 2) h := by
  have hd : p ^ 2 + m * h ^ 2 ≠ 0 := by positivity
  set B := τ * ∑ j, K j - p * ∑ j, v0 j
  have hnum : HasDerivAt (fun h ↦ p ^ 2 * v0h + h * B) B h := by
    simpa using ((hasDerivAt_id h).mul_const B).const_add (p ^ 2 * v0h)
  have hden : HasDerivAt (fun h : ℝ ↦ p ^ 2 + m * h ^ 2) (m * (2 * h)) h := by
    simpa using ((hasDerivAt_pow 2 h).const_mul (m : ℝ)).const_add (p ^ 2)
  have hq := hnum.div hden hd
  have hprod := (hasDerivAt_id' h).mul hq
  have := (hprod.const_sub (τ * K i)).div_const p
  exact this.congr_deriv (by simp only [Pi.div_apply]; field_simp; ring)

/-! ### Dominance, diagnostics and witnesses -/

/-- 13.18 (P3): the hub exceeds every good on an element exactly when (𝔭+𝔥)(𝔭𝔧+τ𝔥𝔰)>τ𝔡K_i for every
good i, that is at the largest delivery. -/
theorem hub_dominance {m : ℕ} {p h τ jb : ℝ} (hp : 0 < p) (hh : 0 < h) (K : Fin m → ℝ) :
    (∀ i, goodStar m p h τ jb K i < hubStar m p h τ jb K) ↔
      ∀ i, τ * (p ^ 2 + m * h ^ 2) * K i < (p + h) * (p * jb + τ * h * ∑ i, K i) := by
  have hd : 0 < p ^ 2 + m * h ^ 2 := by positivity
  refine forall_congr' fun i ↦ ?_
  simp only [goodStar, hubStar]
  set X := p * jb + τ * h * ∑ i, K i
  rw [div_lt_iff₀ hp, sub_lt_iff_lt_add]
  rw [show X / (p ^ 2 + m * h ^ 2) * p + h * (X / (p ^ 2 + m * h ^ 2)) =
      (p + h) * X / (p ^ 2 + m * h ^ 2) by ring, lt_div_iff₀ hd]
  constructor <;> intro h' <;> linarith

/-- 13.18 (P3): the opposite acquired witnesses and the zero-bank hub maximum: with m=2, τ=K=1,
𝔭=1/10 from a zero bank, 𝔥=1/10 gives hub 20/3 and goods 10/3, 𝔥=1/40 gives hub 40/9 and goods 80/9;
for deliveries (1,0),(0,1) at 𝔥=𝔭=1/10 the hub is 10/3 on either element, the corresponding good
20/3 and the other −10/3; and the zero-bank hub value τ𝔥𝔰/(𝔭²+m𝔥²) is at most τ𝔰/(2𝔭√m), with
equality at 𝔥=𝔭/√m (𝔰 ≥ 0). -/
theorem hub_witnesses :
    (hubStar 2 (1/10) (1/10) 1 0 ![1, 1] = 20/3 ∧ goodStar 2 (1/10) (1/10) 1 0 ![1, 1] 0 = 10/3) ∧
    (hubStar 2 (1/10) (1/40) 1 0 ![1, 1] = 40/9 ∧ goodStar 2 (1/10) (1/40) 1 0 ![1, 1] 0 = 80/9) ∧
    (hubStar 2 (1/10) (1/10) 1 0 ![1, 0] = 10/3 ∧ goodStar 2 (1/10) (1/10) 1 0 ![1, 0] 0 = 20/3 ∧
      goodStar 2 (1/10) (1/10) 1 0 ![1, 0] 1 = -10/3) ∧
    (∀ {m : ℕ} {p τ s : ℝ}, 0 < m → 0 < p → 0 ≤ τ → 0 ≤ s → ∀ h, 0 ≤ h →
      τ * h * s / (p ^ 2 + m * h ^ 2) ≤ τ * s / (2 * p * Real.sqrt m) ∧
      (h = p / Real.sqrt m → τ * h * s / (p ^ 2 + m * h ^ 2) = τ * s / (2 * p * Real.sqrt m))) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_, ?_⟩, fun {m p τ s} hm hp hτ hs h hh ↦ ?_⟩
  all_goals try (simp [hubStar, goodStar, Fin.sum_univ_two]; norm_num)
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have hsq : 0 < Real.sqrt m := Real.sqrt_pos.mpr hm'
  have hsq2 : Real.sqrt m ^ 2 = m := Real.sq_sqrt hm'.le
  have hd : 0 < p ^ 2 + m * h ^ 2 := by positivity
  constructor
  · rw [div_le_div_iff₀ hd (by positivity)]
    have hts : 0 ≤ τ * s := mul_nonneg hτ hs
    have key : τ * s * (p ^ 2 + m * h ^ 2) - τ * h * s * (2 * p * Real.sqrt m) =
        τ * s * (p - Real.sqrt m * h) ^ 2 := by linear_combination (-(τ * s * h ^ 2)) * hsq2
    nlinarith [mul_nonneg hts (sq_nonneg (p - Real.sqrt m * h))]
  · rintro rfl
    field_simp
    rw [hsq2]
    ring

/-- 13.18: a diagnostic context presenting good j alone (presence 𝔭) with the same delivery K_j: the
m+1 calibration equations force v_h=0 and v_i=τK_i/𝔭; with a different diagnostic delivery K̃_j they
force v_h=τ(K_j−K̃_j)/𝔥. -/
theorem diagnostic_calibration {m : ℕ} {p h τ : ℝ} (hp : 0 < p) (hh : 0 < h) (K : Fin m → ℝ)
    (j : Fin m) (Kt : ℝ) (vh : ℝ) (v : Fin m → ℝ)
    (hcal : ∀ i, h * vh + p * v i = τ * K i) (hdiag : p * v j = τ * Kt) :
    vh = τ * (K j - Kt) / h ∧ (Kt = K j → vh = 0 ∧ ∀ i, v i = τ * K i / p) := by
  have hvh : vh = τ * (K j - Kt) / h := by
    have := hcal j
    field_simp
    linarith
  refine ⟨hvh, fun hK ↦ ?_⟩
  rw [hK, sub_self, mul_zero, zero_div] at hvh
  refine ⟨hvh, fun i ↦ ?_⟩
  have := hcal i
  rw [hvh, mul_zero, zero_add] at this
  field_simp
  linarith

/-- 13.18 (P9): from zero banks, the priced world (hub presence 𝔥) and the unpriced world differ by
τ𝔥𝔰/𝔡 on the hub and −τ𝔥²𝔰/(𝔭𝔡) on every good; the price-only test (priced presence 𝔭, unpriced 𝔭₀):
a priced good is lower exactly when 𝔥²𝔰/𝔡>K_i(1−𝔭/𝔭₀). -/
theorem two_worlds {m : ℕ} {p p0 h τ : ℝ} (hp : 0 < p) (hp0 : 0 < p0) (hh : 0 < h) (hτ : 0 < τ)
    (K : Fin m → ℝ) (i : Fin m) :
    hubStar m p h τ 0 K - 0 = τ * h * (∑ k, K k) / (p ^ 2 + m * h ^ 2) ∧
    goodStar m p h τ 0 K i - τ * K i / p =
      -(τ * h ^ 2 * (∑ k, K k) / (p * (p ^ 2 + m * h ^ 2))) ∧
    (goodStar m p h τ 0 K i < τ * K i / p0 ↔
      K i * (1 - p / p0) < h ^ 2 * (∑ k, K k) / (p ^ 2 + m * h ^ 2)) := by
  have hd : 0 < p ^ 2 + m * h ^ 2 := by positivity
  refine ⟨by simp [hubStar], by simp only [goodStar, hubStar]; field_simp; ring, ?_⟩
  have hgs : goodStar m p h τ 0 K i =
      τ * (K i - h ^ 2 * (∑ k, K k) / (p ^ 2 + m * h ^ 2)) / p := by
    simp only [goodStar, hubStar]; field_simp; ring
  rw [hgs, div_lt_div_iff₀ hp hp0]
  set A := h ^ 2 * (∑ k, K k) / (p ^ 2 + m * h ^ 2)
  rw [show K i * (1 - p / p0) = K i * (p0 - p) / p0 by field_simp, div_lt_iff₀ hp0]
  constructor
  · intro h'
    have h2 : τ * (K i * (p0 - p)) < τ * (A * p0) := by linarith
    exact (mul_lt_mul_iff_right₀ hτ).mp h2
  · intro h'
    have h2 : τ * (K i * (p0 - p)) < τ * (A * p0) := (mul_lt_mul_iff_right₀ hτ).mpr h'
    linarith

/-- 13.18: the price-only witness on both sides (two goods, τ=1, both deliveries 1, unpriced
presence 2/5): at added price drive 1/4 the presences (𝔭,𝔥)=(31/90,1/90) give goods 310/107>5/2 and
hub 20/107; at price drive 2 they are (3/20,2/5), giving goods 60/137<5/2 and hub 320/137. -/
theorem price_only_witness :
    (1 / (2 + (1/4 : ℝ)) - 1/10 = 31/90 ∧ (1/4 : ℝ) / (2 + 1/4) - 1/10 = 1/90 ∧
      goodStar 2 (31/90) (1/90) 1 0 ![1, 1] 0 = 310/107 ∧
      hubStar 2 (31/90) (1/90) 1 0 ![1, 1] = 20/107 ∧ (5/2 : ℝ) < 310/107 ∧
      1 * 1 / (2/5 : ℝ) = 5/2) ∧
    (1 / (2 + (2:ℝ)) - 1/10 = 3/20 ∧ (2:ℝ) / (2 + 2) - 1/10 = 2/5 ∧
      goodStar 2 (3/20) (2/5) 1 0 ![1, 1] 0 = 60/137 ∧
      hubStar 2 (3/20) (2/5) 1 0 ![1, 1] = 320/137 ∧ (60/137 : ℝ) < 5/2) := by
  refine ⟨⟨by norm_num, by norm_num, ?_, ?_, by norm_num, by norm_num⟩,
    ⟨by norm_num, by norm_num, ?_, ?_, by norm_num⟩⟩ <;>
  simp [hubStar, goodStar, Fin.sum_univ_two] <;> norm_num

/-- 13.18: a social feature present (presence 𝔣) in every priced context: from a zero bank the bank
v_h*=τ𝔥𝔰/𝔡_soc, v_soc*=τ𝔣𝔰/𝔡_soc, v_i*=τ[K_i−(𝔥²+𝔣²)𝔰/𝔡_soc]/𝔭, 𝔡_soc=𝔭²+m(𝔥²+𝔣²), calibrates every
context (𝔥v_h+𝔣v_soc+𝔭v_i=τK_i) and keeps the zero entering null contrasts (𝔣v_h−𝔥v_soc=0,
𝔭v_h−𝔥Σv_i=0). -/
theorem social_feature {m : ℕ} {p h f τ : ℝ} (hp : 0 < p) (K : Fin m → ℝ) :
    let d := p ^ 2 + m * (h ^ 2 + f ^ 2)
    let s := ∑ k, K k
    let vh := τ * h * s / d
    let vf := τ * f * s / d
    let v := fun i ↦ τ * (K i - (h ^ 2 + f ^ 2) * s / d) / p
    (∀ i, h * vh + f * vf + p * v i = τ * K i) ∧ f * vh - h * vf = 0 ∧
      p * vh - h * ∑ i, v i = 0 := by
  intro d s vh vf v
  have hd : 0 < d := by positivity
  refine ⟨fun i ↦ ?_, by simp only [vh, vf]; ring, ?_⟩
  · simp only [vh, vf, v]; field_simp; ring
  · simp only [vh, v, ← Finset.sum_div, ← Finset.mul_sum, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
    ring

/-- 13.18 (P10): the share difference J'/P'−J/P=(PΔJ−JΔP)/(P(P+ΔP)), and at P=1, J=1/5, g=1/10 the
increments (1/5,3/10) raise the target 1/10 to 27/130 while (0,3/10) lower it to 7/130. -/
theorem share_test :
    (∀ P J dJ dP : ℝ, P ≠ 0 → P + dP ≠ 0 →
      (J + dJ) / (P + dP) - J / P = (P * dJ - J * dP) / (P * (P + dP))) ∧
    (1/5 : ℝ) / 1 - 1/10 = 1/10 ∧ (1/5 + 1/5 : ℝ) / (1 + 3/10) - 1/10 = 27/130 ∧
      (1/5 : ℝ) / (1 + 3/10) - 1/10 = 7/130 := by
  refine ⟨fun P J dJ dP hP hP' ↦ by field_simp; ring, by norm_num, by norm_num, by norm_num⟩

end
end MindFormal
