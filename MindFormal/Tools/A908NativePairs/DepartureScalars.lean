import Mathlib
set_option linter.style.header false

/-! 04.12 (7)–(9): the completed identity-response subclass at a=1/100,
γ=4159/1375, g=1/5, σ=ν=λ=τ=1, β=1/2, attended (q=1) at zero input.
Its full drift is written in scalar form on the positive input/target
branches, with the derivative at the printed equilibrium x=r=1/4,
W=26/125, v=0, the Lipschitz bound L=5 and the second-order remainder
K₂=16 on the sup box of radius 1/200, and the positive root and
eigenvector of (4). Pure real algebra; no run, noise or event is used. -/

namespace MindFormal.A908NativePairs
noncomputable section

/-- The attended raw input a q + γ r + W x at the printed (7) constants. -/
def depInput (W x r : ℝ) : ℝ := 1 / 100 + 4159 / 1375 * r + W * x

/-- I's drift on the positive branches: I/(1+I) - g - x. -/
def depFx (W x r : ℝ) : ℝ := depInput W x r / (1 + depInput W x r) - 1 / 5 - x

/-- D4's drift at unit trace rate. -/
def depFr (x r : ℝ) : ℝ := x - r

/-- II's complete drift, both terms, at gain m, attended, zero input. -/
def depFW (m W x r : ℝ) : ℝ := m / 2 * (r * (1 / 100) + x * r - x * (r + 1) * W)

/-- III's complete drift of one value limb with identity response. -/
def depFv (x r v : ℝ) : ℝ := r * (x - 2 * r) * v

/-- The derivative at the equilibrium, row by row: (3) with p=121/400. -/
def depLx (hW hx hr : ℝ) : ℝ :=
  -(23427 / 25000) * hx + 45749 / 50000 * hr + 121 / 1600 * hW

def depLr (hx hr : ℝ) : ℝ := hx - hr

def depLW (m hW hx hr : ℝ) : ℝ := -(m / 200) * hx + 13 * m / 125 * hr - 5 * m / 32 * hW

def depLv (hv : ℝ) : ℝ := -(1 / 16) * hv

/-- The characteristic polynomial (4) of the activity/trace/relation block. -/
def depChar (m z : ℝ) : ℝ :=
  (z + 5 * m / 32) * ((z + 23427 / 25000) * (z + 1) - 45749 / 50000) -
    121 / 1600 * (-(m / 200) * (z + 1) + 13 * m / 125)

/-- The eigenvector's trace and relation components, activity component one. -/
def depEr (μ : ℝ) : ℝ := 1 / (1 + μ)

def depEW (m μ : ℝ) : ℝ := (-(m / 200) * (1 + μ) + 13 * m / 125) / ((1 + μ) * (5 * m / 32 + μ))

/-- The sup box of radius 1/200 around the equilibrium. -/
structure DepBox (W x v₀ v₁ r : ℝ) : Prop where
  W : |W - 26 / 125| ≤ 1 / 200
  x : |x - 1 / 4| ≤ 1 / 200
  v₀ : |v₀| ≤ 1 / 200
  v₁ : |v₁| ≤ 1 / 200
  r : |r - 1 / 4| ≤ 1 / 200

theorem depChar_zero (m : ℝ) : depChar m 0 = -(3227 * m / 800000) := by
  unfold depChar; ring

theorem depChar_one_pos {m : ℝ} (hm : 0 < m) : 0 < depChar m 1 := by
  unfold depChar; nlinarith

/-- (4) has a positive real root, at most one, for every positive gain m. -/
theorem depChar_root {m : ℝ} (hm : 0 < m) :
    ∃ μ : ℝ, 0 < μ ∧ μ ≤ 1 ∧ depChar m μ = 0 := by
  have hc : ContinuousOn (depChar m) (Set.Icc 0 1) := by
    unfold depChar; fun_prop
  have h0 : depChar m 0 < 0 := by rw [depChar_zero]; nlinarith
  obtain ⟨μ, hμ, he⟩ := intermediate_value_Icc (zero_le_one) hc
    ⟨h0.le, (depChar_one_pos hm).le⟩
  refine ⟨μ, lt_of_le_of_ne hμ.1 ?_, hμ.2, he⟩
  rintro rfl
  exact h0.ne he

theorem depEr_pos {μ : ℝ} (hμ : 0 < μ) : 0 < depEr μ := by unfold depEr; positivity

theorem depEr_le {μ : ℝ} (hμ : 0 < μ) : depEr μ ≤ 1 := by
  unfold depEr; rw [div_le_one (by linarith)]; linarith

theorem depEW_abs_le {m μ : ℝ} (hm : 0 < m) (hμ : 0 < μ) : |depEW m μ| ≤ 1 := by
  unfold depEW
  have hd : 0 < (1 + μ) * (5 * m / 32 + μ) := by positivity
  rw [abs_div, abs_of_pos hd, div_le_one hd, abs_le]
  constructor <;> nlinarith

/-- The eigen relations J e = μ e, row by row, at a root of (4). -/
theorem dep_eigen {m μ : ℝ} (hm : 0 < m) (hμ : 0 < μ) (hroot : depChar m μ = 0) :
    depLx (depEW m μ) 1 (depEr μ) = μ * 1 ∧
      depLr 1 (depEr μ) = μ * depEr μ ∧
      depLW m (depEW m μ) 1 (depEr μ) = μ * depEW m μ ∧
      depLv 0 = μ * 0 := by
  have h1 : (1 + μ) ≠ 0 := by positivity
  have h2 : (5 * m / 32 + μ) ≠ 0 := by positivity
  refine ⟨?_, ?_, ?_, by simp [depLv]⟩
  · have key : (depLx (depEW m μ) 1 (depEr μ) - μ) * ((1 + μ) * (5 * m / 32 + μ)) =
        -depChar m μ := by
      unfold depLx depEW depEr depChar
      field_simp
      ring
    rw [hroot, neg_zero] at key
    have := (mul_eq_zero.mp key).resolve_right (mul_ne_zero h1 h2)
    linarith
  · unfold depLr depEr
    field_simp
    ring
  · unfold depLW depEW depEr
    field_simp
    ring

theorem depInput_eq (hW hx hr : ℝ) :
    depInput (26 / 125 + hW) (1 / 4 + hx) (1 / 4 + hr) =
      9 / 11 + (4159 / 1375 * hr + 26 / 125 * hx + 1 / 4 * hW + hW * hx) := by
  unfold depInput; ring

theorem depInput_pos {W x r : ℝ} (hW : |W - 26 / 125| ≤ 1 / 200) (hx : |x - 1 / 4| ≤ 1 / 200)
    (hr : |r - 1 / 4| ≤ 1 / 200) : 1 / 4 < depInput W x r := by
  rw [abs_le] at hW hx hr
  unfold depInput
  nlinarith

/-- The printed equilibrium is a zero of the full drift. -/
theorem dep_equilibrium (m : ℝ) :
    depFx (26 / 125) (1 / 4) (1 / 4) = 0 ∧ depFr (1 / 4) (1 / 4) = 0 ∧
      depFW m (26 / 125) (1 / 4) (1 / 4) = 0 ∧ depFv (1 / 4) (1 / 4) 0 = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num [depFx, depInput, depFr, depFW, depFv]

/-- |I - I'| ≤ (7/2)δ on the box. -/
theorem depInput_lip {W x r W' x' r' δ : ℝ}
    (hW : |W - 26 / 125| ≤ 1 / 200) (hx' : |x' - 1 / 4| ≤ 1 / 200)
    (dW : |W - W'| ≤ δ) (dx : |x - x'| ≤ δ) (dr : |r - r'| ≤ δ) :
    |depInput W x r - depInput W' x' r'| ≤ 7 / 2 * δ := by
  have e : depInput W x r - depInput W' x' r' =
      4159 / 1375 * (r - r') + W * (x - x') + x' * (W - W') := by unfold depInput; ring
  rw [e]
  rw [abs_le] at hW hx'
  have hWa : |W| ≤ 213 / 1000 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hxa : |x'| ≤ 51 / 200 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hδ : 0 ≤ δ := (abs_nonneg _).trans dr
  calc
    _ ≤ |4159 / 1375 * (r - r')| + |W * (x - x')| + |x' * (W - W')| := abs_add_three _ _ _
    _ ≤ 4159 / 1375 * δ + 213 / 1000 * δ + 51 / 200 * δ := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4159 / 1375)]
      gcongr
    _ ≤ 7 / 2 * δ := by nlinarith

theorem frac_sub_abs_le {I I' : ℝ} (hI : 0 ≤ I) (hI' : 0 ≤ I') :
    |I / (1 + I) - I' / (1 + I')| ≤ |I - I'| := by
  have h1 : 0 < 1 + I := by linarith
  have h2 : 0 < 1 + I' := by linarith
  have e : I / (1 + I) - I' / (1 + I') = (I - I') / ((1 + I) * (1 + I')) := by
    field_simp; ring
  rw [e, abs_div, abs_of_pos (mul_pos h1 h2)]
  apply div_le_self (abs_nonneg _)
  nlinarith

/-- L = 5 for the activity row on the box. -/
theorem depFx_lip {W x v₀ v₁ r W' x' v₀' v₁' r' δ : ℝ}
    (B : DepBox W x v₀ v₁ r) (B' : DepBox W' x' v₀' v₁' r')
    (dW : |W - W'| ≤ δ) (dx : |x - x'| ≤ δ) (dr : |r - r'| ≤ δ) :
    |depFx W x r - depFx W' x' r'| ≤ 5 * δ := by
  have hI := depInput_lip B.W B'.x dW dx dr
  have hp := depInput_pos B.W B.x B.r
  have hp' := depInput_pos B'.W B'.x B'.r
  have hf := frac_sub_abs_le (by linarith : (0:ℝ) ≤ depInput W x r)
    (by linarith : (0:ℝ) ≤ depInput W' x' r')
  have e : depFx W x r - depFx W' x' r' =
      (depInput W x r / (1 + depInput W x r) - depInput W' x' r' / (1 + depInput W' x' r')) -
        (x - x') := by unfold depFx; ring
  rw [e]
  have hδ : 0 ≤ δ := (abs_nonneg _).trans dr
  calc
    _ ≤ |depInput W x r / (1 + depInput W x r) - depInput W' x' r' / (1 + depInput W' x' r')| +
        |x - x'| := abs_sub _ _
    _ ≤ 7 / 2 * δ + δ := add_le_add (hf.trans hI) dx
    _ ≤ 5 * δ := by linarith

theorem depFr_lip {x r x' r' δ : ℝ} (dx : |x - x'| ≤ δ) (dr : |r - r'| ≤ δ) :
    |depFr x r - depFr x' r'| ≤ 5 * δ := by
  have e : depFr x r - depFr x' r' = (x - x') - (r - r') := by unfold depFr; ring
  rw [e]
  have hδ : 0 ≤ δ := (abs_nonneg _).trans dr
  calc
    _ ≤ |x - x'| + |r - r'| := abs_sub _ _
    _ ≤ 5 * δ := by linarith

theorem depFW_lip {m W x v₀ v₁ r W' x' v₀' v₁' r' δ : ℝ} (hm : 0 < m) (hm1 : m ≤ 1)
    (B : DepBox W x v₀ v₁ r) (B' : DepBox W' x' v₀' v₁' r')
    (dW : |W - W'| ≤ δ) (dx : |x - x'| ≤ δ) (dr : |r - r'| ≤ δ) :
    |depFW m W x r - depFW m W' x' r'| ≤ 5 * δ := by
  have e : depFW m W x r - depFW m W' x' r' = m / 2 * ((r - r') * (1 / 100) +
      (x * (r - r') + r' * (x - x')) -
      (x * (r + 1) * (W - W') + x * (r - r') * W' + (x - x') * (r' + 1) * W')) := by
    unfold depFW; ring
  rw [e]
  have hW := abs_le.mp B'.W
  have hx := abs_le.mp B.x
  have hr := abs_le.mp B.r
  have hr' := abs_le.mp B'.r
  have hδ : 0 ≤ δ := (abs_nonneg _).trans dr
  have a1 : |(r - r') * (1 / 100)| ≤ δ / 100 := by
    rw [abs_mul]; norm_num; linarith
  have a2 : |x * (r - r')| ≤ 1 / 2 * δ := by
    rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ x)]; nlinarith [abs_nonneg (r - r')]
  have a3 : |r' * (x - x')| ≤ 1 / 2 * δ := by
    rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ r')]; nlinarith [abs_nonneg (x - x')]
  have a4 : |x * (r + 1) * (W - W')| ≤ 1 / 2 * δ := by
    have hxr : 0 ≤ x * (r + 1) := by nlinarith
    have hxr' : x * (r + 1) ≤ 1 / 2 := by nlinarith
    rw [abs_mul, abs_of_nonneg hxr]
    exact mul_le_mul hxr' dW (abs_nonneg _) (by norm_num)
  have a5 : |x * (r - r') * W'| ≤ 1 / 2 * δ := by
    have hxw : 0 ≤ x * W' := by nlinarith
    have hxw' : x * W' ≤ 1 / 2 := by nlinarith
    have e5 : x * (r - r') * W' = (x * W') * (r - r') := by ring
    rw [e5, abs_mul, abs_of_nonneg hxw]
    exact mul_le_mul hxw' dr (abs_nonneg _) (by norm_num)
  have a6 : |(x - x') * (r' + 1) * W'| ≤ 1 / 2 * δ := by
    have hrw : 0 ≤ (r' + 1) * W' := by nlinarith
    have hrw' : (r' + 1) * W' ≤ 1 / 2 := by nlinarith
    have e6 : (x - x') * (r' + 1) * W' = ((r' + 1) * W') * (x - x') := by ring
    rw [e6, abs_mul, abs_of_nonneg hrw]
    exact mul_le_mul hrw' dx (abs_nonneg _) (by norm_num)
  have hin : |(r - r') * (1 / 100) + (x * (r - r') + r' * (x - x')) -
      (x * (r + 1) * (W - W') + x * (r - r') * W' + (x - x') * (r' + 1) * W')| ≤ 4 * δ := by
    have t1 := abs_add_le (x * (r - r')) (r' * (x - x'))
    have t2 := abs_add_three (x * (r + 1) * (W - W')) (x * (r - r') * W') ((x - x') * (r' + 1) * W')
    have t3 := abs_sub ((r - r') * (1 / 100) + (x * (r - r') + r' * (x - x')))
      (x * (r + 1) * (W - W') + x * (r - r') * W' + (x - x') * (r' + 1) * W')
    have t4 := abs_add_le ((r - r') * (1 / 100)) (x * (r - r') + r' * (x - x'))
    linarith
  rw [abs_mul, abs_of_pos (by positivity : 0 < m / 2)]
  nlinarith [abs_nonneg ((r - r') * (1 / 100) + (x * (r - r') + r' * (x - x')) -
      (x * (r + 1) * (W - W') + x * (r - r') * W' + (x - x') * (r' + 1) * W'))]

theorem depFv_lip {x r v x' r' v' δ : ℝ} (hx : |x - 1 / 4| ≤ 1 / 200) (hr : |r - 1 / 4| ≤ 1 / 200)
    (hx' : |x' - 1 / 4| ≤ 1 / 200) (hr' : |r' - 1 / 4| ≤ 1 / 200) (hv' : |v'| ≤ 1 / 200)
    (dx : |x - x'| ≤ δ) (dr : |r - r'| ≤ δ) (dv : |v - v'| ≤ δ) :
    |depFv x r v - depFv x' r' v'| ≤ 5 * δ := by
  have e : depFv x r v - depFv x' r' v' = r * (x - 2 * r) * (v - v') +
      v' * (r * (x - x') + x' * (r - r') - 2 * (r + r') * (r - r')) := by
    unfold depFv; ring
  rw [e]
  have hx1 := abs_le.mp hx
  have hr1 := abs_le.mp hr
  have hx2 := abs_le.mp hx'
  have hr2 := abs_le.mp hr'
  have hδ : 0 ≤ δ := (abs_nonneg _).trans dr
  have a1 : |r * (x - 2 * r) * (v - v')| ≤ δ := by
    have hc : |r * (x - 2 * r)| ≤ 1 := by
      rw [abs_le]; constructor <;> nlinarith
    rw [abs_mul]
    calc _ ≤ 1 * δ := mul_le_mul hc dv (abs_nonneg _) zero_le_one
      _ = δ := one_mul δ
  have a2 : |r * (x - x') + x' * (r - r') - 2 * (r + r') * (r - r')| ≤ 4 * δ := by
    have b1 : |r * (x - x')| ≤ δ := by
      rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ r)]; nlinarith [abs_nonneg (x - x')]
    have b2 : |x' * (r - r')| ≤ δ := by
      rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ x')]; nlinarith [abs_nonneg (r - r')]
    have b3 : |2 * (r + r') * (r - r')| ≤ 2 * δ := by
      rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ 2 * (r + r'))]
      exact mul_le_mul (by linarith) dr (abs_nonneg _) (by norm_num)
    have := abs_sub (r * (x - x') + x' * (r - r')) (2 * (r + r') * (r - r'))
    have := abs_add_le (r * (x - x')) (x' * (r - r'))
    linarith
  have a3 : |v' * (r * (x - x') + x' * (r - r') - 2 * (r + r') * (r - r'))| ≤ δ := by
    rw [abs_mul]
    have : |v'| ≤ 1 / 4 := hv'.trans (by norm_num)
    nlinarith [abs_nonneg v', abs_nonneg (r * (x - x') + x' * (r - r') - 2 * (r + r') * (r - r'))]
  calc
    _ ≤ |r * (x - 2 * r) * (v - v')| +
        |v' * (r * (x - x') + x' * (r - r') - 2 * (r + r') * (r - r'))| := abs_add_le _ _
    _ ≤ 5 * δ := by linarith

theorem abs_cmul_le {c a δ : ℝ} (hc : 0 ≤ c) (h : |a| ≤ δ) : |c * a| ≤ c * δ := by
  rw [abs_mul, abs_of_nonneg hc]; exact mul_le_mul_of_nonneg_left h hc

theorem abs_mul_le_sq {a b δ : ℝ} (ha : |a| ≤ δ) (hb : |b| ≤ δ) : |a * b| ≤ δ ^ 2 := by
  rw [abs_mul, sq]; exact mul_le_mul ha hb (abs_nonneg _) ((abs_nonneg _).trans ha)

/-- K₂=16 for the activity row: the exact remainder is
(121/400)(hW hx - (I-I*)²/(1+I)). -/
theorem depFx_taylor {hW hx hr δ : ℝ} (hδ : δ ≤ 1 / 200)
    (dW : |hW| ≤ δ) (dx : |hx| ≤ δ) (dr : |hr| ≤ δ) :
    |depFx (26 / 125 + hW) (1 / 4 + hx) (1 / 4 + hr) - depLx hW hx hr| ≤ 16 * δ ^ 2 := by
  obtain ⟨e, he⟩ : ∃ e : ℝ, e = 4159 / 1375 * hr + 26 / 125 * hx + 1 / 4 * hW + hW * hx :=
    ⟨_, rfl⟩
  have hI := depInput_eq hW hx hr
  rw [← he] at hI
  have hδ0 : 0 ≤ δ := (abs_nonneg _).trans dr
  have hp2 : |hW * hx| ≤ δ ^ 2 := abs_mul_le_sq dW dx
  have hδ2 : δ ^ 2 ≤ δ / 200 := by nlinarith
  have he' : |e| ≤ 7 / 2 * δ := by
    have t1 := abs_cmul_le (c := 4159 / 1375) (by norm_num) dr
    have t2 := abs_cmul_le (c := 26 / 125) (by norm_num) dx
    have t3 := abs_cmul_le (c := 1 / 4) (by norm_num) dW
    have s1 := abs_add_three (4159 / 1375 * hr) (26 / 125 * hx) (1 / 4 * hW)
    have s2 := abs_add_le (4159 / 1375 * hr + 26 / 125 * hx + 1 / 4 * hW) (hW * hx)
    rw [he]
    linarith
  have hpos : 0 < 1 + (9 / 11 + e) := by
    have := abs_le.mp he'; linarith
  have gen : (9 / 11 + e) / (1 + (9 / 11 + e)) =
      9 / 20 + 121 / 400 * e - 121 / 400 * (e ^ 2 / (1 + (9 / 11 + e))) := by
    have hne : (1 + (9 / 11 + e)) ≠ 0 := hpos.ne'
    have hc : 121 / 400 * (e ^ 2 / (1 + (9 / 11 + e))) * (1 + (9 / 11 + e)) =
        121 / 400 * e ^ 2 := by rw [mul_assoc, div_mul_cancel₀ _ hne]
    rw [div_eq_iff hne, sub_mul, hc]; ring
  have key : depFx (26 / 125 + hW) (1 / 4 + hx) (1 / 4 + hr) - depLx hW hx hr =
      121 / 400 * (hW * hx) - 121 / 400 * (e ^ 2 / (1 + (9 / 11 + e))) := by
    unfold depFx; rw [hI, gen]; unfold depLx
    linear_combination (121 / 400 : ℝ) * he
  rw [key]
  have hsq : e ^ 2 ≤ (7 / 2 * δ) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) he' 2
  have hq : 0 ≤ e ^ 2 / (1 + (9 / 11 + e)) ∧ e ^ 2 / (1 + (9 / 11 + e)) ≤ (7 / 2 * δ) ^ 2 := by
    refine ⟨div_nonneg (sq_nonneg _) hpos.le, ?_⟩
    rw [div_le_iff₀ hpos]
    have : 1 ≤ 1 + (9 / 11 + e) := by
      have := abs_le.mp he'; linarith
    nlinarith [sq_nonneg e]
  have u1 := abs_cmul_le (c := 121 / 400) (by norm_num) hp2
  have u2 : |121 / 400 * (e ^ 2 / (1 + (9 / 11 + e)))| ≤ 121 / 400 * (7 / 2 * δ) ^ 2 :=
    abs_cmul_le (by norm_num) (by rw [abs_of_nonneg hq.1]; exact hq.2)
  have u3 := abs_sub (121 / 400 * (hW * hx)) (121 / 400 * (e ^ 2 / (1 + (9 / 11 + e))))
  nlinarith [sq_nonneg δ]

theorem depFr_taylor (hx hr : ℝ) :
    depFr (1 / 4 + hx) (1 / 4 + hr) - depLr hx hr = 0 := by
  unfold depFr depLr; ring

theorem depFW_taylor {m hW hx hr δ : ℝ} (hm : 0 < m) (hm1 : m ≤ 1) (hδ : δ ≤ 1 / 200)
    (dW : |hW| ≤ δ) (dx : |hx| ≤ δ) (dr : |hr| ≤ δ) :
    |depFW m (26 / 125 + hW) (1 / 4 + hx) (1 / 4 + hr) - depLW m hW hx hr| ≤ 16 * δ ^ 2 := by
  have key : depFW m (26 / 125 + hW) (1 / 4 + hx) (1 / 4 + hr) - depLW m hW hx hr =
      m / 2 * ((hx * hr - 26 / 125 * (hx * hr)) - 1 / 4 * (hx * hW) - 1 / 4 * (hr * hW) -
        hx * hr * hW - hx * hW) := by
    unfold depFW depLW; ring
  rw [key]
  have hδ0 : 0 ≤ δ := (abs_nonneg _).trans dr
  have p1 := abs_mul_le_sq dx dr
  have p2 := abs_mul_le_sq dx dW
  have p3 := abs_mul_le_sq dr dW
  have p4 : |hx * hr * hW| ≤ δ ^ 2 := by
    rw [abs_mul]
    have : |hW| ≤ 1 := dW.trans (hδ.trans (by norm_num))
    calc |hx * hr| * |hW| ≤ δ ^ 2 * 1 := mul_le_mul p1 this (abs_nonneg _) (sq_nonneg _)
      _ = δ ^ 2 := mul_one _
  have q0 : |hx * hr - 26 / 125 * (hx * hr)| ≤ δ ^ 2 := by
    have : hx * hr - 26 / 125 * (hx * hr) = 99 / 125 * (hx * hr) := by ring
    rw [this]; have := abs_cmul_le (c := 99 / 125) (by norm_num) p1; nlinarith [sq_nonneg δ]
  have q2 := abs_cmul_le (c := 1 / 4) (by norm_num) p2
  have q3 := abs_cmul_le (c := 1 / 4) (by norm_num) p3
  have hin : |(hx * hr - 26 / 125 * (hx * hr)) - 1 / 4 * (hx * hW) - 1 / 4 * (hr * hW) -
      hx * hr * hW - hx * hW| ≤ 4 * δ ^ 2 := by
    have r1 := abs_sub ((hx * hr - 26 / 125 * (hx * hr)) - 1 / 4 * (hx * hW) - 1 / 4 * (hr * hW) -
      hx * hr * hW) (hx * hW)
    have r2 := abs_sub ((hx * hr - 26 / 125 * (hx * hr)) - 1 / 4 * (hx * hW) - 1 / 4 * (hr * hW))
      (hx * hr * hW)
    have r3 := abs_sub ((hx * hr - 26 / 125 * (hx * hr)) - 1 / 4 * (hx * hW)) (1 / 4 * (hr * hW))
    have r4 := abs_sub (hx * hr - 26 / 125 * (hx * hr)) (1 / 4 * (hx * hW))
    nlinarith [sq_nonneg δ]
  rw [abs_mul, abs_of_pos (by positivity : 0 < m / 2)]
  calc m / 2 * |(hx * hr - 26 / 125 * (hx * hr)) - 1 / 4 * (hx * hW) - 1 / 4 * (hr * hW) -
        hx * hr * hW - hx * hW| ≤ 1 / 2 * (4 * δ ^ 2) :=
        mul_le_mul (by linarith) hin (abs_nonneg _) (by norm_num)
    _ ≤ 16 * δ ^ 2 := by nlinarith [sq_nonneg δ]

theorem depFv_taylor {hv hx hr δ : ℝ} (hδ : δ ≤ 1 / 200)
    (dv : |hv| ≤ δ) (dx : |hx| ≤ δ) (dr : |hr| ≤ δ) :
    |depFv (1 / 4 + hx) (1 / 4 + hr) hv - depLv hv| ≤ 16 * δ ^ 2 := by
  have key : depFv (1 / 4 + hx) (1 / 4 + hr) hv - depLv hv =
      (1 / 4 * hx - 3 / 4 * hr + hr * hx - 2 * (hr * hr)) * hv := by
    unfold depFv depLv; ring
  rw [key, abs_mul]
  have hδ0 : 0 ≤ δ := (abs_nonneg _).trans dr
  have hδ2 : δ ^ 2 ≤ δ / 200 := by nlinarith
  have hc : |1 / 4 * hx - 3 / 4 * hr + hr * hx - 2 * (hr * hr)| ≤ 2 * δ := by
    have p1 := abs_mul_le_sq dr dx
    have p2 := abs_cmul_le (c := 2) (by norm_num) (abs_mul_le_sq dr dr)
    have t1 := abs_cmul_le (c := 1 / 4) (by norm_num) dx
    have t2 := abs_cmul_le (c := 3 / 4) (by norm_num) dr
    have r1 := abs_sub (1 / 4 * hx - 3 / 4 * hr + hr * hx) (2 * (hr * hr))
    have r2 := abs_add_le (1 / 4 * hx - 3 / 4 * hr) (hr * hx)
    have r3 := abs_sub (1 / 4 * hx) (3 / 4 * hr)
    linarith
  calc
    _ ≤ 2 * δ * δ := mul_le_mul hc dv (abs_nonneg _) (by positivity)
    _ ≤ 16 * δ ^ 2 := by nlinarith [sq_nonneg δ]

/-- The tube constants: with H=log 2/μ, ζ and b as in (9), the
Grönwall bound (b+4K₂ζ²H)e^{LH} is at most ζ/8. -/
theorem dep_gronwall_budget {ζ b H : ℝ} (hH : 0 < H) (hζ : 0 < ζ)
    (hζ2 : ζ ≤ Real.exp (-(5 * H)) / (64 * 16 * H)) (hb : b ≤ ζ * Real.exp (-(5 * H)) / 16) :
    (b + 4 * 16 * ζ ^ 2 * H) * Real.exp (5 * H) ≤ ζ / 8 := by
  have he : Real.exp (-(5 * H)) * Real.exp (5 * H) = 1 := by
    rw [← Real.exp_add]; simp
  have hE : 0 < Real.exp (5 * H) := Real.exp_pos _
  have h1 : b * Real.exp (5 * H) ≤ ζ / 16 := by
    calc b * Real.exp (5 * H) ≤ ζ * Real.exp (-(5 * H)) / 16 * Real.exp (5 * H) :=
          mul_le_mul_of_nonneg_right hb hE.le
      _ = ζ / 16 * (Real.exp (-(5 * H)) * Real.exp (5 * H)) := by ring
      _ = ζ / 16 := by rw [he, mul_one]
  have h2 : 4 * 16 * ζ ^ 2 * H * Real.exp (5 * H) ≤ ζ / 16 := by
    have hk : 0 < 64 * 16 * H := by positivity
    have : ζ * (64 * 16 * H) ≤ Real.exp (-(5 * H)) := by
      rwa [le_div_iff₀ hk] at hζ2
    calc 4 * 16 * ζ ^ 2 * H * Real.exp (5 * H) =
          ζ / 16 * ((ζ * (64 * 16 * H)) * Real.exp (5 * H)) := by ring
      _ ≤ ζ / 16 * (Real.exp (-(5 * H)) * Real.exp (5 * H)) := by
          gcongr
      _ = ζ / 16 := by rw [he, mul_one]
  nlinarith

end
end MindFormal.A908NativePairs
