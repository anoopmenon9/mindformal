import MindFormal.Chapters.Ch07.OrderedHistory
import MindFormal.Chapters.Ch07.PowerPropagator
set_option linter.style.header false
set_option linter.style.whitespace false

/-!
12.28's rows (RC8.3): on a block of the held-activity comparison with relaxing activities, every
row of relations, augmented by a constant one, solves y'=K(w)y with K(w)=Σ_mK_mw^m whose
coefficient matrices K_m are evaluated numbers (the activities' and traces' Taylor coefficients
(RC8.1)–(RC8.2), their products with the presences); the block's propagator is then the evaluated
power series of `PowerPropagator`, and the history's rows the ordered product of the blocks'
propagators. Nothing here is tagged.
-/

namespace MindFormal
noncomputable section
open Set MeasureTheory Filter Finset
open scoped Topology BigOperators

/-! ### Coefficient sequences whose power series converge at every radius -/

/-- 12.28 (RC8.3): a coefficient sequence a whose series Σ_m|a_m|R^m converges for every R ≥ 0. -/
def EntireCoeff (a : ℕ → ℝ) : Prop := ∀ R, 0 ≤ R → Summable fun m ↦ |a m| * R ^ m

theorem entire_exp (c ρ : ℝ) : EntireCoeff fun m ↦ c * ρ ^ m / m.factorial := by
  intro R hR
  refine ((Real.summable_pow_div_factorial (|ρ| * R)).mul_left |c|).congr fun m ↦ ?_
  rw [abs_div, abs_mul, abs_pow, Nat.abs_cast, mul_pow]
  ring

theorem entire_add {a b : ℕ → ℝ} (ha : EntireCoeff a) (hb : EntireCoeff b) :
    EntireCoeff fun m ↦ a m + b m := by
  intro R hR
  refine Summable.of_nonneg_of_le (fun m ↦ mul_nonneg (abs_nonneg _) (pow_nonneg hR m))
    (fun m ↦ ?_) ((ha R hR).add (hb R hR))
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right (abs_add_le _ _) (pow_nonneg hR m)

theorem entire_const_mul {a : ℕ → ℝ} (c : ℝ) (ha : EntireCoeff a) :
    EntireCoeff fun m ↦ c * a m := by
  intro R hR
  refine ((ha R hR).mul_left |c|).congr fun m ↦ ?_
  rw [abs_mul]; ring

theorem entire_sum {ι : Type*} (s : Finset ι) {a : ι → ℕ → ℝ} (ha : ∀ i ∈ s, EntireCoeff (a i)) :
    EntireCoeff fun m ↦ ∑ i ∈ s, a i m := by
  classical
  induction s using Finset.induction_on with
  | empty => intro R hR; simp
  | insert x s hx ih =>
    simp only [Finset.sum_insert hx]
    exact entire_add (ha x (mem_insert_self x s)) (ih fun i hi ↦ ha i (mem_insert_of_mem hi))

theorem entire_zero_ite (c : ℝ) : EntireCoeff fun m ↦ if m = 0 then c else 0 := by
  intro R hR
  apply summable_of_ne_finset_zero (s := {0})
  intro m hm
  simp only [Finset.mem_singleton] at hm
  simp [hm]

theorem entire_shift {a : ℕ → ℝ} (ha : EntireCoeff a) :
    EntireCoeff fun m ↦ if m = 0 then 0 else a (m - 1) := by
  intro R hR
  rw [← summable_nat_add_iff 1]
  refine ((ha R hR).mul_left R).congr fun m ↦ ?_
  simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel, pow_succ]
  ring

theorem entire_cauchy {a b : ℕ → ℝ} (ha : EntireCoeff a) (hb : EntireCoeff b) :
    EntireCoeff fun m ↦ ∑ h ∈ range (m + 1), a h * b (m - h) := by
  intro R hR
  have hs := summable_norm_sum_mul_range_of_summable_norm (f := fun m ↦ |a m| * R ^ m)
    (g := fun m ↦ |b m| * R ^ m)
    (by simpa [abs_mul, abs_pow, abs_of_nonneg hR] using ha R hR)
    (by simpa [abs_mul, abs_pow, abs_of_nonneg hR] using hb R hR)
  refine Summable.of_nonneg_of_le (fun m ↦ mul_nonneg (abs_nonneg _) (pow_nonneg hR m))
    (fun m ↦ ?_) hs
  rw [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun h _ ↦
    mul_nonneg (mul_nonneg (abs_nonneg _) (pow_nonneg hR _))
      (mul_nonneg (abs_nonneg _) (pow_nonneg hR _)))]
  calc |∑ h ∈ range (m + 1), a h * b (m - h)| * R ^ m
      ≤ (∑ h ∈ range (m + 1), |a h| * |b (m - h)|) * R ^ m := by
        apply mul_le_mul_of_nonneg_right _ (pow_nonneg hR m)
        exact (abs_sum_le_sum_abs _ _).trans (le_of_eq (Finset.sum_congr rfl fun h _ ↦ abs_mul _ _))
    _ = ∑ h ∈ range (m + 1), |a h| * R ^ h * (|b (m - h)| * R ^ (m - h)) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun h hh ↦ ?_
        have : h ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hh)
        rw [show R ^ m = R ^ h * R ^ (m - h) by rw [← pow_add, Nat.add_sub_cancel' this]]
        ring

/-- 12.28 (RC8.3): with absolutely convergent series Σa_mw^m=A and Σb_mw^m=B, the Cauchy product
Σ_m(Σ_{h≤m}a_hb_{m-h})w^m converges to AB. -/
theorem hasSum_cauchy {a b : ℕ → ℝ} (ha : EntireCoeff a) (hb : EntireCoeff b) (w : ℝ) {A B : ℝ}
    (hA : HasSum (fun m ↦ a m * w ^ m) A) (hB : HasSum (fun m ↦ b m * w ^ m) B) :
    HasSum (fun m ↦ (∑ h ∈ range (m + 1), a h * b (m - h)) * w ^ m) (A * B) := by
  have hna : Summable fun m ↦ ‖a m * w ^ m‖ := by
    simpa [abs_mul, abs_pow] using ha |w| (abs_nonneg w)
  have hnb : Summable fun m ↦ ‖b m * w ^ m‖ := by
    simpa [abs_mul, abs_pow] using hb |w| (abs_nonneg w)
  have h := hasSum_sum_range_mul_of_summable_norm hna hnb
  rw [hA.tsum_eq, hB.tsum_eq] at h
  convert h using 1
  funext m
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun h hh ↦ ?_
  have : h ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hh)
  rw [show w ^ m = w ^ h * w ^ (m - h) by rw [← pow_add, Nat.add_sub_cancel' this]]
  ring

/-! ### The activities' and traces' Taylor coefficients (RC8.1)–(RC8.2) -/

/-- 12.28 (RC8.1): the coefficient of w^m in x∞+(x⁰-x∞)e^{-νw}: x⁰ at m=0, (x⁰-x∞)(-ν)^m/m! after.
-/
def actCoeff (ν x0 xinf : ℝ) (m : ℕ) : ℝ :=
  if m = 0 then x0 else (x0 - xinf) * (-ν) ^ m / m.factorial

/-- 12.28 (RC8.2): the coefficient of w^m in 𝓔_{λ,ν}(w): {(-ν)^m-(-λ)^m}/{(λ-ν)m!} for λ ≠ ν; at
coincident rates zero at m=0 and (-ν)^{m-1}/(m-1)! after. -/
def relaxECoeff (lam ν : ℝ) (m : ℕ) : ℝ :=
  if lam = ν then (if m = 0 then 0 else (-ν) ^ (m - 1) / (m - 1).factorial)
  else ((-ν) ^ m - (-lam) ^ m) / ((lam - ν) * m.factorial)

/-- 12.28 (RC8.2): the coefficient of w^m in the carried trace x∞+(r⁰-x∞)e^{-λw}+λ(x⁰-x∞)𝓔_{λ,ν}(w).
-/
def traceCoeff (lam ν r0 x0 xinf : ℝ) (m : ℕ) : ℝ :=
  (if m = 0 then xinf else 0) + (r0 - xinf) * (-lam) ^ m / m.factorial +
    lam * (x0 - xinf) * relaxECoeff lam ν m

theorem exp_hasSum (ρ w : ℝ) :
    HasSum (fun m : ℕ ↦ ρ ^ m / m.factorial * w ^ m) (Real.exp (ρ * w)) := by
  have he := NormedSpace.expSeries_div_hasSum_exp (ρ * w)
  rw [← Real.exp_eq_exp_ℝ] at he
  convert he using 1
  funext m
  rw [mul_pow]; ring

theorem actCoeff_hasSum (ν x0 xinf w : ℝ) :
    HasSum (fun m ↦ actCoeff ν x0 xinf m * w ^ m) (xinf + (x0 - xinf) * Real.exp (-ν * w)) := by
  have h1 := (exp_hasSum (-ν) w).mul_left (x0 - xinf)
  have h0 : HasSum (fun m : ℕ ↦ if m = 0 then xinf else 0) xinf := hasSum_ite_eq 0 xinf
  convert h0.add h1 using 1
  funext m
  unfold actCoeff
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · simp only [hm.ne', ↓reduceIte, zero_add]; (try ring)

theorem actCoeff_entire (ν x0 xinf : ℝ) : EntireCoeff (actCoeff ν x0 xinf) := by
  have h := entire_add (entire_zero_ite (x0 - (x0 - xinf)))
    (entire_exp (x0 - xinf) (-ν))
  refine fun R hR ↦ (h R hR).congr fun m ↦ ?_
  unfold actCoeff
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · simp only [hm.ne', ↓reduceIte, zero_add]

theorem relaxECoeff_hasSum (lam ν w : ℝ) :
    HasSum (fun m ↦ relaxECoeff lam ν m * w ^ m) (relaxE lam ν w) := by
  unfold relaxE
  by_cases h : lam = ν
  · subst h
    simp only [↓reduceIte]
    have h1 := (exp_hasSum (-lam) w).mul_left w
    rw [← hasSum_nat_add_iff' 1]
    simp only [relaxECoeff, ↓reduceIte]
    convert h1 using 1
    · funext m
      simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel, pow_succ]
      ring
    · simp
  · simp only [h, ↓reduceIte]
    have h1 := ((exp_hasSum (-ν) w).sub (exp_hasSum (-lam) w)).div_const (lam - ν)
    convert h1 using 1
    · funext m
      simp only [relaxECoeff, h, ↓reduceIte]
      have : lam - ν ≠ 0 := sub_ne_zero.mpr h
      field_simp

theorem relaxECoeff_entire (lam ν : ℝ) : EntireCoeff (relaxECoeff lam ν) := by
  by_cases h : lam = ν
  · subst h
    have := entire_shift (entire_exp 1 (-lam))
    refine fun R hR ↦ (this R hR).congr fun m ↦ ?_
    simp only [relaxECoeff, ↓reduceIte]
    split_ifs <;> simp
  · have h1 := entire_add (entire_exp (1 / (lam - ν)) (-ν)) (entire_exp (-(1 / (lam - ν))) (-lam))
    refine fun R hR ↦ (h1 R hR).congr fun m ↦ ?_
    simp only [relaxECoeff, h, ↓reduceIte]
    have : lam - ν ≠ 0 := sub_ne_zero.mpr h
    congr 2
    field_simp
    ring

theorem traceCoeff_hasSum (lam ν r0 x0 xinf w : ℝ) :
    HasSum (fun m ↦ traceCoeff lam ν r0 x0 xinf m * w ^ m)
      (xinf + (r0 - xinf) * Real.exp (-lam * w) + lam * (x0 - xinf) * relaxE lam ν w) := by
  have h0 : HasSum (fun m : ℕ ↦ (if m = 0 then xinf else 0) * w ^ m) xinf := by
    have := hasSum_ite_eq 0 xinf
    convert this using 1
    funext m; split_ifs with hm <;> simp [hm]
  have h1 := (exp_hasSum (-lam) w).mul_left (r0 - xinf)
  have h2 := (relaxECoeff_hasSum lam ν w).mul_left (lam * (x0 - xinf))
  convert (h0.add h1).add h2 using 1
  funext m
  unfold traceCoeff
  ring

theorem traceCoeff_entire (lam ν r0 x0 xinf : ℝ) : EntireCoeff (traceCoeff lam ν r0 x0 xinf) := by
  have h := entire_add (entire_add (entire_zero_ite xinf) (entire_exp (r0 - xinf) (-lam)))
    (entire_const_mul (lam * (x0 - xinf)) (relaxECoeff_entire lam ν))
  refine fun R hR ↦ (h R hR).congr fun m ↦ ?_
  unfold traceCoeff
  ring_nf

/-! ### The block's generator: evaluated matrices acting on the augmented row (W_i,1) -/

variable {N : ℕ}

/-- 12.28 (RC8.3): the augmented row space, a row (W_ij)_j with its constant coordinate. -/
abbrev AugRow (N : ℕ) := (Fin N → ℝ) × ℝ

/-- 12.28 (RC8.3): the map (W,c) ↦ (A·W+b·c, 0) of an evaluated block matrix [[A, b],[0, 0]]. -/
def augGenLin (A : Fin N → Fin N → ℝ) (b : Fin N → ℝ) : AugRow N →ₗ[ℝ] AugRow N where
  toFun p := (fun j ↦ ∑ l, A j l * p.1 l + b j * p.2, 0)
  map_add' p q := by
    ext j
    · simp only [Prod.fst_add, Pi.add_apply, Prod.snd_add, mul_add, Finset.sum_add_distrib]; ring
    · simp
  map_smul' c p := by
    ext j
    · simp only [Prod.smul_fst, Pi.smul_apply, smul_eq_mul, Prod.smul_snd, RingHom.id_apply]
      rw [mul_add, Finset.mul_sum]
      congr 1
      · exact Finset.sum_congr rfl fun l _ ↦ by ring
      · ring
    · simp

/-- 12.28 (RC8.3): the evaluated block matrix [[A, b],[0, 0]] as a bounded linear map. -/
def augGen (A : Fin N → Fin N → ℝ) (b : Fin N → ℝ) : AugRow N →L[ℝ] AugRow N :=
  LinearMap.toContinuousLinearMap (augGenLin A b)

theorem augGen_apply (A : Fin N → Fin N → ℝ) (b : Fin N → ℝ) (p : AugRow N) :
    augGen A b p = (fun j ↦ ∑ l, A j l * p.1 l + b j * p.2, 0) := rfl

/-- 12.28 (RC8.3): (A,b) ↦ [[A, b],[0, 0]] is linear. -/
def augGenL : ((Fin N → Fin N → ℝ) × (Fin N → ℝ)) →ₗ[ℝ] (AugRow N →L[ℝ] AugRow N) where
  toFun q := augGen q.1 q.2
  map_add' q q' := by
    ext p j <;> simp [augGen_apply, add_mul, Finset.sum_add_distrib]
  map_smul' c q := by
    ext p j <;> simp [augGen_apply, Finset.mul_sum, mul_assoc]

/-- 12.28 (RC8.3): ‖[[A, b],[0, 0]]‖ ≤ Σ_j(Σ_l|A_jl|+|b_j|). -/
theorem augGen_norm_le (A : Fin N → Fin N → ℝ) (b : Fin N → ℝ) :
    ‖augGen A b‖ ≤ ∑ j, (∑ l, |A j l| + |b j|) := by
  have hB : 0 ≤ ∑ j, (∑ l, |A j l| + |b j|) := Finset.sum_nonneg fun j _ ↦
    add_nonneg (Finset.sum_nonneg fun l _ ↦ abs_nonneg _) (abs_nonneg _)
  refine ContinuousLinearMap.opNorm_le_bound _ hB fun p ↦ ?_
  rw [augGen_apply, Prod.norm_def, norm_zero]
  refine max_le ?_ (mul_nonneg hB (norm_nonneg _))
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg hB (norm_nonneg _))).mpr fun j ↦ ?_
  have h1 : ∀ l, |p.1 l| ≤ ‖p‖ := fun l ↦ (norm_le_pi_norm p.1 l).trans (norm_fst_le p)
  have h2 : |p.2| ≤ ‖p‖ := norm_snd_le p
  rw [Real.norm_eq_abs]
  calc |∑ l, A j l * p.1 l + b j * p.2|
      ≤ ∑ l, |A j l| * ‖p‖ + |b j| * ‖p‖ := by
        refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
        · refine (abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ ↦ ?_)
          rw [abs_mul]; exact mul_le_mul_of_nonneg_left (h1 l) (abs_nonneg _)
        · rw [abs_mul]; exact mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
    _ = (∑ l, |A j l| + |b j|) * ‖p‖ := by rw [add_mul, Finset.sum_mul]
    _ ≤ (∑ j, (∑ l, |A j l| + |b j|)) * ‖p‖ := mul_le_mul_of_nonneg_right
        (Finset.single_le_sum (f := fun j ↦ ∑ l, |A j l| + |b j|) (fun j _ ↦ add_nonneg
          (Finset.sum_nonneg fun l _ ↦ abs_nonneg _) (abs_nonneg _)) (Finset.mem_univ j))
        (norm_nonneg _)

variable {Λ : Type*} [Fintype Λ]

/-- 12.28: the data of one block of the held-activity comparison for receiver i: the held gain M,
binding β, activity rate ν, the receiver's drive e on the block (u_i, attention held), the linear
presence's weights γ and the trace rates, each content's relaxing levels x⁰, x∞ and its entering
traces r⁰. -/
structure RowBlock (N : ℕ) (Λ : Type*) where
  M : ℝ
  β : ℝ
  ν : ℝ
  e : ℝ
  γ : Λ → ℝ
  rate : Λ → ℝ
  x0 : Fin N → ℝ
  xinf : Fin N → ℝ
  r0 : Fin N → Λ → ℝ

namespace RowBlock

/-- 12.28 (RC8.1): content j's activity coefficients x_{j,m}. -/
def xc (B : RowBlock N Λ) (j : Fin N) (m : ℕ) : ℝ := actCoeff B.ν (B.x0 j) (B.xinf j) m

/-- 12.28 (RC8.2), linear presence: content j's presence coefficients 𝒞_{j,m}=Σ_λγ_λr_{j,λ,m}. -/
def cc (B : RowBlock N Λ) (j : Fin N) (m : ℕ) : ℝ :=
  ∑ l, B.γ l * traceCoeff (B.rate l) B.ν (B.r0 j l) (B.x0 j) (B.xinf j) m

/-- 12.28 (RC8.3): the evaluated matrix K_{i,m}'s row block: -M(1-β)Σ_{h≤m}𝒞_hx_{m-h}^T-Mβx_{i,m}Id.
-/
def coefA (B : RowBlock N Λ) (i : Fin N) (m : ℕ) (j l : Fin N) : ℝ :=
  -(B.M * (1 - B.β)) * ∑ h ∈ range (m + 1), B.cc j h * B.xc l (m - h) -
    (if j = l then B.M * B.β * B.xc i m else 0)

/-- 12.28 (RC8.3): the evaluated matrix K_{i,m}'s forcing column:
M(1-β)e_i𝒞_m+MβΣ_{h≤m}x_{i,h}𝒞_{m-h}. -/
def coefB (B : RowBlock N Λ) (i : Fin N) (m : ℕ) (j : Fin N) : ℝ :=
  B.M * (1 - B.β) * B.e * B.cc j m + B.M * B.β * ∑ h ∈ range (m + 1), B.xc i h * B.cc j (m - h)

/-- 12.28 (RC8.3): the evaluated block matrix K_{i,m}=[[A_m, b_m],[0, 0]]. -/
def gen (B : RowBlock N Λ) (i : Fin N) (m : ℕ) : AugRow N →L[ℝ] AugRow N :=
  augGen (B.coefA i m) (B.coefB i m)

/-- 12.28 (RC8.1): content j's relaxing activity x∞+(x⁰-x∞)e^{-νw}. -/
def act (B : RowBlock N Λ) (j : Fin N) (w : ℝ) : ℝ :=
  B.xinf j + (B.x0 j - B.xinf j) * Real.exp (-B.ν * w)

/-- 12.28 (RC8.2), linear presence: content j's presence along the block,
Σ_λγ_λ[x∞+(r⁰-x∞)e^{-λw}+λ(x⁰-x∞)𝓔_{λ,ν}(w)]. -/
def pres (B : RowBlock N Λ) (j : Fin N) (w : ℝ) : ℝ :=
  ∑ l, B.γ l * (B.xinf j + (B.r0 j l - B.xinf j) * Real.exp (-B.rate l * w) +
    B.rate l * (B.x0 j - B.xinf j) * relaxE (B.rate l) B.ν w)

omit [Fintype Λ] in
theorem xc_entire (B : RowBlock N Λ) (j : Fin N) : EntireCoeff (B.xc j) := actCoeff_entire _ _ _

theorem cc_entire (B : RowBlock N Λ) (j : Fin N) : EntireCoeff (B.cc j) :=
  entire_sum _ fun _ _ ↦ entire_const_mul _ (traceCoeff_entire _ _ _ _ _)

omit [Fintype Λ] in
theorem xc_hasSum (B : RowBlock N Λ) (j : Fin N) (w : ℝ) :
    HasSum (fun m ↦ B.xc j m * w ^ m) (B.act j w) := actCoeff_hasSum _ _ _ _

theorem cc_hasSum (B : RowBlock N Λ) (j : Fin N) (w : ℝ) :
    HasSum (fun m ↦ B.cc j m * w ^ m) (B.pres j w) := by
  unfold cc pres
  simp_rw [Finset.sum_mul]
  exact hasSum_sum fun l _ ↦ by
    have := (traceCoeff_hasSum (B.rate l) B.ν (B.r0 j l) (B.x0 j) (B.xinf j) w).mul_left (B.γ l)
    simpa [mul_assoc] using this

theorem coefA_entire (B : RowBlock N Λ) (i j l : Fin N) : EntireCoeff fun m ↦ B.coefA i m j l := by
  unfold coefA
  have h1 := entire_const_mul (-(B.M * (1 - B.β))) (entire_cauchy (B.cc_entire j) (B.xc_entire l))
  have h2 : EntireCoeff fun m ↦ -(if j = l then B.M * B.β * B.xc i m else 0) := by
    by_cases hjl : j = l
    · simpa [hjl, neg_mul, mul_assoc] using entire_const_mul (-(B.M * B.β)) (B.xc_entire i)
    · simpa [hjl] using entire_zero_ite (0 : ℝ)
  refine fun R hR ↦ ((entire_add h1 h2) R hR).congr fun m ↦ ?_
  ring_nf

theorem coefB_entire (B : RowBlock N Λ) (i j : Fin N) : EntireCoeff fun m ↦ B.coefB i m j := by
  unfold coefB
  exact entire_add (entire_const_mul _ (B.cc_entire j))
    (entire_const_mul _ (entire_cauchy (B.xc_entire i) (B.cc_entire j)))

/-- 12.28 (RC8.3): the block matrices' norms form a series converging at every radius. -/
theorem gen_summable (B : RowBlock N Λ) (i : Fin N) :
    ∀ R, 0 ≤ R → Summable fun m ↦ ‖B.gen i m‖ * R ^ m := by
  intro R hR
  have hs : Summable fun m ↦ ∑ j, (∑ l, |B.coefA i m j l| * R ^ m + |B.coefB i m j| * R ^ m) :=
    summable_sum fun j _ ↦ (summable_sum fun l _ ↦ B.coefA_entire i j l R hR).add
      (B.coefB_entire i j R hR)
  refine Summable.of_nonneg_of_le (fun m ↦ mul_nonneg (norm_nonneg _) (pow_nonneg hR m))
    (fun m ↦ ?_) hs
  calc ‖B.gen i m‖ * R ^ m ≤ (∑ j, (∑ l, |B.coefA i m j l| + |B.coefB i m j|)) * R ^ m :=
        mul_le_mul_of_nonneg_right (augGen_norm_le _ _) (pow_nonneg hR m)
    _ = ∑ j, (∑ l, |B.coefA i m j l| * R ^ m + |B.coefB i m j| * R ^ m) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [add_mul, Finset.sum_mul]

/-- 12.28 (RC8.3): along the block the generator series sums to the row's II coefficients: for
(W,c), K(w)(W,c)_j = -M(1-β)𝒞_j(w)Σ_lx_l(w)W_l-Mβx_i(w)W_j+[M(1-β)e𝒞_j(w)+Mβx_i(w)𝒞_j(w)]c. -/
theorem gen_hasSum (B : RowBlock N Λ) (i : Fin N) (w : ℝ) :
    HasSum (fun m ↦ w ^ m • B.gen i m)
      (augGen (fun j l ↦ -(B.M * (1 - B.β)) * (B.pres j w * B.act l w) -
          (if j = l then B.M * B.β * B.act i w else 0))
        (fun j ↦ B.M * (1 - B.β) * B.e * B.pres j w + B.M * B.β * (B.act i w * B.pres j w))) := by
  have hA : ∀ j l, HasSum (fun m ↦ w ^ m * B.coefA i m j l)
      (-(B.M * (1 - B.β)) * (B.pres j w * B.act l w) -
        (if j = l then B.M * B.β * B.act i w else 0)) := by
    intro j l
    have h1 := (hasSum_cauchy (B.cc_entire j) (B.xc_entire l) w (B.cc_hasSum j w)
      (B.xc_hasSum l w)).mul_left (-(B.M * (1 - B.β)))
    have h2 : HasSum (fun m ↦ (if j = l then B.M * B.β * B.xc i m else 0) * w ^ m)
        (if j = l then B.M * B.β * B.act i w else 0) := by
      by_cases hjl : j = l
      · simpa [hjl, mul_assoc] using (B.xc_hasSum i w).mul_left (B.M * B.β)
      · simp [hjl]
    convert h1.sub h2 using 1
    funext m
    unfold coefA
    ring
  have hb : ∀ j, HasSum (fun m ↦ w ^ m * B.coefB i m j)
      (B.M * (1 - B.β) * B.e * B.pres j w + B.M * B.β * (B.act i w * B.pres j w)) := by
    intro j
    have h1 := (B.cc_hasSum j w).mul_left (B.M * (1 - B.β) * B.e)
    have h2 := (hasSum_cauchy (B.xc_entire i) (B.cc_entire j) w (B.xc_hasSum i w)
      (B.cc_hasSum j w)).mul_left (B.M * B.β)
    convert h1.add h2 using 1
    funext m
    unfold coefB
    ring
  have hq : HasSum (fun m ↦ w ^ m • ((B.coefA i m, B.coefB i m) :
      (Fin N → Fin N → ℝ) × (Fin N → ℝ)))
      ((fun j l ↦ -(B.M * (1 - B.β)) * (B.pres j w * B.act l w) -
          (if j = l then B.M * B.β * B.act i w else 0)),
        (fun j ↦ B.M * (1 - B.β) * B.e * B.pres j w + B.M * B.β * (B.act i w * B.pres j w))) := by
    refine HasSum.prodMk ?_ ?_
    · rw [Pi.hasSum]; intro j; rw [Pi.hasSum]; intro l
      simpa using hA j l
    · rw [Pi.hasSum]; intro j
      simpa using hb j
  have hmap := hq.mapL (LinearMap.toContinuousLinearMap (augGenL (N := N)))
  convert hmap using 1
  · funext m
    simp only [map_smul]
    rfl
  · rfl

end RowBlock

/-- 12.28 (RC8.3): II's row drift M{(1-β)𝒞_j(e-Σ_lW_lx_l)+βx_i(𝒞_j-W_j)} is row j of the augmented
matrix [[-M(1-β)𝒞x^T-Mβx_iId, M(1-β)e𝒞+Mβx_i𝒞],[0,0]] applied to (W,1). -/
theorem drift_row_algebra (M β e Pj Xi : ℝ) (X W : Fin N → ℝ) (j : Fin N) :
    M * ((1 - β) * Pj * (e - ∑ l, W l * X l) + β * Xi * (Pj - W j)) =
      ∑ l, (-(M * (1 - β)) * (Pj * X l) - (if j = l then M * β * Xi else 0)) * W l +
        (M * (1 - β) * e * Pj + M * β * (Xi * Pj)) * 1 := by
  have hs : ∑ l, (-(M * (1 - β)) * (Pj * X l) - (if j = l then M * β * Xi else 0)) * W l =
      -(M * (1 - β)) * Pj * ∑ l, W l * X l - M * β * Xi * W j := by
    rw [Finset.sum_congr rfl (fun l _ ↦ show (-(M * (1 - β)) * (Pj * X l) -
        (if j = l then M * β * Xi else 0)) * W l = -(M * (1 - β)) * Pj * (W l * X l) -
          (if j = l then M * β * Xi * W l else 0) by split_ifs <;> ring)]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_ite_eq]
    simp
  rw [hs]
  ring

/-! ### The rows of the held-activity comparison block by block -/

namespace HeldComparison

variable {n : ℕ} {T J : Type*} {I : EquationInstance N n T Λ J}

/-- 12.28 (RC8.3): with the parts held as in paragraph 1 (the gain a constant M, the drive
D(u,q,v)=u+q, a linear presence c(r)=Σ_λγ_λr(λ)) and on a block [a,a+L] of relaxing activities with
the receiver's input a constant e, the augmented row y(s)=(W_i(a+s),1) solves
y(t)=y(0)+∫_0^tK(s)y(s)ds with K the block's evaluated generator series, so y(L)=V(L)y(0) with V the
evaluated propagator series. -/
theorem block_row (C : HeldComparison I) {M : ℝ} (gain_held : ∀ z, I.gain z = M)
    (value_held : ∀ u q v, I.drive u q v = u + q) {γ : Λ → ℝ}
    (hc : ∀ r, I.presence r = ∑ l, γ l * r l) {a L e : ℝ} (ha : 0 ≤ a) (hL : 0 ≤ L)
    (x0 xinf : Fin N → ℝ) (i : Fin N)
    (hx : ∀ w ∈ Ico a (a + L), ∀ j, C.activity w j =
      xinf j + (x0 j - xinf j) * Real.exp (-I.activity.ν * (w - a)))
    (hu : ∀ w ∈ Ico a (a + L), C.input w i = e) :
    let B : RowBlock N Λ := ⟨M, I.β, I.activity.ν, e, γ, I.rate, x0, xinf,
      fun j l ↦ mindTrace (C.path a) j l⟩
    let y : ℝ → AugRow N := fun s ↦ (fun j ↦ mindRelation (C.path (a + s)) i j, 1)
    (∀ t ∈ Icc 0 L, y t = y 0 + ∫ s in (0:ℝ)..t, powerSeriesFun (B.gen i) s (y s)) ∧
    y L = powerSeriesFun (propCoeff (B.gen i)) L (y 0) := by
  intro B y
  have hK := B.gen_summable i
  have hKc := powerSeriesFun_continuous hK
  -- the generator series is the evaluated II coefficient matrix
  have hgen : ∀ s, powerSeriesFun (B.gen i) s =
      augGen (fun j l ↦ -(B.M * (1 - B.β)) * (B.pres j s * B.act l s) -
          (if j = l then B.M * B.β * B.act i s else 0))
        (fun j ↦ B.M * (1 - B.β) * B.e * B.pres j s + B.M * B.β * (B.act i s * B.pres j s)) :=
    fun s ↦ (B.gen_hasSum i s).tsum_eq
  -- continuity of the augmented row
  have hyc : ContinuousOn y (Icc 0 L) := by
    refine ContinuousOn.prodMk (continuousOn_pi.mpr fun j ↦ ?_) continuousOn_const
    exact ((C.relation_continuous i j).comp (continuous_const.add continuous_id).continuousOn
      fun s hs ↦ (show (0:ℝ) ≤ a + s by linarith [hs.1]))
  -- the traces and presences along the block
  have htr (s : ℝ) (hs : s ∈ Icc 0 L) (j : Fin N) (l : Λ) :
      mindTrace (C.path (a + s)) j l = B.xinf j + (B.r0 j l - B.xinf j) * Real.exp (-B.rate l * s) +
        B.rate l * (B.x0 j - B.xinf j) * relaxE (B.rate l) B.ν s :=
    C.block_trace (x0 := x0 j) (xinf := xinf j) ha j l (fun w hw ↦ hx w hw j) hs
  have hpres (s : ℝ) (hs : s ∈ Icc 0 L) (j : Fin N) :
      I.presence (mindTrace (C.path (a + s)) j) = B.pres j s := by
    rw [hc]
    unfold RowBlock.pres
    exact Finset.sum_congr rfl fun l _ ↦ by rw [htr s hs j l]
  -- each relation's drift is the generator's row
  have hdrift (s : ℝ) (hs : s ∈ Ico 0 L) (j : Fin N) :
      assembledDrift I.drift (C.input (a + s)) (C.mode (a + s)) (C.path (a + s)) (.inl (i, j)) =
        (powerSeriesFun (B.gen i) s (y s)).1 j := by
    have hw : a + s ∈ Ico a (a + L) := ⟨by linarith [hs.1], by linarith [hs.2]⟩
    rw [hgen, augGen_apply, relation_drift_eq]
    simp only [currentGain, structuralBracket]
    change I.gain _ * ((1 - I.β) * I.presence (mindTrace (C.path (a + s)) j) *
      (I.drive (C.input (a + s) i) (C.mode (a + s) i) (mindValue (C.path (a + s)) i) -
        ∑ l, mindRelation (C.path (a + s)) i l * mindActivity (C.path (a + s)) l) +
      I.β * mindActivity (C.path (a + s)) i * (I.presence (mindTrace (C.path (a + s)) j) -
        mindRelation (C.path (a + s)) i j)) = _
    have hact (l : Fin N) : mindActivity (C.path (a + s)) l = B.act l s := by
      rw [C.activity_eq, hx (a + s) hw l]
      unfold RowBlock.act
      simp only [B, add_sub_cancel_left]
    rw [gain_held, value_held, hpres s ⟨hs.1, hs.2.le⟩ j, C.attention_held, hu (a + s) hw]
    simp only [hact, Pi.zero_apply, add_zero]
    exact drift_row_algebra M I.β e (B.pres j s) (B.act i s) (fun l ↦ B.act l s)
      (fun l ↦ mindRelation (C.path (a + s)) i l) j
  -- the integral equation
  have hint (t : ℝ) (ht : t ∈ Icc 0 L) :
      IntervalIntegrable (fun s ↦ powerSeriesFun (B.gen i) s (y s)) volume 0 t := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le ht.1]
    exact hKc.continuousOn.clm_apply (hyc.mono (Icc_subset_Icc le_rfl ht.2))
  have heq : ∀ t ∈ Icc 0 L, y t = y 0 + ∫ s in (0:ℝ)..t, powerSeriesFun (B.gen i) s (y s) := by
    intro t ht
    have hfst : (∫ s in (0:ℝ)..t, powerSeriesFun (B.gen i) s (y s)).1 =
        ∫ s in (0:ℝ)..t, (powerSeriesFun (B.gen i) s (y s)).1 :=
      ((ContinuousLinearMap.fst ℝ (Fin N → ℝ) ℝ).intervalIntegral_comp_comm (hint t ht)).symm
    have hsnd : (∫ s in (0:ℝ)..t, powerSeriesFun (B.gen i) s (y s)).2 = 0 := by
      have := ((ContinuousLinearMap.snd ℝ (Fin N → ℝ) ℝ).intervalIntegral_comp_comm (hint t ht))
      change (ContinuousLinearMap.snd ℝ (Fin N → ℝ) ℝ)
        (∫ (s : ℝ) in 0..t, (powerSeriesFun (B.gen i) s) (y s)) = 0
      rw [← this]
      simp [hgen, augGen_apply]
    refine Prod.ext ?_ ?_
    · funext j
      simp only [Prod.fst_add, Pi.add_apply, hfst]
      have hj : (∫ s in (0:ℝ)..t, (powerSeriesFun (B.gen i) s (y s)).1) j =
          ∫ s in (0:ℝ)..t, (powerSeriesFun (B.gen i) s (y s)).1 j := by
        have hi1 : IntervalIntegrable (fun s ↦ (powerSeriesFun (B.gen i) s (y s)).1)
            volume 0 t := by
          apply ContinuousOn.intervalIntegrable
          rw [uIcc_of_le ht.1]
          exact (hKc.continuousOn.clm_apply (hyc.mono (Icc_subset_Icc le_rfl ht.2))).fst
        exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) j
          ).intervalIntegral_comp_comm
          hi1).symm
      rw [hj]
      simp only [y, add_zero]
      rw [C.relation_segment ha (by linarith [ht.1]) i j]
      congr 1
      have hc' := intervalIntegral.integral_comp_add_left (fun w ↦ assembledDrift I.drift
        (C.input w) (C.mode w) (C.path w) (.inl (i, j))) a (a := 0) (b := t)
      simp only [add_zero] at hc'
      rw [← hc']
      exact integral_congr_Ico ht.1 fun s hs ↦ hdrift s ⟨hs.1, hs.2.trans_le ht.2⟩ j
    · simp [y, hsnd]
  exact ⟨heq, prop_solution (B.gen i) hK y hyc heq L ⟨hL, le_rfl⟩⟩

end HeldComparison

/-- 12.28 (RC8.3): the ordered product V_{k-1}⋯V_1V_0 of a sequence of block propagators, the latest
block on the left. -/
def orderedProduct {𝔸 : Type*} [Monoid 𝔸] (V : ℕ → 𝔸) : ℕ → 𝔸
  | 0 => 1
  | k + 1 => V k * orderedProduct V k

namespace HeldComparison

variable {n : ℕ} {T J : Type*} {I : EquationInstance N n T Λ J}

/-- 12.28 (RC8.3): a history of consecutive blocks [a_k,a_k+L_k), a_k=a₀+Σ_{h<k}L_h, each with
relaxing activities and a constant receiver input, takes the augmented row at a₀ to the row at a_k
by the ordered product of the blocks' evaluated propagators, each block's entering traces the
comparison's traces at its start (clause 1's (RC8.2) carried from the block before). -/
theorem history_rows (C : HeldComparison I) {M : ℝ} (gain_held : ∀ z, I.gain z = M)
    (value_held : ∀ u q v, I.drive u q v = u + q) {γ : Λ → ℝ}
    (hc : ∀ r, I.presence r = ∑ l, γ l * r l) {a0 : ℝ} (ha0 : 0 ≤ a0) (K : ℕ) (L : ℕ → ℝ)
    (hL : ∀ k, 0 ≤ L k) (x0 xinf : ℕ → Fin N → ℝ) (e : ℕ → ℝ) (i : Fin N)
    (hx : ∀ k < K, ∀ w ∈ Ico (a0 + ∑ h ∈ range k, L h) (a0 + ∑ h ∈ range k, L h + L k), ∀ j,
      C.activity w j = xinf k j + (x0 k j - xinf k j) *
        Real.exp (-I.activity.ν * (w - (a0 + ∑ h ∈ range k, L h))))
    (hu : ∀ k < K, ∀ w ∈ Ico (a0 + ∑ h ∈ range k, L h) (a0 + ∑ h ∈ range k, L h + L k),
      C.input w i = e k) :
    let a : ℕ → ℝ := fun k ↦ a0 + ∑ h ∈ range k, L h
    let blk : ℕ → RowBlock N Λ := fun k ↦ ⟨M, I.β, I.activity.ν, e k, γ, I.rate, x0 k, xinf k,
      fun j l ↦ mindTrace (C.path (a k)) j l⟩
    let V : ℕ → AugRow N →L[ℝ] AugRow N := fun k ↦ powerSeriesFun (propCoeff ((blk k).gen i)) (L k)
    ∀ k ≤ K, ((fun j ↦ mindRelation (C.path (a k)) i j, 1) : AugRow N) =
      orderedProduct V k (fun j ↦ mindRelation (C.path a0) i j, 1) := by
  intro a blk V k hk
  induction k with
  | zero => simp [a, orderedProduct]
  | succ k ih =>
    have hk' : k < K := by omega
    have hak : 0 ≤ a k := by
      simp only [a]; exact add_nonneg ha0 (Finset.sum_nonneg fun h _ ↦ hL h)
    have h := (C.block_row gain_held value_held hc hak (hL k) (x0 k) (xinf k) i
      (hx k hk') (hu k hk')).2
    have hstep : a (k + 1) = a k + L k := by simp only [a]; rw [Finset.sum_range_succ]; ring
    simp only [add_zero] at h
    rw [orderedProduct]
    change _ = V k (orderedProduct V k (fun j ↦ mindRelation (C.path a0) i j, 1))
    rw [← ih (by omega), hstep]
    exact h

end HeldComparison

/-- 12.28 (RC8.3): on a steady block (every activity held at x, every trace at its activity) the
generator is constant, and its propagator takes a row parallel to the presence column 𝒞=(Σγ)x,
(z₀𝒞,1), to (z(L)𝒞,1) with z(L)=z∞+(z₀-z∞)e^{-ΩL}, Ω=MD, D=βx_i+(1-β)x^T𝒞 ≠ 0, z∞=[(1-β)e+βx_i]/D.
-/
theorem RowBlock.steady_prop (B : RowBlock N Λ) (i : Fin N) (x : Fin N → ℝ) (hx0 : B.x0 = x)
    (hxinf : B.xinf = x) (hr : ∀ j l, B.r0 j l = x j) {Lb : ℝ} (hLb : 0 ≤ Lb) (z0 : ℝ)
    {Cv : Fin N → ℝ} (hCv : ∀ j, Cv j = (∑ l, B.γ l) * x j) {D : ℝ}
    (hDdef : D = B.β * x i + (1 - B.β) * ∑ j, Cv j * x j) (hD : D ≠ 0) :
    powerSeriesFun (propCoeff (B.gen i)) Lb ((z0 • Cv, 1) : AugRow N) =
      ((((1 - B.β) * B.e + B.β * x i) / D + (z0 - ((1 - B.β) * B.e + B.β * x i) / D) *
        Real.exp (-(B.M * D) * Lb)) • Cv, 1) := by
  set Ω := B.M * D with hΩ
  set zinf := ((1 - B.β) * B.e + B.β * x i) / D with hzinf
  have hK := B.gen_summable i
  have hact : ∀ j s, B.act j s = x j := by
    intro j s; simp [RowBlock.act, hx0, hxinf]
  have hpres : ∀ j s, B.pres j s = Cv j := by
    intro j s
    simp only [RowBlock.pres, hr, hx0, hxinf, sub_self, zero_mul, mul_zero, add_zero, hCv]
    rw [Finset.sum_mul]
  have hz : zinf * D = (1 - B.β) * B.e + B.β * x i := by
    simp only [hzinf]; field_simp
  set z : ℝ → ℝ := fun s ↦ zinf + (z0 - zinf) * Real.exp (-Ω * s) with hzdef
  set y : ℝ → AugRow N := fun s ↦ (z s • Cv, 1) with hy
  have hgen : ∀ s, powerSeriesFun (B.gen i) s (y s) = ((Ω * (zinf - z s)) • Cv, 0) := by
    intro s
    rw [show powerSeriesFun (B.gen i) s = _ from (B.gen_hasSum i s).tsum_eq, augGen_apply]
    simp only [hact, hpres, y]
    refine Prod.ext ?_ rfl
    funext j
    have := drift_row_algebra B.M B.β B.e (Cv j) (x i) x (z s • Cv) j
    simp only [Pi.smul_apply, smul_eq_mul] at this ⊢
    rw [← this]
    have hsum : ∑ l, z s * Cv l * x l = z s * ∑ l, Cv l * x l := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ ↦ by ring
    rw [hsum]
    simp only [hΩ]
    rw [hDdef] at hz ⊢
    linear_combination (-(B.M * Cv j)) * hz
  have hzc : Continuous z := by simp only [hzdef]; fun_prop
  have hyc : ContinuousOn y (Icc 0 Lb) := by
    refine ContinuousOn.prodMk ?_ continuousOn_const
    exact (hzc.smul continuous_const).continuousOn
  have heq : ∀ t ∈ Icc 0 Lb, y t = y 0 + ∫ s in (0:ℝ)..t, powerSeriesFun (B.gen i) s (y s) := by
    intro t _
    simp only [hgen]
    have hd : ∀ s ∈ uIcc 0 t, HasDerivAt (fun s ↦ ((z s • Cv, 1) : AugRow N))
        ((Ω * (zinf - z s)) • Cv, 0) s := by
      intro s _
      have h1 : HasDerivAt z (Ω * (zinf - z s)) s := by
        have h0 : HasDerivAt (fun s ↦ -Ω * s) (-Ω) s := by
          simpa using (hasDerivAt_id s).const_mul (-Ω)
        have := (h0.exp.const_mul (z0 - zinf)).const_add zinf
        have hv : Ω * (zinf - z s) = (z0 - zinf) * (Real.exp (-Ω * s) * (-Ω)) := by
          simp only [hzdef]; ring
        rw [hv]
        exact this
      exact (h1.smul_const Cv).prodMk (hasDerivAt_const s (1 : ℝ))
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      (Continuous.intervalIntegrable (((continuous_const.mul (continuous_const.sub hzc)).smul
        continuous_const).prodMk continuous_const) _ _)]
    simp [y]
  have := prop_solution (B.gen i) hK y hyc heq Lb ⟨hLb, le_rfl⟩
  simp only [y, hzdef, mul_zero, Real.exp_zero, mul_one, add_sub_cancel] at this
  exact this.symm

/-- 12.28 (RC8.3, block order matters): two steady blocks with the same activities x (x_i > 0,
traces at their activities) and receiver drives e₁ ≠ e₂, of positive lengths, for an instance with M
> 0, 0 < β < 1 and a presence column 𝒞=(Σγ)x ≠ 0: the two orders of their propagators differ; on
(0,1) they differ by ((z∞₂-z∞₁)(1-e^{-ΩL₁})(1-e^{-ΩL₂})𝒞,0). -/
theorem RowBlock.block_order (B1 B2 : RowBlock N Λ) (i : Fin N) (x : Fin N → ℝ)
    (hM : B1.M = B2.M) (hβ : B1.β = B2.β) (hγ : B1.γ = B2.γ)
    (h1x0 : B1.x0 = x) (h1xinf : B1.xinf = x) (h1r : ∀ j l, B1.r0 j l = x j)
    (h2x0 : B2.x0 = x) (h2xinf : B2.xinf = x) (h2r : ∀ j l, B2.r0 j l = x j)
    (hM0 : 0 < B1.M) (hβ0 : 0 < B1.β) (hβ1 : B1.β < 1) (hxi : 0 < x i)
    (hxn : ∀ j, 0 ≤ x j) (hγ0 : 0 ≤ ∑ l, B1.γ l)
    (hCv : (fun j ↦ (∑ l, B1.γ l) * x j) ≠ 0) (he : B1.e ≠ B2.e) {L1 L2 : ℝ} (hL1 : 0 < L1)
    (hL2 : 0 < L2) :
    powerSeriesFun (propCoeff (B2.gen i)) L2 * powerSeriesFun (propCoeff (B1.gen i)) L1 ≠
      powerSeriesFun (propCoeff (B1.gen i)) L1 * powerSeriesFun (propCoeff (B2.gen i)) L2 := by
  intro hcomm
  obtain ⟨Cv, hCv1⟩ : ∃ Cv : Fin N → ℝ, ∀ j, Cv j = (∑ l, B1.γ l) * x j := ⟨_, fun j ↦ rfl⟩
  have hCv2 : ∀ j, Cv j = (∑ l, B2.γ l) * x j := by intro j; rw [hCv1, hγ]
  have hCvne : Cv ≠ 0 := by
    intro h0; apply hCv; funext j; rw [← hCv1 j, h0]
  obtain ⟨D, hD1⟩ : ∃ D, D = B1.β * x i + (1 - B1.β) * ∑ j, Cv j * x j := ⟨_, rfl⟩
  have hD2 : D = B2.β * x i + (1 - B2.β) * ∑ j, Cv j * x j := by rw [hD1, hβ]
  have hLp0 : 0 ≤ ∑ j, Cv j * x j := Finset.sum_nonneg fun j _ ↦ by
    rw [hCv1]; exact mul_nonneg (mul_nonneg hγ0 (hxn j)) (hxn j)
  have hD : 0 < D := by
    have := mul_pos hβ0 hxi; have := mul_nonneg (by linarith : (0:ℝ) ≤ 1 - B1.β) hLp0
    rw [hD1]; linarith
  have hV1 (z0 : ℝ) := B1.steady_prop i x h1x0 h1xinf h1r hL1.le z0 hCv1 hD1 hD.ne'
  have hV2 (z0 : ℝ) := B2.steady_prop i x h2x0 h2xinf h2r hL2.le z0 hCv2 hD2 hD.ne'
  have e12 := congrArg (fun F : AugRow N →L[ℝ] AugRow N ↦ F (((0:ℝ) • Cv, (1:ℝ)) : AugRow N)) hcomm
  change powerSeriesFun (propCoeff (B2.gen i)) L2 (powerSeriesFun (propCoeff (B1.gen i)) L1
      (((0:ℝ) • Cv, (1:ℝ)) : AugRow N)) = powerSeriesFun (propCoeff (B1.gen i)) L1
      (powerSeriesFun (propCoeff (B2.gen i)) L2 (((0:ℝ) • Cv, (1:ℝ)) : AugRow N)) at e12
  rw [hV1 0, hV2, hV2 0, hV1] at e12
  rw [← hM, ← hβ] at e12
  set z1 := ((1 - B1.β) * B1.e + B1.β * x i) / D with hz1
  set z2 := ((1 - B1.β) * B2.e + B1.β * x i) / D with hz2
  set E1 := Real.exp (-(B1.M * D) * L1) with hE1
  set E2 := Real.exp (-(B1.M * D) * L2) with hE2
  have hΩ0 : 0 < B1.M * D := mul_pos hM0 hD
  have hE1' : E1 < 1 := by rw [hE1, Real.exp_lt_one_iff]; nlinarith
  have hE2' : E2 < 1 := by rw [hE2, Real.exp_lt_one_iff]; nlinarith
  have hfst := congrArg Prod.fst e12
  simp only at hfst
  have hz12 : z2 - z1 ≠ 0 := by
    rw [hz1, hz2, ← sub_div]
    refine div_ne_zero ?_ hD.ne'
    have : (1 - B1.β) * B2.e + B1.β * x i - ((1 - B1.β) * B1.e + B1.β * x i) =
        (1 - B1.β) * (B2.e - B1.e) := by ring
    rw [this]
    exact mul_ne_zero (by linarith) (sub_ne_zero.mpr (Ne.symm he))
  have hne : z2 + (z1 + (0 - z1) * E1 - z2) * E2 - (z1 + (z2 + (0 - z2) * E2 - z1) * E1) ≠ 0 := by
    have hdiff : z2 + (z1 + (0 - z1) * E1 - z2) * E2 - (z1 + (z2 + (0 - z2) * E2 - z1) * E1) =
        (z2 - z1) * (1 - E1) * (1 - E2) := by ring
    rw [hdiff]
    exact mul_ne_zero (mul_ne_zero hz12 (by linarith)) (by linarith)
  have h0 : (z2 + (z1 + (0 - z1) * E1 - z2) * E2 -
      (z1 + (z2 + (0 - z2) * E2 - z1) * E1)) • Cv = 0 := by
    rw [sub_smul, hfst, sub_self]
  rcases smul_eq_zero.mp h0 with h | h
  · exact hne h
  · exact hCvne h

end
end MindFormal
