import MindFormal.Chapters.Ch07Concepts.TargetAlgebra
set_option linter.style.header false
set_option linter.style.whitespace false

/-!
Chapter 7's (Concepts) closed comparisons in reals: the affine-center obstruction and its escape
price (10.12 (CC3.2)–(CC3.3)), the positive definition (CC3.4), the record geometry of 10.14
((CC5.2)–(CC5.4), the binary boundary, the continuing learner's bounds), the causal asymmetry's
interval (10.13 (CC4.1)), the balanced row's partial directions (10.17 (CC9.7)), the incoming-link
delay (10.18 (AB1.9)) and the population bound (10.19 (AB2.2)). Nothing here is tagged.
-/

namespace MindFormal
noncomputable section
open Set Finset
open scoped BigOperators

/-! ### 10.12 -/

/-- (CC3.2): on a common affine branch the center's share is a convex combination of the members'
shares with weights π_j𝒫(z_j)/𝒫(z_∘), so it is at most any bound on them. -/
theorem affine_center_share {ι : Type*} [Fintype ι] (π Jm P : ι → ℝ) (hπ : ∀ j, 0 ≤ π j)
    (hP : ∀ j, 0 < P j) (hsum : ∑ j, π j = 1) {S : ℝ} (hS : ∀ j, Jm j / P j ≤ S) :
    (∑ j, π j * Jm j) / (∑ j, π j * P j) =
      ∑ j, (π j * P j / ∑ l, π l * P l) * (Jm j / P j) ∧
    (∑ j, π j * Jm j) / (∑ j, π j * P j) ≤ S := by
  have hPc : 0 < ∑ j, π j * P j := by
    obtain ⟨j0, hj0⟩ : ∃ j, 0 < π j := by
      by_contra h; push Not at h
      have : ∑ j, π j ≤ 0 := Finset.sum_nonpos fun j _ ↦ h j
      linarith
    exact lt_of_lt_of_le (mul_pos hj0 (hP j0))
      (Finset.single_le_sum (fun j _ ↦ mul_nonneg (hπ j) (hP j).le) (Finset.mem_univ j0))
  have hid : (∑ j, π j * Jm j) / (∑ j, π j * P j) =
      ∑ j, (π j * P j / ∑ l, π l * P l) * (Jm j / P j) := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have := (hP j).ne'
    field_simp
  refine ⟨hid, ?_⟩
  rw [div_le_iff₀ hPc, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  have h := (div_le_iff₀ (hP j)).1 (hS j)
  nlinarith [hπ j]

/-- (CC3.3): with S_max ≥ g the largest member share or the clip, the center's clipped target
exceeds S_max−g exactly when Δ𝒥−S_maxΔ𝒫 > S_max𝒫^mix−𝒥^mix, whose right side is nonnegative when
every member's share is at most S_max. -/
theorem escape_price_iff {ι : Type*} [Fintype ι] (π Jm P : ι → ℝ) (hπ : ∀ j, 0 ≤ π j)
    (hP : ∀ j, 0 < P j) {Jc Pc g Smax : ℝ} (hPc : 0 < Pc) (hg : g ≤ Smax)
    (hS : ∀ j, Jm j / P j ≤ Smax) :
    (Smax - g < max (Jc / Pc - g) 0 ↔
      Smax * (∑ j, π j * P j) - ∑ j, π j * Jm j <
        (Jc - ∑ j, π j * Jm j) - Smax * (Pc - ∑ j, π j * P j)) ∧
    0 ≤ Smax * (∑ j, π j * P j) - ∑ j, π j * Jm j := by
  have h1 : Smax - g < max (Jc / Pc - g) 0 ↔ Smax < Jc / Pc := by
    constructor
    · intro h
      rcases le_total (Jc / Pc - g) 0 with h0 | h0
      · rw [max_eq_right h0] at h; linarith
      · rw [max_eq_left h0] at h; linarith
    · intro h; exact lt_max_of_lt_left (by linarith)
  refine ⟨?_, ?_⟩
  · rw [h1, lt_div_iff₀ hPc]
    constructor <;> intro h <;> linarith
  · rw [sub_nonneg, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have h := (div_le_iff₀ (hP j)).1 (hS j)
    nlinarith [hπ j]

/-- (CC3.4): with each omission subtracting its feature's complete gain, all required features
suffice and every proper omission is rejected exactly when 0 ≤ 𝓜_all < min_j 𝓑_j. -/
theorem definition_iff {ι : Type*} (B : ι → ℝ) (M : ℝ) :
    (0 ≤ M ∧ ∀ S : Finset ι, S.Nonempty → M - ∑ j ∈ S, B j < 0) ↔ (0 ≤ M ∧ ∀ j, M < B j) := by
  constructor
  · rintro ⟨h0, h⟩
    refine ⟨h0, fun j ↦ ?_⟩
    have := h {j} (Finset.singleton_nonempty j)
    simp only [Finset.sum_singleton] at this
    linarith
  · rintro ⟨h0, h⟩
    refine ⟨h0, fun S ⟨j, hj⟩ ↦ ?_⟩
    have hpos : ∀ l, 0 ≤ B l := fun l ↦ by linarith [h l]
    have : B j ≤ ∑ l ∈ S, B l := Finset.single_le_sum (fun l _ ↦ hpos l) hj
    linarith [h j]

/-! ### 10.13 -/

/-- (CC4.1): from probability intervals the asymmetry's lower bound takes lower endpoints on its
positive terms and upper on its negative terms, and the upper bound the reverse. -/
theorem asymmetry_interval {a b c d al au bl bu cl cu dl du : ℝ} (ha : al ≤ a ∧ a ≤ au)
    (hb : bl ≤ b ∧ b ≤ bu) (hc : cl ≤ c ∧ c ≤ cu) (hd : dl ≤ d ∧ d ≤ du) :
    al - bu - cu + dl ≤ a - b - c + d ∧ a - b - c + d ≤ au - bl - cl + du := by
  constructor <;> linarith [ha.1, ha.2, hb.1, hb.2, hc.1, hc.2, hd.1, hd.2]

/-! ### 10.14 -/

variable {L : Type*} [Fintype L]

/-- The label-only disagreement 1−𝐩·𝐩' of two independent records. -/
def labelDisagreement (p p' : L → ℝ) : ℝ := 1 - ∑ a, p a * p' a

/-- (CC5.2)–(CC5.3): label-only differences between pairs and across learning, and the excess over
the repeated-view baselines ½‖𝐩−𝐩'‖². -/
theorem record_differences (pa pb pc pd p p' : L → ℝ) :
    labelDisagreement pa pb - labelDisagreement pc pd =
      ∑ a, pc a * pd a - ∑ a, pa a * pb a ∧
    labelDisagreement p p' - (labelDisagreement p p + labelDisagreement p' p') / 2 =
      (∑ a, (p a - p' a) ^ 2) / 2 := by
  refine ⟨by simp only [labelDisagreement]; ring, ?_⟩
  simp only [labelDisagreement]
  have : ∑ a, (p a - p' a) ^ 2 = ∑ a, p a * p a + ∑ a, p' a * p' a - 2 * ∑ a, p a * p' a := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun a _ ↦ by ring
  rw [this]
  ring

/-- (CC5.4): merging recorded fine labels by G removes exactly the differences between fine labels
it identifies: 𝒟_fine−𝒟_merged=Σ_{i≠j, G(i)=G(j)}p_ip'_j, nonnegative for nonnegative masses. -/
theorem merge_loss {L' : Type*} [Fintype L'] [DecidableEq L'] [DecidableEq L] (G : L → L')
    (p p' : L → ℝ) (hp : ∀ a, 0 ≤ p a) (hp' : ∀ a, 0 ≤ p' a) :
    labelDisagreement p p' -
        labelDisagreement (fun k ↦ ∑ a ∈ univ.filter (fun a ↦ G a = k), p a)
          (fun k ↦ ∑ a ∈ univ.filter (fun a ↦ G a = k), p' a) =
      ∑ a, ∑ b ∈ univ.filter (fun b ↦ b ≠ a ∧ G b = G a), p a * p' b ∧
    0 ≤ ∑ a, ∑ b ∈ univ.filter (fun b ↦ b ≠ a ∧ G b = G a), p a * p' b := by
  refine ⟨?_, Finset.sum_nonneg fun a _ ↦ Finset.sum_nonneg fun b _ ↦ mul_nonneg (hp a) (hp' b)⟩
  simp only [labelDisagreement]
  have hmerged : ∑ k, (∑ a ∈ univ.filter (fun a ↦ G a = k), p a) *
      (∑ b ∈ univ.filter (fun b ↦ G b = k), p' b) =
      ∑ a, ∑ b ∈ univ.filter (fun b ↦ G b = G a), p a * p' b := by
    set q' : L' → ℝ := fun k ↦ ∑ b ∈ univ.filter (fun b ↦ G b = k), p' b with hq'
    have hl : ∀ k, (∑ a ∈ univ.filter (fun a ↦ G a = k), p a) * q' k =
        ∑ a ∈ univ.filter (fun a ↦ G a = k), p a * q' (G a) := by
      intro k
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun a ha ↦ by rw [(Finset.mem_filter.mp ha).2]
    have hr : ∀ a, ∑ b ∈ univ.filter (fun b ↦ G b = G a), p a * p' b = p a * q' (G a) := by
      intro a; rw [hq', Finset.mul_sum]
    change ∑ k, (∑ a ∈ univ.filter (fun a ↦ G a = k), p a) * q' k = _
    simp only [hl, hr]
    exact Finset.sum_fiberwise univ G (fun a ↦ p a * q' (G a))
  rw [hmerged]
  have hsplit : ∀ a, ∑ b ∈ univ.filter (fun b ↦ G b = G a), p a * p' b =
      p a * p' a + ∑ b ∈ univ.filter (fun b ↦ b ≠ a ∧ G b = G a), p a * p' b := by
    intro a
    have : univ.filter (fun b ↦ G b = G a) =
        insert a (univ.filter (fun b ↦ b ≠ a ∧ G b = G a)) := by
      ext b
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      constructor
      · intro h; by_cases hb : b = a
        · exact Or.inl hb
        · exact Or.inr ⟨hb, h⟩
      · rintro (rfl | ⟨-, h⟩)
        · rfl
        · exact h
    rw [this, Finset.sum_insert (by simp)]
  simp only [hsplit, Finset.sum_add_distrib]
  ring

/-- The binary boundary: with q=p_R/(p_L+p_R) and b=2q−1, the arrival-conditioned label-difference
probability q(1−q')+(1−q)q' is (1−bb')/2: above 1/2 for a straddling pair (bb'<0), below for a pair
on one side (bb'>0), and two such pairs differ by (b_cb_d−b_ab_b)/2. -/
theorem binary_boundary (q q' : ℝ) :
    q * (1 - q') + (1 - q) * q' = (1 - (2 * q - 1) * (2 * q' - 1)) / 2 ∧
    ((2 * q - 1) * (2 * q' - 1) < 0 → 1 / 2 < q * (1 - q') + (1 - q) * q') ∧
    (0 < (2 * q - 1) * (2 * q' - 1) → q * (1 - q') + (1 - q) * q' < 1 / 2) := by
  have h : q * (1 - q') + (1 - q) * q' = (1 - (2 * q - 1) * (2 * q' - 1)) / 2 := by ring
  exact ⟨h, fun hn ↦ by rw [h]; linarith, fun hp ↦ by rw [h]; linarith⟩

/-! ### 10.17 -/

/-- (CC9.6)–(CC9.7): the balanced row's value C_j[(1−β)e+βx]/((1−β)Σ_dC_dx_d+βx). -/
def balancedLink {ι : Type*} [Fintype ι] (β e x : ℝ) (Cv X : ι → ℝ) (j : ι) : ℝ :=
  Cv j * ((1 - β) * e + β * x) / ((1 - β) * ∑ d, Cv d * X d + β * x)

/-- (CC9.7): the partial direction of the balanced link in the receiver's drive, (1−β)C_j/𝓛. -/
theorem balancedLink_deriv_drive {ι : Type*} [Fintype ι] (β e x : ℝ) (Cv X : ι → ℝ) (j : ι) :
    HasDerivAt (fun e' ↦ balancedLink β e' x Cv X j)
      ((1 - β) * Cv j / ((1 - β) * ∑ d, Cv d * X d + β * x)) e := by
  have h : HasDerivAt (fun e' ↦ Cv j * ((1 - β) * e' + β * x)) (Cv j * (1 - β)) e := by
    have := (((hasDerivAt_id e).const_mul (1 - β)).add_const (β * x)).const_mul (Cv j)
    simpa using this
  have h2 := h.div_const ((1 - β) * ∑ d, Cv d * X d + β * x)
  unfold balancedLink
  exact h2.congr_deriv (by ring)

theorem update_presence_sum {ι : Type*} [Fintype ι] [DecidableEq ι] (Cv X : ι → ℝ) (d : ι)
    (c : ℝ) : ∑ l, Function.update Cv d c l * X l = ∑ l, Cv l * X l + (c - Cv d) * X d := by
  rw [← Finset.add_sum_erase _ _ (mem_univ d), ← Finset.add_sum_erase _ _ (mem_univ d)]
  simp only [Function.update_self]
  have : ∑ l ∈ univ.erase d, Function.update Cv d c l * X l = ∑ l ∈ univ.erase d, Cv l * X l :=
    Finset.sum_congr rfl fun l hl ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hl)]
  rw [this]; ring

/-- (CC9.7): the partial direction of the balanced link in its own sender's presence C_j, holding
all other arguments: 𝓕[𝓛−(1−β)C_jx_j]/𝓛². -/
theorem balancedLink_deriv_own_presence {ι : Type*} [Fintype ι] [DecidableEq ι] (β e x : ℝ)
    (Cv X : ι → ℝ) (j : ι) (hL : (1 - β) * ∑ l, Cv l * X l + β * x ≠ 0) :
    HasDerivAt (fun c ↦ balancedLink β e x (Function.update Cv j c) X j)
      (((1 - β) * e + β * x) * (((1 - β) * ∑ l, Cv l * X l + β * x) - (1 - β) * Cv j * X j) /
        ((1 - β) * ∑ l, Cv l * X l + β * x) ^ 2) (Cv j) := by
  have hf : (fun c ↦ balancedLink β e x (Function.update Cv j c) X j) = fun c ↦
      c * ((1 - β) * e + β * x) / ((1 - β) * (∑ l, Cv l * X l + (c - Cv j) * X j) + β * x) := by
    funext c; simp only [balancedLink, Function.update_self, update_presence_sum]
  rw [hf]
  have hnum : HasDerivAt (fun c ↦ c * ((1 - β) * e + β * x)) ((1 - β) * e + β * x) (Cv j) := by
    simpa using (hasDerivAt_id (Cv j)).mul_const ((1 - β) * e + β * x)
  have hden : HasDerivAt (fun c ↦ (1 - β) * (∑ l, Cv l * X l + (c - Cv j) * X j) + β * x)
      ((1 - β) * X j) (Cv j) := by
    have := ((((hasDerivAt_id (Cv j)).sub_const (Cv j)).mul_const (X j)).const_add
      (∑ l, Cv l * X l)).const_mul (1 - β) |>.add_const (β * x)
    simpa using this
  have h0 : (1 - β) * (∑ l, Cv l * X l + (Cv j - Cv j) * X j) + β * x ≠ 0 := by
    simpa using hL
  refine (hnum.fun_div hden h0).congr_deriv ?_
  simp only [sub_self, zero_mul, add_zero]
  field_simp

/-- (CC9.7): the partial direction of the balanced link in another sender's presence C_d (d≠j),
holding all other arguments: −(1−β)C_j𝓕x_d/𝓛² ≤ 0 for nonnegative arguments. -/
theorem balancedLink_deriv_other_presence {ι : Type*} [Fintype ι] [DecidableEq ι] (β e x : ℝ)
    (Cv X : ι → ℝ) (j d : ι) (hdj : d ≠ j) (hL : (1 - β) * ∑ l, Cv l * X l + β * x ≠ 0) :
    HasDerivAt (fun c ↦ balancedLink β e x (Function.update Cv d c) X j)
      (-((1 - β) * Cv j * ((1 - β) * e + β * x) * X d) /
        ((1 - β) * ∑ l, Cv l * X l + β * x) ^ 2) (Cv d) := by
  have hf : (fun c ↦ balancedLink β e x (Function.update Cv d c) X j) = fun c ↦
      Cv j * ((1 - β) * e + β * x) / ((1 - β) * (∑ l, Cv l * X l + (c - Cv d) * X d) + β * x) := by
    funext c
    simp only [balancedLink, Function.update_of_ne (Ne.symm hdj), update_presence_sum]
  rw [hf]
  have hden : HasDerivAt (fun c ↦ (1 - β) * (∑ l, Cv l * X l + (c - Cv d) * X d) + β * x)
      ((1 - β) * X d) (Cv d) := by
    have := ((((hasDerivAt_id (Cv d)).sub_const (Cv d)).mul_const (X d)).const_add
      (∑ l, Cv l * X l)).const_mul (1 - β) |>.add_const (β * x)
    simpa using this
  have h0 : (1 - β) * (∑ l, Cv l * X l + (Cv d - Cv d) * X d) + β * x ≠ 0 := by
    simpa using hL
  refine ((hasDerivAt_const (Cv d) (Cv j * ((1 - β) * e + β * x))).fun_div hden h0).congr_deriv ?_
  simp only [sub_self, zero_mul, add_zero]
  field_simp
  ring

/-- (CC9.7): the partial direction of the balanced link in the receiver's own activity, with its
presence C_i in the load: C_j{β𝓛−𝓕[β+(1−β)C_i]}/𝓛², which can take either sign. -/
theorem balancedLink_deriv_activity {ι : Type*} [Fintype ι] [DecidableEq ι] (β e : ℝ)
    (Cv X : ι → ℝ) (i j : ι) (hL : (1 - β) * ∑ l, Cv l * X l + β * X i ≠ 0) :
    HasDerivAt (fun y ↦ balancedLink β e y Cv (Function.update X i y) j)
      (Cv j * (β * ((1 - β) * ∑ l, Cv l * X l + β * X i) -
        ((1 - β) * e + β * X i) * (β + (1 - β) * Cv i)) /
          ((1 - β) * ∑ l, Cv l * X l + β * X i) ^ 2) (X i) := by
  have hsum : ∀ y, ∑ l, Cv l * Function.update X i y l = ∑ l, Cv l * X l + Cv i * (y - X i) := by
    intro y
    rw [← Finset.add_sum_erase _ _ (mem_univ i), ← Finset.add_sum_erase _ _ (mem_univ i)]
    simp only [Function.update_self]
    have : ∑ l ∈ univ.erase i, Cv l * Function.update X i y l = ∑ l ∈ univ.erase i, Cv l * X l :=
      Finset.sum_congr rfl fun l hl ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hl)]
    rw [this]; ring
  have hf : (fun y ↦ balancedLink β e y Cv (Function.update X i y) j) = fun y ↦
      Cv j * ((1 - β) * e + β * y) / ((1 - β) * (∑ l, Cv l * X l + Cv i * (y - X i)) + β * y) := by
    funext y; simp only [balancedLink, hsum]
  rw [hf]
  have hnum : HasDerivAt (fun y ↦ Cv j * ((1 - β) * e + β * y)) (Cv j * β) (X i) := by
    simpa using (((hasDerivAt_id (X i)).const_mul β).const_add ((1 - β) * e)).const_mul (Cv j)
  have hden : HasDerivAt (fun y ↦ (1 - β) * (∑ l, Cv l * X l + Cv i * (y - X i)) + β * y)
      ((1 - β) * Cv i + β) (X i) := by
    have h1 := ((((hasDerivAt_id (X i)).sub_const (X i)).const_mul (Cv i)).const_add
      (∑ l, Cv l * X l)).const_mul (1 - β)
    have h2 := (hasDerivAt_id (X i)).const_mul β
    have := h1.fun_add h2
    simpa using this
  have h0 : (1 - β) * (∑ l, Cv l * X l + Cv i * (X i - X i)) + β * X i ≠ 0 := by
    simpa using hL
  refine (hnum.fun_div hden h0).congr_deriv ?_
  simp only [sub_self, mul_zero, add_zero]
  field_simp
  ring

/-- The whole-mind value balance: with C_{i₀}>0, the surprise κ−(Σ_jC_jv_j)/τ at settled traces
equals a chosen δ exactly when v_{i₀}={τ(κ−δ)−Σ_{j≠i₀}C_jv_j}/C_{i₀}. -/
theorem value_balance_param {ι : Type*} [Fintype ι] [DecidableEq ι] (Cv v : ι → ℝ) (i0 : ι)
    (hC : 0 < Cv i0) {κ δ τ : ℝ} (hτ : 0 < τ) :
    κ - (∑ j, Cv j * v j) / τ = δ ↔
      v i0 = (τ * (κ - δ) - ∑ j ∈ univ.erase i0, Cv j * v j) / Cv i0 := by
  rw [← Finset.add_sum_erase _ _ (mem_univ i0), eq_div_iff hC.ne']
  constructor <;> intro h
  · field_simp at h; linarith
  · field_simp; linarith

/-! ### 10.18 -/

/-- (AB1.9): with 𝔄=βb_hb_j>0 and a level 0<L<𝔄/d, the incoming link 𝔄/d(1−e^{−μdt}) reaches L at
t_L(d)=log(𝔄/(𝔄−Ld))/(μd), and t_L strictly increases with the co-active load d:
dt_L/dd=(z/(1−z)+log(1−z))/(μd²)>0, z=Ld/𝔄. -/
theorem link_delay {A Lv μ d : ℝ} (hA : 0 < A) (hL : 0 < Lv) (hμ : 0 < μ) (hd : 0 < d)
    (hLd : Lv * d < A) :
    let z := Lv * d / A
    A / d * (1 - Real.exp (-(μ * d * (Real.log (A / (A - Lv * d)) / (μ * d))))) = Lv ∧
    HasDerivAt (fun d' ↦ Real.log (A / (A - Lv * d')) / (μ * d'))
      ((z / (1 - z) + Real.log (1 - z)) / (μ * d ^ 2)) d ∧
    0 < (z / (1 - z) + Real.log (1 - z)) / (μ * d ^ 2) := by
  intro z
  have hALd : 0 < A - Lv * d := by linarith
  have hz0 : 0 < z := div_pos (mul_pos hL hd) hA
  have hz1 : z < 1 := (div_lt_one hA).2 hLd
  refine ⟨?_, ?_, ?_⟩
  · have : μ * d * (Real.log (A / (A - Lv * d)) / (μ * d)) = Real.log (A / (A - Lv * d)) := by
      field_simp
    rw [this, Real.exp_neg, Real.exp_log (div_pos hA hALd)]
    field_simp
    ring
  · have hlog : HasDerivAt (fun d' ↦ Real.log (A / (A - Lv * d')))
        (Lv / (A - Lv * d)) d := by
      have h1 : HasDerivAt (fun d' ↦ A - Lv * d') (-Lv) d := by
        simpa using ((hasDerivAt_id d).const_mul Lv).const_sub A
      have h2 : HasDerivAt (fun d' ↦ A / (A - Lv * d')) (-(A * -Lv) / (A - Lv * d) ^ 2) d := by
        have := (hasDerivAt_const d A).fun_div h1 hALd.ne'
        exact this.congr_deriv (by ring)
      refine (h2.log (div_pos hA hALd).ne').congr_deriv ?_
      field_simp
    have hden : HasDerivAt (fun d' ↦ μ * d') μ d := by
      simpa using (hasDerivAt_id d).const_mul μ
    refine (hlog.fun_div hden (mul_pos hμ hd).ne').congr_deriv ?_
    have hlz : Real.log (1 - z) = -Real.log (A / (A - Lv * d)) := by
      rw [← Real.log_inv]
      congr 1
      simp only [z]
      field_simp
    rw [hlz]
    simp only [z]
    have : 1 - Lv * d / A ≠ 0 := by
      have : Lv * d / A < 1 := hz1
      linarith
    field_simp
    ring
  · apply div_pos _ (mul_pos hμ (pow_pos hd 2))
    have hy : 1 < 1 / (1 - z) := by rw [lt_div_iff₀ (by linarith)]; linarith
    have hlt := Real.log_lt_sub_one_of_pos (by linarith : (0:ℝ) < 1 / (1 - z)) hy.ne'
    rw [Real.log_div one_ne_zero (by linarith), Real.log_one, zero_sub] at hlt
    have hz' : 1 - z ≠ 0 := by linarith
    have : 1 / (1 - z) - 1 = z / (1 - z) := by field_simp; ring
    linarith

/-! ### 10.19 -/

/-- (AB2.2): with preparation mass p (the separate arm's; the comparison arm's is the same, and only
its transfer on the set is used), transfer at least 1−ε_c on it after comparison and at most ε_s on
it after separate study, the population difference is at least p(1−ε_c−ε_s)−(1−p). -/
theorem population_bound {Ω : Type*} [MeasurableSpace Ω] (μc μs : MeasureTheory.Measure Ω)
    [MeasureTheory.IsProbabilityMeasure μc] [MeasureTheory.IsProbabilityMeasure μs]
    {Prep Tr : Set Ω} (hPrep : MeasurableSet Prep) {p εc εs : ℝ} (hps : μs.real Prep = p)
    (hc : (1 - εc) * p ≤ μc.real (Tr ∩ Prep)) (hs : μs.real (Tr ∩ Prep) ≤ εs * p) :
    p * (1 - εc - εs) - (1 - p) ≤ μc.real Tr - μs.real Tr := by
  have hsplit : ∀ μ : MeasureTheory.Measure Ω, [MeasureTheory.IsProbabilityMeasure μ] →
      μ.real Tr = μ.real (Tr ∩ Prep) + μ.real (Tr \ Prep) := fun μ _ ↦
    (MeasureTheory.measureReal_inter_add_sdiff (s := Tr) hPrep).symm
  have hcomp : ∀ μ : MeasureTheory.Measure Ω, [MeasureTheory.IsProbabilityMeasure μ] →
      μ.real (Tr \ Prep) ≤ 1 - μ.real Prep := fun μ _ ↦ by
    rw [← MeasureTheory.probReal_compl_eq_one_sub hPrep]
    exact MeasureTheory.measureReal_mono (fun x hx ↦ hx.2)
  rw [hsplit μc, hsplit μs]
  have h1 := hcomp μs
  have h2 : 0 ≤ μc.real (Tr \ Prep) := MeasureTheory.measureReal_nonneg
  rw [hps] at h1
  nlinarith

/-! ### The paired record -/

/-- (CC5.1): two independent probe records (label, arrival time), the label o standing for no
arrival: under the product of their laws, the chance that the records differ (different labels, or
the same real label more than Δ apart) is 1−p(o)p'(o)−Σ_{a≠o}(μ⊗μ'){both a, |s−t| ≤ Δ}. -/
theorem paired_disagreement {L : Type*} [Fintype L] [DecidableEq L] [MeasurableSpace L]
    [MeasurableSingletonClass L] (o : L) (μ μ' : MeasureTheory.Measure (L × ℝ))
    [MeasureTheory.IsProbabilityMeasure μ] [MeasureTheory.IsProbabilityMeasure μ'] (Δ : ℝ) :
    (μ.prod μ').real {p : (L × ℝ) × (L × ℝ) | ¬ ((p.1.1 = o ∧ p.2.1 = o) ∨
        (p.1.1 = p.2.1 ∧ p.1.1 ≠ o ∧ |p.1.2 - p.2.2| ≤ Δ))} =
      1 - μ.real {r | r.1 = o} * μ'.real {r | r.1 = o} -
        ∑ a ∈ Finset.univ.erase o, (μ.prod μ').real
          {p : (L × ℝ) × (L × ℝ) | p.1.1 = a ∧ p.2.1 = a ∧ |p.1.2 - p.2.2| ≤ Δ} := by
  have : MeasureTheory.IsProbabilityMeasure (μ.prod μ') := inferInstance
  set A0 : Set ((L × ℝ) × (L × ℝ)) := {r : L × ℝ | r.1 = o} ×ˢ {r : L × ℝ | r.1 = o}
  set A : L → Set ((L × ℝ) × (L × ℝ)) :=
    fun a ↦ {p | p.1.1 = a ∧ p.2.1 = a ∧ |p.1.2 - p.2.2| ≤ Δ}
  have hfst : ∀ a : L, MeasurableSet {r : L × ℝ | r.1 = a} :=
    fun a ↦ measurable_fst (measurableSet_singleton a)
  have hA : ∀ a, MeasurableSet (A a) := by
    intro a
    refine ((measurable_fst.comp measurable_fst) (measurableSet_singleton a)).inter
      (((measurable_fst.comp measurable_snd) (measurableSet_singleton a)).inter ?_)
    exact measurableSet_le (((measurable_snd.comp measurable_fst).sub
      (measurable_snd.comp measurable_snd)).abs) measurable_const
  have hset : {p : (L × ℝ) × (L × ℝ) | (p.1.1 = o ∧ p.2.1 = o) ∨
      (p.1.1 = p.2.1 ∧ p.1.1 ≠ o ∧ |p.1.2 - p.2.2| ≤ Δ)} =
      A0 ∪ ⋃ a ∈ Finset.univ.erase o, A a := by
    ext p
    simp only [A0, A, Set.mem_ofPred_eq, Set.mem_union, Set.mem_prod, Set.mem_iUnion,
      Finset.mem_erase, Finset.mem_univ, and_true, exists_prop]
    constructor
    · rintro (h | ⟨h1, h2, h3⟩)
      · exact Or.inl h
      · exact Or.inr ⟨p.1.1, h2, rfl, h1.symm, h3⟩
    · rintro (h | ⟨a, ha, h1, h2, h3⟩)
      · exact Or.inl h
      · exact Or.inr ⟨by rw [h1, h2], by rw [h1]; exact ha, h3⟩
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ.erase o)) A := by
    intro a _ b _ hab
    exact Set.disjoint_left.2 fun p hpa hpb ↦ hab (hpa.1.symm.trans hpb.1)
  have hdisj0 : Disjoint A0 (⋃ a ∈ Finset.univ.erase o, A a) := by
    refine Set.disjoint_left.2 fun p hp0 hp ↦ ?_
    simp only [Set.mem_iUnion, Finset.mem_erase, Finset.mem_univ, and_true, exists_prop] at hp
    obtain ⟨a, ha, h1, -⟩ := hp
    exact ha (h1.symm.trans hp0.1)
  have hmU : MeasurableSet (⋃ a ∈ Finset.univ.erase o, A a) :=
    Finset.measurableSet_biUnion _ fun a _ ↦ hA a
  have hm0 : MeasurableSet A0 := (hfst o).prod (hfst o)
  rw [show {p : (L × ℝ) × (L × ℝ) | ¬ ((p.1.1 = o ∧ p.2.1 = o) ∨
      (p.1.1 = p.2.1 ∧ p.1.1 ≠ o ∧ |p.1.2 - p.2.2| ≤ Δ))} =
      ({p : (L × ℝ) × (L × ℝ) | (p.1.1 = o ∧ p.2.1 = o) ∨
      (p.1.1 = p.2.1 ∧ p.1.1 ≠ o ∧ |p.1.2 - p.2.2| ≤ Δ)})ᶜ from rfl, hset,
    MeasureTheory.probReal_compl_eq_one_sub (hm0.union hmU),
    MeasureTheory.measureReal_union hdisj0 hmU (MeasureTheory.measure_ne_top _ _)
      (MeasureTheory.measure_ne_top _ _),
    MeasureTheory.measureReal_biUnion_finset hdisj (fun a _ ↦ hA a)
      (fun a _ ↦ MeasureTheory.measure_ne_top _ _)]
  have h0 : (μ.prod μ').real A0 = μ.real {r | r.1 = o} * μ'.real {r | r.1 = o} := by
    simp only [A0, MeasureTheory.measureReal_def, MeasureTheory.Measure.prod_prod,
      ENNReal.toReal_mul]
  rw [h0]
  ring

/-! ### The evaluated counts of 10.18 -/

/-- 35/32 < log(10/3) ≤ 21/16. -/
theorem log_ten_thirds_bounds : 35 / 32 < Real.log (10 / 3) ∧ Real.log (10 / 3) ≤ 21 / 16 := by
  have he := Real.exp_one_lt_d9
  have he' := Real.exp_one_gt_d9
  constructor
  · rw [Real.lt_log_iff_exp_lt (by norm_num)]
    have h1 := Real.exp_bound_div_one_sub_of_interval' (x := 3 / 32) (by norm_num) (by norm_num)
    have : Real.exp (35 / 32) = Real.exp 1 * Real.exp (3 / 32) := by
      rw [← Real.exp_add]; norm_num
    rw [this]
    have h0 : 0 < Real.exp (3 / 32) := Real.exp_pos _
    calc Real.exp 1 * Real.exp (3 / 32) < 2.7182818286 * (1 / (1 - 3 / 32)) :=
          mul_lt_mul he h1.le h0 (by norm_num)
      _ < 10 / 3 := by norm_num
  · rw [Real.log_le_iff_le_exp (by norm_num)]
    have h1 := Real.add_one_le_exp (5 / 16)
    have : Real.exp (21 / 16) = Real.exp 1 * Real.exp (5 / 16) := by
      rw [← Real.exp_add]; norm_num
    rw [this]
    calc (10 / 3 : ℝ) ≤ 2.7182818283 * (5 / 16 + 1) := by norm_num
      _ ≤ Real.exp 1 * Real.exp (5 / 16) :=
          mul_le_mul he'.le h1 (by norm_num) (Real.exp_pos _).le

/-- 3/2 < log 5 ≤ 7/4. -/
theorem log_five_bounds : 3 / 2 < Real.log 5 ∧ Real.log 5 ≤ 7 / 4 := by
  have he := Real.exp_one_lt_d9
  have he' := Real.exp_one_gt_d9
  have hpos := Real.exp_pos 1
  constructor
  · rw [Real.lt_log_iff_exp_lt (by norm_num)]
    have hsq : Real.exp (3 / 2) ^ 2 = Real.exp 1 ^ 3 := by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; norm_num
    have h3 : Real.exp 1 ^ 3 < 25 := by
      calc Real.exp 1 ^ 3 < (2.7182818286 : ℝ) ^ 3 := pow_lt_pow_left₀ he hpos.le (by norm_num)
        _ < 25 := by norm_num
    nlinarith [Real.exp_pos (3 / 2)]
  · rw [Real.log_le_iff_le_exp (by norm_num)]
    have h4 : Real.exp (7 / 4) ^ 4 = Real.exp 1 ^ 7 := by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; norm_num
    have h7 : 625 < Real.exp 1 ^ 7 := by
      calc (625 : ℝ) < (2.7182818283 : ℝ) ^ 7 := by norm_num
        _ < Real.exp 1 ^ 7 := pow_lt_pow_left₀ he' (by norm_num) (by norm_num)
    by_contra hc
    push Not at hc
    have : Real.exp (7 / 4) ^ 4 < 5 ^ 4 :=
      pow_lt_pow_left₀ hc (Real.exp_pos _).le (by norm_num)
    nlinarith

/-! ### The balanced row's directions on physical arguments (10.17 (CC9.7), 10.18 (AB1.2)) -/

/-- (CC9.7): with 0 ≤ β ≤ 1 and nonnegative drive, activity, presences and activities, the drive
and own-presence derivatives of the balanced link are nonnegative and another sender's presence
derivative is nonpositive. -/
theorem balancedLink_direction_signs {ι : Type*} [Fintype ι] (β e x : ℝ) (Cv X : ι → ℝ) (j d : ι)
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (he : 0 ≤ e) (hx : 0 ≤ x) (hC : ∀ l, 0 ≤ Cv l)
    (hX : ∀ l, 0 ≤ X l) :
    0 ≤ (1 - β) * Cv j / ((1 - β) * ∑ l, Cv l * X l + β * x) ∧
    0 ≤ ((1 - β) * e + β * x) * (((1 - β) * ∑ l, Cv l * X l + β * x) - (1 - β) * Cv j * X j) /
        ((1 - β) * ∑ l, Cv l * X l + β * x) ^ 2 ∧
    -((1 - β) * Cv j * ((1 - β) * e + β * x) * X d) /
        ((1 - β) * ∑ l, Cv l * X l + β * x) ^ 2 ≤ 0 := by
  have h1β : 0 ≤ 1 - β := by linarith
  have hS : 0 ≤ ∑ l, Cv l * X l := Finset.sum_nonneg fun l _ ↦ mul_nonneg (hC l) (hX l)
  have hSj : Cv j * X j ≤ ∑ l, Cv l * X l :=
    Finset.single_le_sum (f := fun l ↦ Cv l * X l) (fun l _ ↦ mul_nonneg (hC l) (hX l))
      (mem_univ j)
  have hF : 0 ≤ (1 - β) * e + β * x := by positivity
  refine ⟨div_nonneg (mul_nonneg h1β (hC j)) (by positivity), div_nonneg (mul_nonneg hF ?_)
    (sq_nonneg _), div_nonpos_of_nonpos_of_nonneg ?_ (sq_nonneg _)⟩
  · have := mul_le_mul_of_nonneg_left hSj h1β
    nlinarith [mul_nonneg hβ0 hx]
  · have := mul_nonneg (mul_nonneg (mul_nonneg h1β (hC j)) hF) (hX d)
    linarith

/-- (AB1.2): at an active receiver (β>0, x>0) with nonnegative presences and activities, the
balanced link cannot decrease as the receiver's drive increases, cannot decrease as its own sender's
presence increases from any nonnegative value (drive nonnegative), and cannot increase as another
sender's presence increases. -/
theorem balancedLink_monotone {ι : Type*} [Fintype ι] [DecidableEq ι] (β e x : ℝ) (Cv X : ι → ℝ)
    (j d : ι) (hdj : d ≠ j) (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hx : 0 < x) (he : 0 ≤ e)
    (hC : ∀ l, 0 ≤ Cv l) (hX : ∀ l, 0 ≤ X l) :
    Monotone (fun e' ↦ balancedLink β e' x Cv X j) ∧
    MonotoneOn (fun c ↦ balancedLink β e x (Function.update Cv j c) X j) (Ici 0) ∧
    AntitoneOn (fun c ↦ balancedLink β e x (Function.update Cv d c) X j) (Ici 0) := by
  have h1β : 0 ≤ 1 - β := by linarith
  have hβx : 0 < β * x := mul_pos hβ0 hx
  have hpart : ∀ k, Cv k * X k ≤ ∑ l, Cv l * X l := fun k ↦
    Finset.single_le_sum (f := fun l ↦ Cv l * X l) (fun l _ ↦ mul_nonneg (hC l) (hX l))
      (mem_univ k)
  have hS : 0 ≤ ∑ l, Cv l * X l := Finset.sum_nonneg fun l _ ↦ mul_nonneg (hC l) (hX l)
  have hF : 0 ≤ (1 - β) * e + β * x := by positivity
  refine ⟨fun e1 e2 h ↦ ?_, fun c1 hc1 c2 hc2 h ↦ ?_, fun c1 hc1 c2 hc2 h ↦ ?_⟩
  · have hL : 0 < (1 - β) * ∑ l, Cv l * X l + β * x := by positivity
    simp only [balancedLink]
    apply div_le_div_of_nonneg_right _ hL.le
    have := mul_le_mul_of_nonneg_left h h1β
    exact mul_le_mul_of_nonneg_left (by linarith) (hC j)
  · simp only [balancedLink, Function.update_self, update_presence_sum]
    set A := (1 - β) * (∑ l, Cv l * X l - Cv j * X j) + β * x
    have hA : 0 < A := by
      have := mul_nonneg h1β (sub_nonneg.2 (hpart j)); simp only [A]; linarith
    have hb : 0 ≤ (1 - β) * X j := mul_nonneg h1β (hX j)
    have e1 : ∀ c, (1 - β) * (∑ l, Cv l * X l + (c - Cv j) * X j) + β * x =
        A + (1 - β) * X j * c := fun c ↦ by simp only [A]; ring
    rw [e1, e1, div_le_div_iff₀ (by have := mul_nonneg hb (show (0:ℝ) ≤ c1 from hc1); linarith)
      (by have := mul_nonneg hb (show (0:ℝ) ≤ c2 from hc2); linarith)]
    nlinarith [mul_le_mul_of_nonneg_left h (mul_nonneg hF hA.le)]
  · simp only [balancedLink, Function.update_of_ne (Ne.symm hdj), update_presence_sum]
    set A := (1 - β) * (∑ l, Cv l * X l - Cv d * X d) + β * x
    have hA : 0 < A := by
      have := mul_nonneg h1β (sub_nonneg.2 (hpart d)); simp only [A]; linarith
    have hb : 0 ≤ (1 - β) * X d := mul_nonneg h1β (hX d)
    have e1 : ∀ c, (1 - β) * (∑ l, Cv l * X l + (c - Cv d) * X d) + β * x =
        A + (1 - β) * X d * c := fun c ↦ by simp only [A]; ring
    rw [e1, e1]
    apply div_le_div_of_nonneg_left (mul_nonneg (hC j) hF)
    · have := mul_nonneg hb (show (0:ℝ) ≤ c1 from hc1); linarith
    · have := mul_le_mul_of_nonneg_left h hb; linarith

/-! ### The retained member's share along the shedding history (10.15 (CC6.3)–(CC6.4)) -/

/-- (CC6.3)–(CC6.4): along the shedding history the A probe's useful share
w₊(d)h/(K+{2w₊(d)+w₀e^{−λ_pd}}h), with w₊(d)=w_∞+(w₀−w_∞)e^{−λ₊d}, strictly increases in d ≥ 0
when 0<w₀<w_∞, λ₊>0, λ_p ≥ 0 and h,K>0. -/
theorem shedding_share_strictMono {lp lplus w0 winf h K : ℝ} (hlp : 0 ≤ lp) (hl : 0 < lplus)
    (hw0 : 0 < w0) (hw : w0 < winf) (hh : 0 < h) (hK : 0 < K) :
    StrictMonoOn (fun d ↦ (winf + (w0 - winf) * Real.exp (-(lplus * d))) * h /
      (K + (2 * (winf + (w0 - winf) * Real.exp (-(lplus * d))) +
        w0 * Real.exp (-(lp * d))) * h)) (Ici 0) := by
  intro d1 hd1 d2 hd2 h12
  simp only [Set.mem_Ici] at hd1 hd2
  have he1 := Real.exp_pos (-(lplus * d1))
  have he2 := Real.exp_pos (-(lplus * d2))
  have hle1 : Real.exp (-(lplus * d1)) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
  have hlt : Real.exp (-(lplus * d2)) < Real.exp (-(lplus * d1)) :=
    Real.exp_lt_exp.2 (by nlinarith)
  have hc : Real.exp (-(lp * d2)) ≤ Real.exp (-(lp * d1)) := Real.exp_le_exp.2 (by nlinarith)
  set w1 := winf + (w0 - winf) * Real.exp (-(lplus * d1))
  set w2 := winf + (w0 - winf) * Real.exp (-(lplus * d2))
  set c1 := w0 * Real.exp (-(lp * d1))
  set c2 := w0 * Real.exp (-(lp * d2))
  have hw12 : w1 < w2 := by simp only [w1, w2]; nlinarith
  have hw1 : 0 ≤ w1 := by simp only [w1]; nlinarith
  have hc0 : 0 ≤ c2 := mul_nonneg hw0.le (Real.exp_pos _).le
  have hc12 : c2 ≤ c1 := mul_le_mul_of_nonneg_left hc hw0.le
  have hD1 : 0 < K + (2 * w1 + c1) * h := by nlinarith
  have hD2 : 0 < K + (2 * w2 + c2) * h := by nlinarith
  change w1 * h / (K + (2 * w1 + c1) * h) < w2 * h / (K + (2 * w2 + c2) * h)
  rw [div_lt_div_iff₀ hD1 hD2]
  have hwc : w1 * c2 ≤ w2 * c1 := mul_le_mul hw12.le hc12 hc0 (hw1.trans hw12.le)
  have key : w2 * h * (K + (2 * w1 + c1) * h) - w1 * h * (K + (2 * w2 + c2) * h) =
      h * (K * (w2 - w1) + h * (w2 * c1 - w1 * c2)) := by ring
  have : 0 < h * (K * (w2 - w1) + h * (w2 * c1 - w1 * c2)) := by
    apply mul_pos hh
    have := mul_pos hK (sub_pos.2 hw12)
    have := mul_nonneg hh.le (sub_nonneg.2 hwc)
    linarith
  linarith

/-! ### The definition across an allowed context family (10.12 (CC3.4)) -/

/-- (CC3.4) across a nonempty context family: the all-present margins have a nonnegative infimum and
every forbidden view is rejected in every context exactly when, in every context, 0 ≤ 𝓜_all<𝓑_j for
every required feature. -/
theorem context_family_iff {κ ι : Type*} [Nonempty κ] (Mall : κ → ℝ) (B : κ → ι → ℝ) :
    ((BddBelow (range Mall) ∧ 0 ≤ ⨅ c, Mall c) ∧
      ∀ c (S : Finset ι), S.Nonempty → Mall c - ∑ j ∈ S, B c j < 0) ↔
    ∀ c, 0 ≤ Mall c ∧ ∀ j, Mall c < B c j := by
  have hinf : (BddBelow (range Mall) ∧ 0 ≤ ⨅ c, Mall c) ↔ ∀ c, 0 ≤ Mall c := by
    constructor
    · rintro ⟨hb, h⟩ c; exact h.trans (ciInf_le hb c)
    · intro h; exact ⟨⟨0, by rintro _ ⟨c, rfl⟩; exact h c⟩, le_ciInf h⟩
  rw [hinf]
  constructor
  · rintro ⟨h0, hS⟩ c
    exact (definition_iff (B c) (Mall c)).1 ⟨h0 c, hS c⟩
  · intro h
    exact ⟨fun c ↦ (h c).1, fun c ↦ ((definition_iff (B c) (Mall c)).2 (h c)).2⟩

/-- (CC3.4): a strictly negative supremum of the forbidden margins is exactly a uniform negative
bound on them (the robust version). -/
theorem robust_sup_iff {υ : Type*} [Nonempty υ] (F : υ → ℝ) :
    (BddAbove (range F) ∧ ⨆ i, F i < 0) ↔ ∃ b < 0, ∀ i, F i ≤ b :=
  ⟨fun ⟨hb, h⟩ ↦ ⟨_, h, fun i ↦ le_ciSup hb i⟩, fun ⟨b, hb, h⟩ ↦
    ⟨⟨b, by rintro _ ⟨i, rfl⟩; exact h i⟩, (ciSup_le h).trans_lt hb⟩⟩

/-- (CC3.4): on a finite nonempty battery the supremum of the margins is negative exactly when every
margin is, and their infimum nonnegative exactly when every margin is. -/
theorem finite_battery {υ : Type*} [Finite υ] [Nonempty υ] (F : υ → ℝ) :
    (⨆ i, F i < 0 ↔ ∀ i, F i < 0) ∧ (0 ≤ ⨅ i, F i ↔ ∀ i, 0 ≤ F i) := by
  constructor
  · have hb : BddAbove (range F) := (Set.finite_range F).bddAbove
    obtain ⟨i0, hi0⟩ := exists_eq_ciSup_of_finite (f := F)
    exact ⟨fun h i ↦ (le_ciSup hb i).trans_lt h, fun h ↦ hi0 ▸ h i0⟩
  · have hb : BddBelow (range F) := (Set.finite_range F).bddBelow
    obtain ⟨i0, hi0⟩ := exists_eq_ciInf_of_finite (f := F)
    exact ⟨fun h i ↦ h.trans (ciInf_le hb i), fun h ↦ hi0 ▸ h i0⟩

/-! ### Paired records (10.14 (CC5.1)) -/

/-- (CC5.1): two records (label, time), o standing for no arrival, differ when their labels differ
(missing versus present included) or the same real label arrives more than Δ apart; two missing
records agree. -/
def recordsDiffer {L : Type*} (o : L) (Δ : ℝ) (r r' : L × ℝ) : Prop :=
  ¬ ((r.1 = o ∧ r'.1 = o) ∨ (r.1 = r'.1 ∧ r.1 ≠ o ∧ |r.2 - r'.2| ≤ Δ))

/-- (CC5.1): a record agrees with itself at a nonnegative tolerance, so two probes whose laws are
the same point mass have disagreement zero. -/
theorem dirac_records_agree {L : Type*} [MeasurableSpace L] [MeasurableSingletonClass L] (o : L)
    {Δ : ℝ} (hΔ : 0 ≤ Δ) (r : L × ℝ) :
    ((MeasureTheory.Measure.dirac r).prod (MeasureTheory.Measure.dirac r)).real
      {p : (L × ℝ) × (L × ℝ) | recordsDiffer o Δ p.1 p.2} = 0 := by
  rw [MeasureTheory.Measure.dirac_prod_dirac, MeasureTheory.measureReal_def,
    MeasureTheory.Measure.dirac_apply]
  have : (r, r) ∉ {p : (L × ℝ) × (L × ℝ) | recordsDiffer o Δ p.1 p.2} := by
    intro h
    apply h
    by_cases ho : r.1 = o
    · exact Or.inl ⟨ho, ho⟩
    · exact Or.inr ⟨rfl, ho, by simp [hΔ]⟩
  simp [Set.indicator_of_notMem this]

/-- (CC5.1), the time brackets: with a real label a (a ≠ o), labels a ≠ b or brackets separated by
more than Δ give records that differ for every pair of times in them; one label whose largest
bracket separation is at most Δ gives records that agree; a missing record differs from a present
one, and two missing records agree. -/
theorem bracket_records {L : Type*} (o : L) (Δ : ℝ) {a b : L} (ha : a ≠ o) (hb : b ≠ o)
    (tm tp sm sp : ℝ) :
    ((a ≠ b ∨ Δ < tm - sp ∨ Δ < sm - tp) →
      ∀ t ∈ Icc tm tp, ∀ s ∈ Icc sm sp, recordsDiffer o Δ (a, t) (b, s)) ∧
    ((a = b ∧ tp - sm ≤ Δ ∧ sp - tm ≤ Δ) →
      ∀ t ∈ Icc tm tp, ∀ s ∈ Icc sm sp, ¬ recordsDiffer o Δ (a, t) (b, s)) ∧
    (∀ s, recordsDiffer o Δ (o, 0) (b, s) ∧ recordsDiffer o Δ (b, s) (o, 0)) ∧
    ¬ recordsDiffer o Δ (o, 0) (o, 0) := by
  refine ⟨fun h t ht s hs ↦ ?_, fun ⟨hab, h1, h2⟩ t ht s hs ↦ ?_, fun s ↦ ⟨?_, ?_⟩, ?_⟩
  · rintro (⟨h1, -⟩ | ⟨h1, -, h3⟩)
    · exact ha h1
    · dsimp only at h1 h3
      rcases h with h | h | h
      · exact h h1
      · have := (abs_le.mp h3).2; linarith [ht.1, hs.2]
      · have := (abs_le.mp h3).1; linarith [ht.2, hs.1]
  · intro hd
    apply hd
    exact Or.inr ⟨hab, ha, abs_le.mpr ⟨by linarith [ht.1, hs.2], by linarith [ht.2, hs.1]⟩⟩
  · rintro (⟨-, h⟩ | ⟨h, -⟩)
    · exact hb h
    · exact hb h.symm
  · rintro (⟨h, -⟩ | ⟨h, -⟩)
    · exact hb h
    · exact hb h
  · intro h; exact h (Or.inl ⟨rfl, rfl⟩)

/-- (CC5.1), the continuing noisy learner: two independent probes (the product of their laws), each
with a measurable event of chance at least 1−ε; if every pair of draws from the two events has
records that differ, the disagreement is at least 1−2ε; if every such pair agrees, it is at most
2ε. -/
theorem protected_pair {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    (μ₁ : MeasureTheory.Measure Ω₁) (μ₂ : MeasureTheory.Measure Ω₂)
    [MeasureTheory.IsProbabilityMeasure μ₁] [MeasureTheory.IsProbabilityMeasure μ₂]
    {G₁ : Set Ω₁} {G₂ : Set Ω₂} (h₁ : MeasurableSet G₁) (h₂ : MeasurableSet G₂) {ε : ℝ}
    (hε₁ : 1 - ε ≤ μ₁.real G₁) (hε₂ : 1 - ε ≤ μ₂.real G₂) (D : Set (Ω₁ × Ω₂)) :
    (G₁ ×ˢ G₂ ⊆ D → 1 - 2 * ε ≤ (μ₁.prod μ₂).real D) ∧
    (D ⊆ (G₁ ×ˢ G₂)ᶜ → (μ₁.prod μ₂).real D ≤ 2 * ε) := by
  have hprod : (μ₁.prod μ₂).real (G₁ ×ˢ G₂) = μ₁.real G₁ * μ₂.real G₂ :=
    MeasureTheory.measureReal_prod_prod _ _
  have hle₁ : μ₁.real G₁ ≤ 1 := MeasureTheory.measureReal_le_one
  have hle₂ : μ₂.real G₂ ≤ 1 := MeasureTheory.measureReal_le_one
  have hpp : 1 - 2 * ε ≤ μ₁.real G₁ * μ₂.real G₂ := by nlinarith
  refine ⟨fun h ↦ hpp.trans (hprod ▸ MeasureTheory.measureReal_mono h), fun h ↦ ?_⟩
  calc (μ₁.prod μ₂).real D ≤ (μ₁.prod μ₂).real (G₁ ×ˢ G₂)ᶜ := MeasureTheory.measureReal_mono h
    _ = 1 - μ₁.real G₁ * μ₂.real G₂ := by
        rw [MeasureTheory.probReal_compl_eq_one_sub (h₁.prod h₂), hprod]
    _ ≤ 2 * ε := by linarith

open MeasureTheory in
/-- (CC5.1), the continuing noisy learner, with each probe's records protected on its event up to a
null set: two independent probes (the product of their laws), each with a measurable event of chance
at least 1−ε on almost every draw of which its record lies in R (respectively R′). If every record
of R differs from every record of R′ the disagreement is at least 1−2ε; if every such pair agrees it
is at most 2ε. -/
theorem protected_pair_ae {Ω₁ Ω₂ L : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    (μ₁ : Measure Ω₁) (μ₂ : Measure Ω₂) [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    {G₁ : Set Ω₁} {G₂ : Set Ω₂} (h₁ : MeasurableSet G₁) (h₂ : MeasurableSet G₂) {ε : ℝ}
    (hε₁ : 1 - ε ≤ μ₁.real G₁) (hε₂ : 1 - ε ≤ μ₂.real G₂) (r₁ : Ω₁ → L) (r₂ : Ω₂ → L)
    (R R' : Set L) (hR : ∀ᵐ z ∂μ₁, z ∈ G₁ → r₁ z ∈ R) (hR' : ∀ᵐ z ∂μ₂, z ∈ G₂ → r₂ z ∈ R')
    (D : L → L → Prop) :
    ((∀ r ∈ R, ∀ r' ∈ R', D r r') → 1 - 2 * ε ≤ (μ₁.prod μ₂).real {p | D (r₁ p.1) (r₂ p.2)}) ∧
    ((∀ r ∈ R, ∀ r' ∈ R', ¬ D r r') → (μ₁.prod μ₂).real {p | D (r₁ p.1) (r₂ p.2)} ≤ 2 * ε) := by
  set B₁ := toMeasurable μ₁ {z | ¬ (z ∈ G₁ → r₁ z ∈ R)} with hB₁def
  set B₂ := toMeasurable μ₂ {z | ¬ (z ∈ G₂ → r₂ z ∈ R')} with hB₂def
  have hB₁ : μ₁.real B₁ = 0 := by
    rw [measureReal_def, hB₁def, measure_toMeasurable, ae_iff.mp hR, ENNReal.toReal_zero]
  have hB₂ : μ₂.real B₂ = 0 := by
    rw [measureReal_def, hB₂def, measure_toMeasurable, ae_iff.mp hR', ENNReal.toReal_zero]
  have hμ₁ : 1 - ε ≤ μ₁.real (G₁ \ B₁) := by
    have : μ₁.real G₁ ≤ μ₁.real (G₁ \ B₁) + μ₁.real B₁ :=
      (measureReal_mono fun z hz ↦ by
        by_cases h : z ∈ B₁
        · exact Or.inr h
        · exact Or.inl ⟨hz, h⟩).trans (measureReal_union_le _ _)
    linarith
  have hμ₂ : 1 - ε ≤ μ₂.real (G₂ \ B₂) := by
    have : μ₂.real G₂ ≤ μ₂.real (G₂ \ B₂) + μ₂.real B₂ :=
      (measureReal_mono fun z hz ↦ by
        by_cases h : z ∈ B₂
        · exact Or.inr h
        · exact Or.inl ⟨hz, h⟩).trans (measureReal_union_le _ _)
    linarith
  have hin₁ : ∀ z ∈ G₁ \ B₁, r₁ z ∈ R := fun z hz ↦ by
    by_contra h
    exact hz.2 (subset_toMeasurable μ₁ _ fun h' ↦ h (h' hz.1))
  have hin₂ : ∀ z ∈ G₂ \ B₂, r₂ z ∈ R' := fun z hz ↦ by
    by_contra h
    exact hz.2 (subset_toMeasurable μ₂ _ fun h' ↦ h (h' hz.1))
  obtain ⟨hA, hB⟩ := protected_pair μ₁ μ₂ (h₁.diff (measurableSet_toMeasurable _ _))
    (h₂.diff (measurableSet_toMeasurable _ _)) hμ₁ hμ₂ {p | D (r₁ p.1) (r₂ p.2)}
  exact ⟨fun hd ↦ hA fun p ⟨hz, hz'⟩ ↦ hd _ (hin₁ _ hz) _ (hin₂ _ hz'),
    fun ha ↦ hB fun p hp ⟨hz, hz'⟩ ↦ ha _ (hin₁ _ hz) _ (hin₂ _ hz') hp⟩

end
end MindFormal
