import MindFormal.Equations.Basic
set_option linter.style.header false
set_option linter.style.whitespace false

/-!
Chapter 7's (Concepts) target algebra: I's complete target read against the rest of the pool
(10.10 (CC1.1)), the awareness margin, the held-state derivatives and finite increments
((CC1.2)–(CC1.3)), the help and harm differences ((CC1.10)), the share comparisons of 10.11 to
10.13 ((CC2.1), (CC3.1)–(CC3.3), (CC4.2)) and the cleared read of 10.17 and 10.18 ((CC9.1),
(CC9.4), (AB1.1), (AB1.3)). Nothing here is tagged.
-/

namespace MindFormal
noncomputable section
open Set Finset
open scoped BigOperators

variable {C : Type*} [Fintype C]

/-- The rest of the pool seen by content i: the floor and every other transformed input. -/
def restLoad [DecidableEq C] (σ : ℝ) (J : C → ℝ) (i : C) : ℝ := σ + ∑ j ∈ univ.erase i, J j

theorem pool_eq_self_add_rest [DecidableEq C] (σ : ℝ) (J : C → ℝ) (i : C) :
    pool σ J = J i + restLoad σ J i := by
  simp only [pool, restLoad]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  ring

/-- (CC1.1): the target is the share of the concept's own transformed input in its own input plus
the rest of the pool, less g, clipped at zero. -/
theorem target_eq_rest [DecidableEq C] (σ g : ℝ) (J : C → ℝ) (i : C) :
    normalizedTarget σ g J i = max (J i / (J i + restLoad σ J i) - g) 0 := by
  rw [normalizedTarget, pool_eq_self_add_rest]

/-- (CC1.1): for α>0 the target exceeds α exactly when the margin 𝒥_i−(g+α)𝒫 is positive, and
reaches α exactly when the margin is nonnegative. -/
theorem target_margin_iff {σ g α : ℝ} (J : C → ℝ) (i : C) (hP : 0 < pool σ J) (hα : 0 < α) :
    (α < normalizedTarget σ g J i ↔ 0 < J i - (g + α) * pool σ J) ∧
    (α ≤ normalizedTarget σ g J i ↔ 0 ≤ J i - (g + α) * pool σ J) := by
  have key : ∀ c : ℝ, 0 < c → (c < max (J i / pool σ J - g) 0 ↔ c < J i / pool σ J - g) :=
    fun c hc ↦ ⟨fun h ↦ by
      rcases le_total (J i / pool σ J - g) 0 with h0 | h0
      · rw [max_eq_right h0] at h; linarith
      · rwa [max_eq_left h0] at h, fun h ↦ lt_max_of_lt_left h⟩
  have key' : ∀ c : ℝ, 0 < c → (c ≤ max (J i / pool σ J - g) 0 ↔ c ≤ J i / pool σ J - g) :=
    fun c hc ↦ ⟨fun h ↦ by
      rcases le_total (J i / pool σ J - g) 0 with h0 | h0
      · rw [max_eq_right h0] at h; linarith
      · rwa [max_eq_left h0] at h, fun h ↦ le_max_of_le_left h⟩
  rw [normalizedTarget, key α hα, key' α hα]
  constructor
  · rw [lt_sub_iff_add_lt, lt_div_iff₀ hP]; constructor <;> intro h <;> linarith
  · rw [le_sub_iff_add_le, le_div_iff₀ hP]; constructor <;> intro h <;> linarith

/-- (CC1.1): with a positive floor and nonnegative transformed inputs every share is below one, so
g+α ≥ 1 with α>0 leaves every target strictly below α. -/
theorem target_lt_of_required {σ g α : ℝ} (J : C → ℝ) (i : C) (hσ : 0 < σ) (hJ : ∀ j, 0 ≤ J j)
    (hα : 0 < α) (hreq : 1 ≤ g + α) : normalizedTarget σ g J i < α := by
  have hP := pool_pos σ J hσ hJ
  have hle : J i ≤ ∑ j, J j := Finset.single_le_sum (fun j _ ↦ hJ j) (Finset.mem_univ i)
  have hs : J i / pool σ J < 1 := (div_lt_one hP).2 (by simp only [pool]; linarith)
  exact max_lt (by linarith) hα

/-- (CC1.2): the held-state derivative of the margin 𝒥_i−ϑ(σ+Σ_d𝒥_d) and of the share 𝒥_i/𝒫 when
every transformed input moves with one feature coordinate. -/
theorem margin_share_hasDerivAt {ι : Type*} [Fintype ι] (Jf : ι → ℝ → ℝ) (D : ι → ℝ) (i : ι)
    (σ ϑ x : ℝ) (h : ∀ d, HasDerivAt (Jf d) (D d) x) (hP : σ + ∑ d, Jf d x ≠ 0) :
    HasDerivAt (fun y ↦ Jf i y - ϑ * (σ + ∑ d, Jf d y)) (D i - ϑ * ∑ d, D d) x ∧
    HasDerivAt (fun y ↦ Jf i y / (σ + ∑ d, Jf d y))
      (((σ + ∑ d, Jf d x) * D i - Jf i x * ∑ d, D d) / (σ + ∑ d, Jf d x) ^ 2) x := by
  have hsum : HasDerivAt (fun y ↦ ∑ d, Jf d y) (∑ d, D d) x := by
    have := HasDerivAt.fun_sum (u := Finset.univ) (fun d _ ↦ h d)
    simpa using this
  have hpool : HasDerivAt (fun y ↦ σ + ∑ d, Jf d y) (∑ d, D d) x := by
    simpa using hsum.const_add σ
  refine ⟨by simpa [mul_comm] using (h i).fun_sub (hpool.const_mul ϑ), ?_⟩
  have := (h i).div hpool hP
  convert this using 1
  ring

/-- (CC1.2), the feature form: each transformed input ψ(c_d+W_dj·y) with ψ differentiable at the
held input gives the margin derivative ψ'(ℐ_i)W_ij−ϑ𝓛_j, 𝓛_j=Σ_dψ'(ℐ_d)W_dj. -/
theorem feature_margin_hasDerivAt {ι : Type*} [Fintype ι] (ψ : ℝ → ℝ) (ψ' : ι → ℝ) (c W : ι → ℝ)
    (i : ι) (σ ϑ x : ℝ) (hψ : ∀ d, HasDerivAt ψ (ψ' d) (c d + W d * x)) :
    HasDerivAt (fun y ↦ ψ (c i + W i * y) - ϑ * (σ + ∑ d, ψ (c d + W d * y)))
      (ψ' i * W i - ϑ * ∑ d, ψ' d * W d) x := by
  have h : ∀ d, HasDerivAt (fun y ↦ ψ (c d + W d * y)) (ψ' d * W d) x := fun d ↦ by
    have hl : HasDerivAt (fun y ↦ c d + W d * y) (W d) x := by
      simpa using ((hasDerivAt_id x).const_mul (W d)).const_add (c d)
    exact (hψ d).comp x hl
  have hsum : HasDerivAt (fun y ↦ ∑ d, ψ (c d + W d * y)) (∑ d, ψ' d * W d) x := by
    simpa using HasDerivAt.fun_sum (u := Finset.univ) (fun d _ ↦ h d)
  simpa [mul_comm] using (h i).fun_sub ((hsum.const_add σ).const_mul ϑ)

/-- (CC1.3): the complete finite increments of the margin and the share. -/
theorem margin_share_increment (J P ΔJ ΔP ϑ : ℝ) (hP : P ≠ 0) (hP' : P + ΔP ≠ 0) :
    ((J + ΔJ) - ϑ * (P + ΔP)) - (J - ϑ * P) = ΔJ - ϑ * ΔP ∧
    (J + ΔJ) / (P + ΔP) - J / P = (P * ΔJ - J * ΔP) / (P * (P + ΔP)) := by
  refine ⟨by ring, ?_⟩
  field_simp
  ring

/-- (CC1.10): on positive branches the second concept's target changes by
(ℋΔ𝒥−𝒥Δℋ)/((𝒥+ℋ)(𝒥+ℋ+Δ𝒥+Δℋ)); holding its numerator fixed and adding load ΔH lowers its share by
𝒥Δℋ/(𝒫(𝒫+Δℋ)). -/
theorem help_harm_difference (J H ΔJ ΔH g : ℝ) (h0 : J + H ≠ 0) (h1 : J + H + ΔJ + ΔH ≠ 0) :
    ((J + ΔJ) / (J + H + ΔJ + ΔH) - g) - (J / (J + H) - g) =
      (H * ΔJ - J * ΔH) / ((J + H) * (J + H + ΔJ + ΔH)) := by
  field_simp
  ring

theorem load_suppression (J P ΔH : ℝ) (hP : P ≠ 0) (hP' : P + ΔH ≠ 0) :
    J / P - J / (P + ΔH) = J * ΔH / (P * (P + ΔH)) := by
  field_simp
  ring

/-- (CC1.10)–(CC2.1): the within-concept gain ℋΔ𝒥/(𝒫(𝒫+Δ𝒥)) when only the concept's own input rises
by Δ𝒥 (its pool rising with it). -/
theorem own_gain (J H ΔJ : ℝ) (hP : J + H ≠ 0) (hP' : J + H + ΔJ ≠ 0) :
    (J + ΔJ) / (J + H + ΔJ) - J / (J + H) = H * ΔJ / ((J + H) * (J + H + ΔJ)) := by
  field_simp
  ring

/-- (CC9.4), (AB1.3): before clipping, a change of share has the sign of 𝒫⁰Δ𝒥−𝒥⁰Δ𝒫. -/
theorem share_change_sign {J0 J1 P0 P1 : ℝ} (hP0 : 0 < P0) (hP1 : 0 < P1) :
    (0 < J1 / P1 - J0 / P0 ↔ 0 < P0 * (J1 - J0) - J0 * (P1 - P0)) ∧
    (J1 / P1 - J0 / P0 < 0 ↔ P0 * (J1 - J0) - J0 * (P1 - P0) < 0) ∧
    (J1 / P1 - J0 / P0 = 0 ↔ P0 * (J1 - J0) - J0 * (P1 - P0) = 0) := by
  have h : J1 / P1 - J0 / P0 = (P0 * (J1 - J0) - J0 * (P1 - P0)) / (P0 * P1) := by
    field_simp
    ring
  have hq := mul_pos hP0 hP1
  rw [h]
  exact ⟨div_pos_iff_of_pos_right hq, ⟨fun h1 ↦ by
    by_contra h2; push Not at h2; exact absurd h1 (not_lt.2 (div_nonneg h2 hq.le)),
    fun h1 ↦ div_neg_of_neg_of_pos h1 hq⟩, div_eq_zero_iff.trans (or_iff_left hq.ne')⟩

/-- (CC3.1), (CC4.2): on positive branches one target exceeds another exactly when 𝒥₁ℋ₂>𝒥₂ℋ₁. -/
theorem share_lt_iff {J1 H1 J2 H2 : ℝ} (h1 : 0 < J1 + H1) (h2 : 0 < J2 + H2) :
    J2 / (J2 + H2) < J1 / (J1 + H1) ↔ J2 * H1 < J1 * H2 := by
  rw [div_lt_div_iff₀ h2 h1]
  constructor <;> intro h <;> nlinarith

/-- The clip [·−g]₊ is monotone, and strict where its larger argument is above g. -/
theorem clip_lt_clip_iff {a b g : ℝ} (hb : g < b) : max (a - g) 0 < max (b - g) 0 ↔ a < b := by
  rw [max_eq_left (by linarith : (0:ℝ) ≤ b - g)]
  constructor
  · intro h; by_contra hc; push Not at hc
    have : b - g ≤ max (a - g) 0 := le_max_of_le_left (by linarith)
    linarith
  · intro h; exact max_lt (by linarith) (by linarith)

end
end MindFormal
