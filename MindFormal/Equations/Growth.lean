import MindFormal.Equations.Basic
set_option linter.style.header false

namespace MindFormal
noncomputable section

/-- 04.24's larger real eigenvalue; the names are the printed loss and
cross-derivative bounds, not the equations' reserved action or trace symbols. -/
def growthRate (μ₁ μ₂ γ₁ γ₂ : ℝ) : ℝ :=
  (-(μ₁ + μ₂) + Real.sqrt ((μ₁ - μ₂) ^ 2 + 4 * γ₁ * γ₂)) / 2

/-- 04.24: for positive losses and positive cross-feed, the displayed growth
rate is positive exactly when cross-feed product exceeds loss product. This is
the homogeneous reference matrix test, not a claim of global mind growth. -/
theorem growthRate_pos_iff {μ₁ μ₂ γ₁ γ₂ : ℝ}
    (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂) (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂) :
    0 < growthRate μ₁ μ₂ γ₁ γ₂ ↔ μ₁ * μ₂ < γ₁ * γ₂ := by
  have hd : 0 ≤ (μ₁ - μ₂) ^ 2 + 4 * γ₁ * γ₂ := by positivity
  have hsq := Real.sq_sqrt hd
  have hroot := Real.sqrt_nonneg ((μ₁ - μ₂) ^ 2 + 4 * γ₁ * γ₂)
  dsimp [growthRate]
  constructor <;> intro h
  · nlinarith
  · have hlt : μ₁ + μ₂ < Real.sqrt ((μ₁ - μ₂) ^ 2 + 4 * γ₁ * γ₂) := by
      nlinarith
    linarith

/-- 04.24: the growth rate satisfies the characteristic equation when
cross-feed is positive. No eigenvalue identity is taken as a hypothesis. -/
theorem growthRate_characteristic {μ₁ μ₂ γ₁ γ₂ : ℝ}
    (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂) :
    (μ₁ + growthRate μ₁ μ₂ γ₁ γ₂) * (μ₂ + growthRate μ₁ μ₂ γ₁ γ₂) = γ₁ * γ₂ := by
  have hd : 0 ≤ (μ₁ - μ₂) ^ 2 + 4 * γ₁ * γ₂ := by positivity
  have hsq := Real.sq_sqrt hd
  dsimp [growthRate]
  nlinarith

/-- 04.24's first coordinate of the positive eigenvector; the second is one. -/
def growthDirection (μ₁ μ₂ γ₁ γ₂ : ℝ) : ℝ :=
  γ₁ / (μ₁ + growthRate μ₁ μ₂ γ₁ γ₂)

/-- 04.24: in the supercritical positive-coefficient case, the printed
direction has a positive first coordinate and is an eigenvector of the full
two-coordinate comparison matrix. Both loss terms remain in that matrix. -/
theorem growthDirection_eigen {μ₁ μ₂ γ₁ γ₂ : ℝ}
    (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂) (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂)
    (hfeed : μ₁ * μ₂ < γ₁ * γ₂) :
    0 < growthDirection μ₁ μ₂ γ₁ γ₂ ∧
    -μ₁ * growthDirection μ₁ μ₂ γ₁ γ₂ + γ₁ =
      growthRate μ₁ μ₂ γ₁ γ₂ * growthDirection μ₁ μ₂ γ₁ γ₂ ∧
    γ₂ * growthDirection μ₁ μ₂ γ₁ γ₂ - μ₂ = growthRate μ₁ μ₂ γ₁ γ₂ := by
  have hrate := (growthRate_pos_iff hμ₁ hμ₂ hγ₁ hγ₂).2 hfeed
  have hden : 0 < μ₁ + growthRate μ₁ μ₂ γ₁ γ₂ := by linarith
  have hchar := growthRate_characteristic (μ₁ := μ₁) (μ₂ := μ₂) hγ₁ hγ₂
  dsimp [growthDirection]
  refine ⟨div_pos hγ₁ hden, ?_, ?_⟩
  · field_simp
    ring
  · apply (mul_left_cancel₀ (ne_of_gt hden))
    field_simp
    nlinarith

/-- The homogeneous positive mode's link displacement. -/
def growthU (μ₁ μ₂ γ₁ γ₂ χ t : ℝ) : ℝ := χ * Real.exp (growthRate μ₁ μ₂ γ₁ γ₂ * t)

/-- The homogeneous positive mode's activity displacement. -/
def growthX (μ₁ μ₂ γ₁ γ₂ χ t : ℝ) : ℝ :=
  growthU μ₁ μ₂ γ₁ γ₂ χ t * growthDirection μ₁ μ₂ γ₁ γ₂

/-- 04.24.
With positive loss and cross-feed coefficients and a cross-feed product exceeding the loss
product, the displayed exponential curves satisfy both homogeneous reference equations at any
real time, for any real starting multiplier χ. These identities are only the homogeneous
reference part of 04.24. -/
theorem growthMode_solves {μ₁ μ₂ γ₁ γ₂ : ℝ}
    (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂) (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂)
    (hfeed : μ₁ * μ₂ < γ₁ * γ₂) (χ t : ℝ) :
    HasDerivAt (growthX μ₁ μ₂ γ₁ γ₂ χ)
      (-μ₁ * growthX μ₁ μ₂ γ₁ γ₂ χ t + γ₁ * growthU μ₁ μ₂ γ₁ γ₂ χ t) t ∧
    HasDerivAt (growthU μ₁ μ₂ γ₁ γ₂ χ)
      (γ₂ * growthX μ₁ μ₂ γ₁ γ₂ χ t - μ₂ * growthU μ₁ μ₂ γ₁ γ₂ χ t) t := by
  obtain ⟨_, he₁, he₂⟩ := growthDirection_eigen hμ₁ hμ₂ hγ₁ hγ₂ hfeed
  have hu := (((hasDerivAt_id t).const_mul (growthRate μ₁ μ₂ γ₁ γ₂)).exp).const_mul χ
  constructor
  · convert hu.mul_const (growthDirection μ₁ μ₂ γ₁ γ₂) using 1
    · rfl
    · dsimp [growthX, growthU]
      nlinarith [congrArg (fun z ↦ χ * Real.exp (growthRate μ₁ μ₂ γ₁ γ₂ * t) * z) he₁]
  · convert hu using 1
    · rfl
    · dsimp [growthX, growthU]
      nlinarith [congrArg (fun z ↦ χ * Real.exp (growthRate μ₁ μ₂ γ₁ γ₂ * t) * z) he₂]

/-- 04.24.
If two curves are differentiable on [0,H] with H ≥ 0, their derivatives are at least their
positive-rate pulls toward one another, and both start at or above χ, then the first curve is
at or above χ at H. This is the comparison helper used in 04.24. -/
theorem coupled_minimum {F G F' G' : ℝ → ℝ} {k₁ k₂ χ H : ℝ}
    (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (hH : 0 ≤ H)
    (hF : ∀ t ∈ Set.Icc 0 H, HasDerivAt F (F' t) t)
    (hG : ∀ t ∈ Set.Icc 0 H, HasDerivAt G (G' t) t)
    (hdF : ∀ t ∈ Set.Icc 0 H, k₁ * (G t - F t) ≤ F' t)
    (hdG : ∀ t ∈ Set.Icc 0 H, k₂ * (F t - G t) ≤ G' t)
    (hF₀ : χ ≤ F 0) (hG₀ : χ ≤ G 0) : χ ≤ F H := by
  let E := fun t : ℝ ↦ Real.exp (-(k₁ + k₂) * (H - t))
  let w₁ := fun t ↦ k₂ + k₁ * E t
  let w₂ := fun t ↦ k₁ * (1 - E t)
  let S := fun t ↦ w₁ t * F t + w₂ t * G t
  let S' := fun t ↦ w₁ t * F' t + w₂ t * G' t +
    k₁ * (k₁ + k₂) * E t * (F t - G t)
  have hE : ∀ t, HasDerivAt E ((k₁ + k₂) * E t) t := by
    intro t
    convert ((((hasDerivAt_const t H).sub (hasDerivAt_id t)).const_mul
      (-(k₁ + k₂))).exp) using 1
    · rfl
    · dsimp [E]
      ring
  have hw : ∀ t ∈ Set.Icc 0 H, 0 ≤ w₁ t ∧ 0 ≤ w₂ t := by
    intro t ht
    have he0 : 0 ≤ E t := (Real.exp_pos _).le
    have he1 : E t ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [ht.2])
    dsimp [w₁, w₂]
    constructor <;> nlinarith
  have hS : ∀ t ∈ Set.Icc 0 H, HasDerivAt S (S' t) t := by
    intro t ht
    have hw₁ := ((hE t).const_mul k₁).const_add k₂
    have hw₂ := ((hasDerivAt_const t 1).sub (hE t)).const_mul k₁
    convert (hw₁.mul (hF t ht)).add (hw₂.mul (hG t ht)) using 1
    dsimp [S', w₁, w₂]
    ring
  have hSpos : ∀ t ∈ Set.Icc 0 H, 0 ≤ S' t := by
    intro t ht
    have h₁ := mul_nonneg (hw t ht).1 (sub_nonneg.mpr (hdF t ht))
    have h₂ := mul_nonneg (hw t ht).2 (sub_nonneg.mpr (hdG t ht))
    have hid : S' t = w₁ t * (F' t - k₁ * (G t - F t)) +
        w₂ t * (G' t - k₂ * (F t - G t)) := by dsimp [S', w₁, w₂]; ring
    rw [hid]
    exact add_nonneg h₁ h₂
  have hmono : MonotoneOn S (Set.Icc 0 H) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 H)
      (fun t ht ↦ (hS t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hS t (interior_subset ht)).hasDerivWithinAt)
      (fun t ht ↦ hSpos t (interior_subset ht))
  have hinc := hmono ⟨le_rfl, hH⟩ ⟨hH, le_rfl⟩ hH
  have hinit : (k₁ + k₂) * χ ≤ S 0 := by
    have h₁ := mul_nonneg (hw 0 ⟨le_rfl, hH⟩).1 (sub_nonneg.mpr hF₀)
    have h₂ := mul_nonneg (hw 0 ⟨le_rfl, hH⟩).2 (sub_nonneg.mpr hG₀)
    dsimp [S, w₁, w₂] at *
    nlinarith
  have hend : S H = (k₁ + k₂) * F H := by
    dsimp [S, w₁, w₂, E]
    rw [sub_self, mul_zero, Real.exp_zero]
    ring
  rw [hend] at hinc
  nlinarith

/-- 04.24.
On a nonnegative horizon, assume positive loss and cross-feed coefficients with cross-feed
product exceeding losses, differentiable curves satisfying both complete-drift lower
inequalities, and starting values at least χ times the displayed direction and χ,
respectively. Both endpoint values then dominate the corresponding exponential reference
values, for any real χ; deriving the drift bounds and native or noisy consequences is
separate. -/
theorem growth_comparison {μ₁ μ₂ γ₁ γ₂ χ H : ℝ} {X U X' U' : ℝ → ℝ}
    (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂) (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂)
    (hfeed : μ₁ * μ₂ < γ₁ * γ₂) (hH : 0 ≤ H)
    (hX : ∀ t ∈ Set.Icc 0 H, HasDerivAt X (X' t) t)
    (hU : ∀ t ∈ Set.Icc 0 H, HasDerivAt U (U' t) t)
    (hdX : ∀ t ∈ Set.Icc 0 H, -μ₁ * X t + γ₁ * U t ≤ X' t)
    (hdU : ∀ t ∈ Set.Icc 0 H, γ₂ * X t - μ₂ * U t ≤ U' t)
    (hX₀ : χ * growthDirection μ₁ μ₂ γ₁ γ₂ ≤ X 0) (hU₀ : χ ≤ U 0) :
    growthX μ₁ μ₂ γ₁ γ₂ χ H ≤ X H ∧ growthU μ₁ μ₂ γ₁ γ₂ χ H ≤ U H := by
  let Γ := growthRate μ₁ μ₂ γ₁ γ₂
  let p := growthDirection μ₁ μ₂ γ₁ γ₂
  have hΓ : 0 < Γ := (growthRate_pos_iff hμ₁ hμ₂ hγ₁ hγ₂).2 hfeed
  obtain ⟨hp, he₁, he₂⟩ := growthDirection_eigen hμ₁ hμ₂ hγ₁ hγ₂ hfeed
  change 0 < p at hp
  change -μ₁ * p + γ₁ = Γ * p at he₁
  change γ₂ * p - μ₂ = Γ at he₂
  let F := fun t ↦ Real.exp (-Γ * t) * X t / p
  let G := fun t ↦ Real.exp (-Γ * t) * U t
  let F' := fun t ↦ Real.exp (-Γ * t) * (X' t - Γ * X t) / p
  let G' := fun t ↦ Real.exp (-Γ * t) * (U' t - Γ * U t)
  have hF : ∀ t ∈ Set.Icc 0 H, HasDerivAt F (F' t) t := by
    intro t ht
    convert ((((hasDerivAt_id t).const_mul (-Γ)).exp).mul (hX t ht)).div_const p using 1
    · rfl
    · dsimp [F']
      ring
  have hG : ∀ t ∈ Set.Icc 0 H, HasDerivAt G (G' t) t := by
    intro t ht
    convert (((hasDerivAt_id t).const_mul (-Γ)).exp).mul (hU t ht) using 1
    · rfl
    · dsimp [G']
      ring
  have hdF : ∀ t ∈ Set.Icc 0 H, (μ₁ + Γ) * (G t - F t) ≤ F' t := by
    intro t ht
    have hγ : γ₁ = (μ₁ + Γ) * p := by nlinarith [he₁]
    have h := hdX t ht
    dsimp [F', F, G]
    apply (mul_le_mul_iff_left₀ hp).1
    field_simp
    rw [hγ] at h
    nlinarith
  have hdG : ∀ t ∈ Set.Icc 0 H, (μ₂ + Γ) * (F t - G t) ≤ G' t := by
    intro t ht
    have hγ : μ₂ + Γ = γ₂ * p := by linarith [he₂]
    have h := mul_nonneg (Real.exp_pos (-Γ * t)).le (sub_nonneg.mpr (hdU t ht))
    dsimp [F, G, G']
    rw [hγ]
    have hid : γ₂ * p * (Real.exp (-Γ * t) * X t / p - Real.exp (-Γ * t) * U t) =
        Real.exp (-Γ * t) * (γ₂ * X t - (μ₂ + Γ) * U t) := by
      rw [hγ]
      field_simp
    rw [hid]
    nlinarith
  have hF₀ : χ ≤ F 0 := by simpa [F] using (le_div_iff₀ hp).2 hX₀
  have hG₀ : χ ≤ G 0 := by simpa [G] using hU₀
  have hfH := coupled_minimum (by linarith : 0 < μ₁ + Γ) (by linarith : 0 < μ₂ + Γ)
    hH hF hG hdF hdG hF₀ hG₀
  have hgH := coupled_minimum (by linarith : 0 < μ₂ + Γ) (by linarith : 0 < μ₁ + Γ)
    hH hG hF hdG hdF hG₀ hF₀
  have he := Real.exp_pos (Γ * H)
  have hFend : F H = X H / (p * Real.exp (Γ * H)) := by
    dsimp [F]
    rw [show -Γ * H = -(Γ * H) by ring, Real.exp_neg]
    ring
  have hGend : G H = U H / Real.exp (Γ * H) := by
    dsimp [G]
    rw [show -Γ * H = -(Γ * H) by ring, Real.exp_neg]
    ring
  rw [hFend] at hfH
  rw [hGend] at hgH
  have hx := (le_div_iff₀ (mul_pos hp he)).1 hfH
  have hu := (le_div_iff₀ he).1 hgH
  dsimp [growthX, growthU]
  constructor <;> nlinarith

/-- 04.24 (P5a), reference form: positive coefficients with supercritical
feedback, differentiable complete-drift lower bounds on [0,H], nonnegative H,
the exact positive-direction start, and upper bounds on each rival's increase
give these explicit lower bounds on both increases of lead. Rival budgets may
vary by horizon. Noise and negative base-drift allowances are zero here;
native returns and verification of the complete drift bounds remain separate. -/
theorem growth_lead_comparison {μ₁ μ₂ γ₁ γ₂ χ H Bx Bu : ℝ}
    {X U X' U' rivalX rivalU : ℝ → ℝ}
    (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂) (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂)
    (hfeed : μ₁ * μ₂ < γ₁ * γ₂) (hH : 0 ≤ H)
    (hX : ∀ t ∈ Set.Icc 0 H, HasDerivAt X (X' t) t)
    (hU : ∀ t ∈ Set.Icc 0 H, HasDerivAt U (U' t) t)
    (hdX : ∀ t ∈ Set.Icc 0 H, -μ₁ * X t + γ₁ * U t ≤ X' t)
    (hdU : ∀ t ∈ Set.Icc 0 H, γ₂ * X t - μ₂ * U t ≤ U' t)
    (hX₀ : X 0 = χ * growthDirection μ₁ μ₂ γ₁ γ₂) (hU₀ : U 0 = χ)
    (hRx : rivalX H - rivalX 0 ≤ Bx) (hRu : rivalU H - rivalU 0 ≤ Bu) :
    χ * (Real.exp (growthRate μ₁ μ₂ γ₁ γ₂ * H) - 1) *
        growthDirection μ₁ μ₂ γ₁ γ₂ - Bx ≤
      (X H - rivalX H) - (X 0 - rivalX 0) ∧
    χ * (Real.exp (growthRate μ₁ μ₂ γ₁ γ₂ * H) - 1) - Bu ≤
      (U H - rivalU H) - (U 0 - rivalU 0) := by
  obtain ⟨hx, hu⟩ := growth_comparison hμ₁ hμ₂ hγ₁ hγ₂ hfeed hH
    hX hU hdX hdU hX₀.ge hU₀.ge
  dsimp [growthX, growthU] at hx hu
  constructor <;> nlinarith

end
end MindFormal
