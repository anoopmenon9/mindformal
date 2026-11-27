import MindFormal.Equations.AssembledDrift

set_option linter.style.header false

/-! 16.24 DW4.1: the complete II/III writer bounds on a proposed box, from bounds
on the drive, presence, the actual changing gain, the D4 presence derivative,
every primary delivery and III's response on its whole surprise box. Both II
writers and every value kind and horizon are kept; nothing is held constant. -/

namespace MindFormal.A705SupportChoices
noncomputable section
open scoped BigOperators

/-- DW4.1's II bound `F_W = M_*{(1-β)C_*(e_*+N W_* X_*) + β X_*(C_*+W_*)}`. -/
def writerBound (β e C M X W : ℝ) (N : ℕ) : ℝ :=
  M * ((1 - β) * C * (e + N * W * X) + β * X * (C + W))

/-- DW4.1's surprise radius `κ_{b,*} + N Ċ_* V_* + N C_* V_*/τ` for one kind and horizon. -/
def surpriseRadius (κ Cdot C V τ : ℝ) (N : ℕ) : ℝ :=
  κ + N * Cdot * V + N * C * V / τ

variable {N n : ℕ} {T Λ : Type*} [Fintype Λ]

/-- The D4 presence derivative used in III's surprise is the chain expression
`Σ_λ ∂_λ c(r_j) λ (x_j - r_j(λ))`. -/
theorem presenceRate_formula (d : MindDriftData (Fin N) n T Λ) (s : MindState (Fin N) n T Λ)
    (j : Fin N) : assembledPresenceRate d s j =
      ∑ l, d.presenceDerivative (mindTrace s j) l * d.rate l *
        (mindActivity s j - mindTrace s j l) := rfl

/-- The complete vector surprise lies in DW4.1's componentwise box. -/
theorem residual_box (d : MindDriftData (Fin N) n T Λ) (u : Fin N → ℝ)
    (s : MindState (Fin N) n T Λ) {C Cdot V : ℝ} (κ : Fin n → ℝ)
    (hv : ∀ j b a, |mindValue s j b a| ≤ V)
    (hp : ∀ j, |d.presence (mindTrace s j)| ≤ C)
    (hc : ∀ j, |assembledPresenceRate d s j| ≤ Cdot)
    (hk : ∀ b, |d.reward u b| ≤ κ b) (a : T) (ha : 0 < d.τ a) (b : Fin n) :
    |assembledResidual d u s a b| ≤ surpriseRadius (κ b) Cdot C V (d.τ a) N := by
  have hterm (j : Fin N) : |(assembledPresenceRate d s j - d.presence (mindTrace s j) / d.τ a) *
      mindValue s j b a| ≤ (Cdot + C / d.τ a) * V := by
    have h1 : |assembledPresenceRate d s j - d.presence (mindTrace s j) / d.τ a| ≤
        Cdot + C / d.τ a := by
      refine (abs_sub _ _).trans (add_le_add (hc j) ?_)
      rw [abs_div, abs_of_pos ha]
      exact div_le_div_of_nonneg_right (hp j) ha.le
    rw [abs_mul]
    exact mul_le_mul h1 (hv j b a) (abs_nonneg _) ((abs_nonneg _).trans h1)
  unfold assembledResidual surpriseRadius
  calc
    _ ≤ |d.reward u b| + ∑ j, |(assembledPresenceRate d s j -
        d.presence (mindTrace s j) / d.τ a) * mindValue s j b a| :=
      (abs_add_le _ _).trans (add_le_add le_rfl (Finset.abs_sum_le_sum_abs _ _))
    _ ≤ κ b + ∑ _ : Fin N, (Cdot + C / d.τ a) * V :=
      add_le_add (hk b) (Finset.sum_le_sum fun j _ ↦ hterm j)
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-- DW4.1 for II: both writers, the full prediction sum, any binary focus and
the actual changing gain, each bounded on the box. -/
theorem relation_bound (d : MindDriftData (Fin N) n T Λ) (u q : Fin N → ℝ)
    (s : MindState (Fin N) n T Λ) {e C M X W : ℝ}
    (hβ0 : 0 ≤ d.β) (hβ1 : d.β ≤ 1)
    (hx : ∀ i, 0 ≤ mindActivity s i ∧ mindActivity s i ≤ X)
    (hW : ∀ i j, |mindRelation s i j| ≤ W)
    (he : ∀ i, |d.drive (u i) (q i) (mindValue s i)| ≤ e)
    (hp : ∀ j, |d.presence (mindTrace s j)| ≤ C)
    (hM : |d.gain (fun a b ↦ |assembledResidual d u s a b|)| ≤ M) (i j : Fin N) :
    |assembledDrift d u q s (.inl (i, j))| ≤ writerBound d.β e C M X W N := by
  have hC : 0 ≤ C := (abs_nonneg _).trans (hp j)
  have hX : 0 ≤ X := (hx i).1.trans (hx i).2
  have hW0 : 0 ≤ W := (abs_nonneg _).trans (hW i j)
  have hpred : |∑ l, mindRelation s i l * mindActivity s l| ≤ N * W * X := by
    calc
      _ ≤ ∑ l, |mindRelation s i l * mindActivity s l| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ : Fin N, W * X := Finset.sum_le_sum fun l _ ↦ by
        rw [abs_mul, abs_of_nonneg (hx l).1]
        exact mul_le_mul (hW i l) (hx l).2 (hx l).1 hW0
      _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]; ring
  have h1 : |(1 - d.β) * d.presence (mindTrace s j) *
      (d.drive (u i) (q i) (mindValue s i) - ∑ l, mindRelation s i l * mindActivity s l)| ≤
      (1 - d.β) * C * (e + N * W * X) := by
    rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr hβ1)]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (hp j) (sub_nonneg.mpr hβ1))
      ((abs_sub _ _).trans (add_le_add (he i) hpred)) (abs_nonneg _)
      (mul_nonneg (sub_nonneg.mpr hβ1) hC)
  have h2 : |d.β * mindActivity s i * (d.presence (mindTrace s j) - mindRelation s i j)| ≤
      d.β * X * (C + W) := by
    rw [abs_mul, abs_mul, abs_of_nonneg hβ0, abs_of_nonneg (hx i).1]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (hx i).2 hβ0)
      ((abs_sub _ _).trans (add_le_add (hp j) (hW i j))) (abs_nonneg _) (mul_nonneg hβ0 hX)
  simp only [assembledDrift, Sum.elim_inl, writerBound]
  rw [abs_mul, mul_comm]
  exact mul_le_mul hM ((abs_add_le _ _).trans (add_le_add h1 h2)) (abs_nonneg _)
    ((abs_nonneg _).trans hM)

/-- DW4.1 for III: `F_{v,bτ} = C_* η_b K_{bτ,*}` on the whole surprise box,
with each kind's own rate and the complete vector surprise. -/
theorem value_bound (d : MindDriftData (Fin N) n T Λ) (u q : Fin N → ℝ)
    (s : MindState (Fin N) n T Λ) {C : ℝ} (K : Fin n → T → ℝ)
    (hη : ∀ b, 0 ≤ d.η b) (hp : ∀ j, |d.presence (mindTrace s j)| ≤ C)
    (hk : ∀ a b, |d.response (assembledResidual d u s a) b| ≤ K b a) (i : Fin N) (b : Fin n)
    (a : T) :
    |assembledDrift d u q s (.inr (.inr (.inl (i, b, a))))| ≤ C * d.η b * K b a := by
  have hC : 0 ≤ C := (abs_nonneg _).trans (hp i)
  simp only [assembledDrift, Sum.elim_inr, Sum.elim_inl]
  rw [abs_mul, abs_mul, abs_of_nonneg (hη b)]
  exact mul_le_mul (mul_le_mul_of_nonneg_right (hp i) (hη b)) (hk a b) (abs_nonneg _)
    (mul_nonneg hC (hη b))

end
end MindFormal.A705SupportChoices
