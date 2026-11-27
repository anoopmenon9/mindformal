import MindFormal.Example.A617Choice.FullTrainingPointwise

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
namespace MindFormal.A617Choice.FullTraining.Parameters
noncomputable section
open Set TrainingFamily A617Judgment.SupportLearning
open scoped BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable
variable {d : ℕ} (P : Parameters d)

theorem residual_bound {X V D : ℝ} (hX : 0 ≤ X)
    (s : State d) (hs : PhysicalMindState s)
    (hx : ∀ i, |mindActivity s i| ≤ X) (hr : ∀ i, |mindTrace s i ()| ≤ X)
    (hv : ∀ i b, |mindValue s i b ()| ≤ V)
    (u : Fin (d + 3) → ℝ) (hu : ∀ b, |u (primaryPort d b) / P.dp| ≤ D)
    (b : Fin 2) :
    |assembledResidual P.data u s () b| ≤ D + (d + 3 : ℝ) * (2 * P.base.rate + 1 / P.τ) * X * V
      := by
  have hrate := P.base.rate_pos.le
  have hτ := P.τ_pos
  have hc (j : Fin (d + 3)) :
      |P.base.rate * (mindActivity s j - mindTrace s j ()) - mindTrace s j () / P.τ| ≤
        (2 * P.base.rate + 1 / P.τ) * X := by
    calc
      _ ≤ P.base.rate * (|mindActivity s j| + |mindTrace s j ()|) + |mindTrace s j ()| / P.τ := by
        apply (abs_sub _ _).trans
        rw [abs_mul, abs_of_nonneg hrate, abs_div, abs_of_pos P.τ_pos]
        exact add_le_add (mul_le_mul_of_nonneg_left (abs_sub _ _) hrate) le_rfl
      _ ≤ P.base.rate * (X + X) + X / P.τ :=
        add_le_add (mul_le_mul_of_nonneg_left (add_le_add (hx j) (hr j)) hrate)
          (div_le_div_of_nonneg_right (hr j) P.τ_pos.le)
      _ = _ := by ring
  rw [residual_eq P s hs u b]
  calc
    _ ≤ |u (primaryPort d b) / P.dp| +
        ∑ j, |(P.base.rate * (mindActivity s j - mindTrace s j ()) - mindTrace s j () / P.τ) *
          mindValue s j b ()| :=
      (abs_add_le _ _).trans (add_le_add le_rfl (Finset.abs_sum_le_sum_abs _ _))
    _ ≤ D + ∑ _ : Fin (d + 3), ((2 * P.base.rate + 1 / P.τ) * X) * V := by
      apply add_le_add (hu b)
      apply Finset.sum_le_sum
      intro j _
      rw [abs_mul]
      exact mul_le_mul (hc j) (hv j b) (abs_nonneg _) (by positivity)
    _ = _ := by simp; ring

def relationBound (X K E : ℝ) : ℝ := P.base.m * (1 + P.εM) *
  (X * ((1 - P.base.β) * E + P.base.β * X) +
    ((1 - P.base.β) * (d + 3 : ℝ) * X ^ 2 + P.base.β * X) * K)

def valueBound (b : Fin 2) (X V D : ℝ) : ℝ :=
  P.data.η b * X * (D + (d + 3 : ℝ) * (2 * P.base.rate + 1 / P.τ) * X * V)

/-- Full II, including its predictive loss and its binding forcing/loss,
uniform over the complete stopping box, every binary focus and all returns. -/
theorem relation_bound {X K E : ℝ} (hX : 0 ≤ X) (hK : 0 ≤ K)
    (s : State d)
    (hx : ∀ i, |mindActivity s i| ≤ X) (hr : ∀ i, |mindTrace s i ()| ≤ X)
    (hW : ∀ i j, |mindRelation s i j| ≤ K) (u q : Fin (d + 3) → ℝ)
    (he : ∀ i, |drive P.ε₀ P.L P.εF (u i) (q i) (mindValue s i)| ≤ E)
    (i j : Fin (d + 3)) :
    |assembledDrift P.data u q s (.inl (i, j))| ≤ relationBound P X K E := by
  have hβ := P.base.β_pos.le
  have hm := P.base.m_pos.le
  rw [P.relation_writer]
  have hratio := P.gain_ratio s u
  rw [abs_mul, abs_of_nonneg (by linarith [hratio.1] : 0 ≤ _ / P.base.m)]
  have hw := Training.relation_writer_bound (E := E) hβ P.base.β_lt_one.le hm hX hK
    (fun k ↦ drive P.ε₀ P.L P.εF (u k) (q k) (mindValue s k))
    (mindActivity s) (fun k ↦ mindTrace s k ()) (mindRelation s) he hx hr hW i j
  apply (mul_le_mul hratio.2 hw (abs_nonneg _) (by linarith [P.εM_pos])).trans_eq
  simp only [relationBound, Fintype.card_fin, Nat.cast_add, Nat.cast_ofNat]
  ring

/-- Every III kind keeps its own learning rate and every content in TD. -/
theorem value_bound {X V D : ℝ} (hX : 0 ≤ X)
    (s : State d) (hs : PhysicalMindState s)
    (hx : ∀ i, |mindActivity s i| ≤ X) (hr : ∀ i, |mindTrace s i ()| ≤ X)
    (hv : ∀ i b, |mindValue s i b ()| ≤ V)
    (u q : Fin (d + 3) → ℝ) (hu : ∀ b, |u (primaryPort d b) / P.dp| ≤ D)
    (i : Fin (d + 3)) (b : Fin 2) :
    |assembledDrift P.data u q s (.inr (.inr (.inl (i, b, ()))))| ≤
      valueBound P b X V D := by
  have hη := P.kind_positive b |>.le
  have hres := residual_bound P hX s hs hx hr hv u hu b
  change |mindTrace s i () * P.data.η b * assembledResidual P.data u s () b| ≤ _
  rw [abs_mul, abs_mul, abs_of_nonneg hη]
  have hh := mul_le_mul (mul_le_mul_of_nonneg_right (hr i) hη) hres
    (abs_nonneg _) (mul_nonneg hX hη)
  dsimp [valueBound]
  convert hh using 1
  ring

end
end MindFormal.A617Choice.FullTraining.Parameters
