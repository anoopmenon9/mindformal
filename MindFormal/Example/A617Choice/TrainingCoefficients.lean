import MindFormal.Example.A617Choice.TrainingMind

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A617Choice.TrainingFamily
noncomputable section
open Set
open scoped BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable
variable {d : ℕ} (P : Parameters d)

abbrev State (d : ℕ) := MindState (Fin (d + 3)) 2 Unit Unit

def driftData := canonicalPresenceData (mind P).drift

theorem presence_gradient (r : Unit → ℝ) (hr : 0 ≤ r) :
    (driftData P).presenceDerivative r () = 1 := by
  simp only [driftData, canonicalPresenceData, EquationInstance.drift, mind,
    canonicalPresenceGradient, PageFamily.presence_fderiv false r hr]
  simp

theorem reward_eq (u : Fin (d + 3) → ℝ) (b : Fin 2) :
    (driftData P).reward u b = u (primaryPort d b) / P.dp := by
  change (1 / P.dp) * u (primaryPort d b) = _
  ring

theorem residual_eq (s : State d) (hs : PhysicalMindState s)
    (u : Fin (d + 3) → ℝ) (b : Fin 2) :
    assembledResidual (driftData P) u s () b = u (primaryPort d b) / P.dp +
      ∑ j, (P.base.rate * (mindActivity s j - mindTrace s j ()) - mindTrace s j ()) *
        mindValue s j b () := by
  unfold assembledResidual
  rw [reward_eq]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  simp only [assembledPresenceRate, Fintype.sum_unique, presence_gradient P _ (hs.2 j)]
  simp [driftData, canonicalPresenceData, EquationInstance.drift, mind, PageFamily.presence]

theorem prediction_bound {X K : ℝ} (s : State d)
    (hx : ∀ i, |mindActivity s i| ≤ X) (hW : ∀ i j, |mindRelation s i j| ≤ K)
    (i : Fin (d + 3)) :
    |∑ j, mindRelation s i j * mindActivity s j| ≤ (d + 3 : ℝ) * K * X := by
  calc
    _ ≤ ∑ j, |mindRelation s i j * mindActivity s j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : Fin (d + 3), K * X := Finset.sum_le_sum fun j _ ↦ by
      rw [abs_mul]
      exact mul_le_mul (hW i j) (hx j) (abs_nonneg _) ((abs_nonneg _).trans (hW i j))
    _ = _ := by simp; ring

theorem residual_bound {X V D : ℝ} (hX : 0 ≤ X)
    (s : State d) (hs : PhysicalMindState s)
    (hx : ∀ i, |mindActivity s i| ≤ X) (hr : ∀ i, |mindTrace s i ()| ≤ X)
    (hv : ∀ i b, |mindValue s i b ()| ≤ V)
    (u : Fin (d + 3) → ℝ) (hu : ∀ b, |u (primaryPort d b) / P.dp| ≤ D)
    (b : Fin 2) :
    |assembledResidual (driftData P) u s () b| ≤ D + (d + 3 : ℝ) * (2 * P.base.rate + 1) * X *
      V := by
  have hrate := P.base.rate_pos.le
  have hc (j : Fin (d + 3)) :
      |P.base.rate * (mindActivity s j - mindTrace s j ()) - mindTrace s j ()| ≤
        (2 * P.base.rate + 1) * X := by
    calc
      _ ≤ P.base.rate * (|mindActivity s j| + |mindTrace s j ()|) + |mindTrace s j ()| := by
        apply (abs_sub _ _).trans
        rw [abs_mul, abs_of_nonneg hrate]
        exact add_le_add (mul_le_mul_of_nonneg_left (abs_sub _ _) hrate) le_rfl
      _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left (hx j) hrate,
        mul_le_mul_of_nonneg_left (hr j) hrate, hr j]
  rw [residual_eq P s hs u b]
  calc
    _ ≤ |u (primaryPort d b) / P.dp| +
        ∑ j, |(P.base.rate * (mindActivity s j - mindTrace s j ()) - mindTrace s j ()) *
          mindValue s j b ()| :=
      (abs_add_le _ _).trans (add_le_add le_rfl (Finset.abs_sum_le_sum_abs _ _))
    _ ≤ D + ∑ _ : Fin (d + 3), ((2 * P.base.rate + 1) * X) * V := by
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
  (mind P).η b * X * (D + (d + 3 : ℝ) * (2 * P.base.rate + 1) * X * V)

/-- Full II, including its predictive loss and its binding forcing/loss,
uniform over the complete stopping box, every binary focus and all returns. -/
theorem relation_bound {X K E : ℝ} (hX : 0 ≤ X) (hK : 0 ≤ K) (hE : 0 ≤ E)
    (s : State d)
    (hx : ∀ i, |mindActivity s i| ≤ X) (hr : ∀ i, |mindTrace s i ()| ≤ X)
    (hW : ∀ i j, |mindRelation s i j| ≤ K) (u q : Fin (d + 3) → ℝ)
    (he : ∀ i, |drive P.ε₀ P.L P.εF (u i) (q i) (mindValue s i)| ≤ E)
    (i j : Fin (d + 3)) :
    |assembledDrift (driftData P) u q s (.inl (i, j))| ≤ relationBound P X K E := by
  have hβ := P.base.β_pos.le
  have hβ' : 0 ≤ 1 - P.base.β := by linarith [P.base.β_lt_one]
  have hm := P.base.m_pos.le
  have hM := P.εM_pos.le
  have hgb (z : Unit → Fin 2 → ℝ) (hz : 0 ≤ z) :
      |gain P.base.m P.εM z| ≤ P.base.m * (1 + P.εM) := by
    have hh := gain_bounds P.base.m_pos hM z hz
    rw [abs_of_nonneg (hm.trans hh.1)]
    exact hh.2
  have hp := prediction_bound s hx hW i
  have hfirst : |(1 - P.base.β) * mindTrace s j () *
      (drive P.ε₀ P.L P.εF (u i) (q i) (mindValue s i) -
        ∑ l, mindRelation s i l * mindActivity s l)| ≤
      (1 - P.base.β) * X * (E + (d + 3 : ℝ) * K * X) := by
    rw [abs_mul, abs_mul, abs_of_nonneg hβ']
    exact mul_le_mul (mul_le_mul_of_nonneg_left (hr j) hβ')
      ((abs_sub _ _).trans (add_le_add (he i) hp)) (abs_nonneg _) (by positivity)
  have hsecond : |P.base.β * mindActivity s i * (mindTrace s j () - mindRelation s i j)| ≤
      P.base.β * X * (X + K) := by
    rw [abs_mul, abs_mul, abs_of_nonneg hβ]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (hx i) hβ)
      ((abs_sub _ _).trans (add_le_add (hr j) (hW i j))) (abs_nonneg _) (by positivity)
  have hsum := (abs_add_le _ _).trans (add_le_add hfirst hsecond)
  simp only [assembledDrift, driftData, canonicalPresenceData, EquationInstance.drift, mind,
    Sum.elim, PageFamily.presence, Bool.false_eq_true, ite_false]
  rw [abs_mul]
  refine (mul_le_mul hsum (hgb _ (fun _ _ ↦ abs_nonneg _))
    (abs_nonneg _) (by positivity)).trans ?_
  dsimp [relationBound]
  ring_nf
  exact le_rfl

/-- Every III kind keeps its own learning rate and every content in TD. -/
theorem value_bound {X V D : ℝ} (hX : 0 ≤ X)
    (s : State d) (hs : PhysicalMindState s)
    (hx : ∀ i, |mindActivity s i| ≤ X) (hr : ∀ i, |mindTrace s i ()| ≤ X)
    (hv : ∀ i b, |mindValue s i b ()| ≤ V)
    (u q : Fin (d + 3) → ℝ) (hu : ∀ b, |u (primaryPort d b) / P.dp| ≤ D)
    (i : Fin (d + 3)) (b : Fin 2) :
    |assembledDrift (driftData P) u q s (.inr (.inr (.inl (i, b, ()))))| ≤
      valueBound P b X V D := by
  have hη := (admission P).learning_positive b |>.le
  have hres := residual_bound P hX s hs hx hr hv u hu b
  change |mindTrace s i () * (mind P).η b * assembledResidual (driftData P) u s () b| ≤ _
  rw [abs_mul, abs_mul, abs_of_nonneg hη]
  have hh := mul_le_mul (mul_le_mul_of_nonneg_right (hr i) hη) hres
    (abs_nonneg _) (mul_nonneg hX hη)
  dsimp [valueBound]
  convert hh using 1
  ring

end
end MindFormal.A617Choice.TrainingFamily
