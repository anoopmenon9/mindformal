import MindFormal.Example.TaskPreparations.Bounds
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192

/-! Exact equations, loading and retained starts of MT18.1's native instance.
These are constructors of the existing StateExperiment, not another run type. -/
namespace MindFormal.TaskPreparations
noncomputable section
open Set MeasureTheory
open scoped BigOperators NNReal
attribute [local instance] Classical.decEq Classical.propDecidable

section Table
variable {core : ℕ} (W : Fin (core + 2) → Fin (core + 2) → ℚ)
  (v : Fin (core + 2) → Fin 2 → ℚ) (x r : Fin (core + 2) → ℚ)
  (rewardRate costRate bar pause : ℚ) (outputs : Fin (core + 2) → Bool)
variable (hD : ((data core W v x r rewardRate costRate bar pause outputs)).Admissible)

theorem table_presence (z : Unit → ℝ) :
    (mind (data core W v x r rewardRate costRate bar pause outputs) hD).drift.presence z =
      z () := by
  simp [mind, EquationInstance.drift, RationalMind.toInstance, data]

theorem table_residue (z : Unit → ℝ) :
    (mind (data core W v x r rewardRate costRate bar pause outputs) hD).drift.residue z =
      tiny * z () := by
  simp [mind, EquationInstance.drift, RationalMind.toInstance, data, tinyQ_cast]

theorem table_rate :
    (mind (data core W v x r rewardRate costRate bar pause outputs) hD).drift.rate () =
      tiny := tinyQ_cast

theorem table_derivative (z : Unit → ℝ) (hz : 0 ≤ z) :
    (mind (data core W v x r rewardRate costRate bar pause outputs)
      hD).drift.presenceDerivative z () =
      1 := by
  rw [presence_derivative (data core W v x r rewardRate costRate bar pause outputs) hD z hz]
  norm_num [data]

theorem table_response (z : Fin 2 → ℝ) (b : Fin 2) :
    (mind (data core W v x r rewardRate costRate bar pause outputs) hD).drift.response z b =
      z b := by
  fin_cases b <;> simp [mind, EquationInstance.drift, RationalMind.toInstance, data]

theorem table_loading (c : Coord (core + 2)) :
    ∑ j, (((data core W v x r rewardRate costRate bar pause outputs)).loading c j : ℝ)^2 ≤ 1 := by
  rcases c with c | (c | (c | c)) <;> simp [data, apply_ite Rat.cast, ite_pow]

theorem table_amplitude (z : InstanceArguments (core + 2) 2 Unit Unit)
    (c : Coord (core + 2)) :
    ∑ j, ((mind (data core W v x r rewardRate costRate bar pause outputs) hD).amplitude z c j)^2 ≤
      (tiny^2)^2 := by
  change ∑ j, (tiny^2 *
    (((data core W v x r rewardRate costRate bar pause outputs)).loading c j : ℝ))^2 ≤ _
  simp only [mul_pow, ← Finset.mul_sum]
  exact (mul_le_mul_of_nonneg_left (table_loading W v x r rewardRate costRate bar pause outputs c)
    (sq_nonneg (tiny^2))).trans_eq (mul_one _)

theorem table_nontrace_amplitude (z : InstanceArguments (core + 2) 2 Unit Unit)
    (c : Coord (core + 2)) (hc : ∀ i l, c ≠ .inr (.inr (.inr (i, l)))) :
    (mind (data core W v x r rewardRate costRate bar pause outputs) hD).amplitude z c c =
      tiny^2 := by
  rcases c with c | (c | (c | ⟨i,l⟩))
  · simp [mind, RationalMind.toInstance, data]
  · simp [mind, RationalMind.toInstance, data]
  · simp [mind, RationalMind.toInstance, data]
  · exact False.elim (hc i l rfl)

theorem table_reward (u : Fin (core + 2) → ℝ) (b : Fin 2) :
    (mind (data core W v x r rewardRate costRate bar pause outputs) hD).drift.reward u b =
      u (if b = 0 then plus core else minus core) / tiny := by
  let k : Fin (core + 2) := if b = 0 then plus core else minus core
  have hk : k ∈ ((data core W v x r rewardRate costRate bar pause outputs)).primary := by
    dsimp [k, data]
    split_ifs <;> simp
  let j : {i // i ∈ ((data core W v x r rewardRate costRate bar pause outputs)).primary} := ⟨k, hk⟩
  change (∑ i : {i // i ∈ ((data core W v x r rewardRate costRate bar pause outputs)).primary},
    ((data core W v x r rewardRate costRate bar pause outputs).delivery b i.val : ℝ) * u i.val) = _
  rw [Finset.sum_eq_single j]
  · change (((data core W v x r rewardRate costRate bar pause outputs)).delivery b k : ℝ) * u k =
      u k / tiny
    simp [data, k, tinyQ_cast, div_eq_mul_inv, mul_comm]
  · intro i _ hij
    have hv : i.val ≠ k := fun h ↦ hij (Subtype.ext h)
    change ((if i.val = k then 1/tinyQ else 0 : ℚ) : ℝ)*u i.val = 0
    simp [hv]
  · simp

end Table

/-- Every coordinate of the source start is retained, including signed W and v. -/
def start {N : ℕ} (D : RationalMind N 2 Unit Unit (Coord N))
    (hx : ∀ i, 0 ≤ D.start (.inr (.inl i)))
    (hr : ∀ i, 0 ≤ D.start (.inr (.inr (.inr (i, ()))))) :
    PhysicalState N 2 Unit Unit :=
  ⟨fun c ↦ (D.start c : ℝ), ⟨fun i ↦ by
    change (0 : ℝ) ≤ (D.start (.inr (.inl i)) : ℝ)
    exact_mod_cast hx i,
    fun i l ↦ by
      cases l
      change (0 : ℝ) ≤ (D.start (.inr (.inr (.inr (i,())))) : ℝ)
      exact_mod_cast hr i⟩⟩

/-- The original solver on a completed Brownian ground. The only supplied
world is an original ConstructedWorld; no native path estimate is a field. -/
def experiment {N : ℕ} (D : RationalMind N 2 Unit Unit (Coord N)) (hD : D.Admissible)
    (hload : ∀ c, ∑ j, (D.loading c j : ℝ) ^ 2 ≤ 1)
    (hx : ∀ i, 0 ≤ D.start (.inr (.inl i)))
    (hr : ∀ i, 0 ≤ D.start (.inr (.inr (.inr (i, ())))))
    {Ω : Type*} [MeasurableSpace Ω] (G : EquationGround Ω (Coord N))
    (hG : CompletedEquationGround G) (H : ℝ≥0) (U : ConstructedWorld (mind D hD) G) :
    StateExperiment Ω N 2 Unit Unit (Coord N) where
  mind := mind D hD
  admission := admission D hD
  ground := G
  completed := hG
  world := U
  start := ⟨fun _ ↦ start D hx hr, measurable_const⟩
  start_sq := by let := G.probability; exact memLp_const _
  horizon := H
  radius := 1000
  radius_pos := by norm_num
  inputBound := 100
  allow := fun _ _ ↦ tiny
  allow_pos := fun _ _ _ ↦ tiny_pos
  bound := fun _ ↦ tiny^2
  bound_pos := fun _ ↦ sq_pos_of_pos tiny_pos
  amp_bound := by
    intro c z _ _ _
    change ∑ j, (tiny^2 * (D.loading c j : ℝ))^2 ≤ _
    simp only [mul_pow, ← Finset.mul_sum]
    exact (mul_le_mul_of_nonneg_left (hload c) (sq_nonneg (tiny^2))).trans_eq (mul_one _)

end
end MindFormal.TaskPreparations
