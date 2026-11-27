import MindFormal.Example.A699Shared.CommonValueConstruction
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A699Shared.CommonNoise
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators

@[simp] theorem shifted_activity (z : State) (δ : ℝ) :
    mindActivity (z + valueOffset δ) = mindActivity z := by
  funext i
  exact add_zero _

@[simp] theorem shifted_trace (z : State) (δ : ℝ) :
    mindTrace (z + valueOffset δ) = mindTrace z := by
  funext i l
  exact add_zero _

@[simp] theorem shifted_relation (z : State) (δ : ℝ) :
    mindRelation (z + valueOffset δ) = mindRelation z := by
  funext i j
  exact add_zero _

theorem shifted_inputs (P : Parameters) (z : State) (δ : ℝ) (u q : Fin 2 → ℝ) :
    assembledInputs (canonicalPresenceData (mind P).drift) u q (z + valueOffset δ) =
      assembledInputs (canonicalPresenceData (mind P).drift) u q z := by
  funext i
  unfold assembledInputs rawInput
  change max (u i + P.γD * q i + P.γR * mindTrace (z + valueOffset δ) i () +
    ∑ j, mindRelation (z + valueOffset δ) i j * mindActivity (z + valueOffset δ) j) 0 = _
  rw [shifted_trace, shifted_relation, shifted_activity]
  rfl

/-- The full value residual is unchanged by opposite offsets when activities
and traces agree. The proof retains both the presence derivative and decay
parts of III; the equal coefficients cancel the two signed offsets. -/
theorem shifted_residual (P : Parameters) (z : State) (δ : ℝ) (u : Fin 2 → ℝ)
    (hx : mindActivity z 0 = mindActivity z 1)
    (hr : mindTrace z 0 = mindTrace z 1) (a : Unit) (b : Fin 1) :
    assembledResidual (canonicalPresenceData (mind P).drift) u (z + valueOffset δ) a b =
      assembledResidual (canonicalPresenceData (mind P).drift) u z a b := by
  let d := canonicalPresenceData (mind P).drift
  have hp (i : Fin 2) : assembledPresenceRate d (z + valueOffset δ) i =
      assembledPresenceRate d z i := by
    simp only [assembledPresenceRate, shifted_trace, shifted_activity]
  have hc : assembledPresenceRate d z 0 = assembledPresenceRate d z 1 := by
    unfold assembledPresenceRate
    rw [hx, hr]
  change assembledResidual d u (z + valueOffset δ) a b = assembledResidual d u z a b
  unfold assembledResidual
  simp only [Fin.sum_univ_two, hp, shifted_trace]
  rw [← hc, ← hr]
  change d.reward u b +
    ((assembledPresenceRate d z 0 - d.presence (mindTrace z 0) / d.τ a) *
      (mindValue z 0 b a + δ) +
    (assembledPresenceRate d z 0 - d.presence (mindTrace z 0) / d.τ a) *
      (mindValue z 1 b a + -δ)) = _
  ring

/-- Exact complete drift substitution for the strict common-noise family.
Activity, relation and trace drifts ignore values here because the declared
drive ignores them and the gain is constant. The preceding residual identity
handles every III term. This is verified algebra along the symmetric run. -/
theorem shifted_drift (P : Parameters) (z : State) (δ : ℝ) (u q : Fin 2 → ℝ)
    (hx : mindActivity z 0 = mindActivity z 1)
    (hr : mindTrace z 0 = mindTrace z 1) :
    assembledDrift (canonicalPresenceData (mind P).drift) u q (z + valueOffset δ) =
      assembledDrift (canonicalPresenceData (mind P).drift) u q z := by
  funext c
  rcases c with ⟨i, j⟩ | (i | (⟨i, b, a⟩ | ⟨i, l⟩))
  · change ((_ * mindTrace (z + valueOffset δ) j () *
      (u i + P.γD * q i - ∑ k, mindRelation (z + valueOffset δ) i k *
        mindActivity (z + valueOffset δ) k) +
      P.β * mindActivity (z + valueOffset δ) i *
      (mindTrace (z + valueOffset δ) j () - mindRelation (z + valueOffset δ) i j)) *
      P.γW) = _
    rw [shifted_trace, shifted_relation, shifted_activity]
    rfl
  · change P.activity.ν * (normalizedTarget _ _
      (assembledInputs _ u q (z + valueOffset δ)) i -
      mindActivity (z + valueOffset δ) i) = _
    rw [shifted_inputs, shifted_activity]
    rfl
  · change mindTrace (z + valueOffset δ) i () * P.η *
      assembledResidual (canonicalPresenceData (mind P).drift) u
        (z + valueOffset δ) a b = _
    rw [shifted_trace, shifted_residual P z δ u hx hr]
    rfl
  · change P.rate * (mindActivity (z + valueOffset δ) i -
      mindTrace (z + valueOffset δ) i l) = _
    rw [shifted_activity, shifted_trace]
    rfl

end
end MindFormal.A699Shared.CommonNoise
