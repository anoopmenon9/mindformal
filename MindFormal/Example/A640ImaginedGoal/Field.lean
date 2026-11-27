import MindFormal.Example.A640ImaginedGoal.Mind
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A640ImaginedGoal
noncomputable section
open Set
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

def prediction (s : State) (i : Fin 3) : ℝ :=
  ∑ j, mindRelation s i j * mindActivity s j

def residual (u : Fin 3 → ℝ) (s : State) (b : Fin 2) : ℝ :=
  (if b = 0 then u 2 else u 2 / 2) +
    ∑ j, (mindActivity s j - 2 * mindTrace s j ()) * mindValue s j b ()

def gainAt (u : Fin 3 → ℝ) (s : State) : ℝ :=
  1 + Saturation.ratio (|residual u s 0| + |residual u s 1|)

def support (access : Bool) (strength : ℝ) (u q : Fin 3 → ℝ) (s : State) (i : Fin 3) : ℝ :=
  max (drive strength (u i) (q i) (mindValue s i) +
    (if access then mindTrace s i () else 0) + prediction s i) 0

def target (access : Bool) (strength : ℝ) (u q : Fin 3 → ℝ) (s : State) (i : Fin 3) : ℝ :=
  normalizedTarget 1 (1 / 10) (support access strength u q s) i

def field (access : Bool) (strength : ℝ) (u q : Fin 3 → ℝ) (s : State) : State := fun c ↦
  match c with
  | .inl (i, j) => ((1 / 2) * mindTrace s j () *
      (drive strength (u i) (q i) (mindValue s i) - prediction s i) +
      (1 / 2) * mindActivity s i * (mindTrace s j () - mindRelation s i j)) * gainAt u s
  | .inr (.inl i) => target access strength u q s i - mindActivity s i
  | .inr (.inr (.inl (i, b, _))) =>
      mindTrace s i () * (if b = 0 then 1 else 3) * residual u s b
  | .inr (.inr (.inr (i, _))) => mindActivity s i - mindTrace s i ()

theorem presence_eq (access : Bool) (ε strength h : ℝ) (r : Unit → ℝ) :
    (mind access ε strength h).drift.presence r = r () := by
  cases access <;> norm_num [mind, baseMind, withDrive, A595Carried.Source.withDrive,
    A595Carried.Source.withGain, A595Carried.Source.withAttention,
    A595Carried.Source.withOutput, data, A595Carried.Nonidentification.data,
    RationalMind.toInstance, EquationInstance.drift, linearForm_apply]

theorem presence_derivative (access : Bool) (ε strength h : ℝ) (r : Unit → ℝ) (hr : 0 ≤ r) :
    (mind access ε strength h).drift.presenceDerivative r () = 1 := by
  cases access
  · change ((data false).drift (data_admissible false)).presenceDerivative r () = 1
    rw [(data false).presenceDerivative_eq (data_admissible false) r hr]
    norm_num [data, A595Carried.Nonidentification.data]
  · change ((data true).drift (data_admissible true)).presenceDerivative r () = 1
    rw [(data true).presenceDerivative_eq (data_admissible true) r hr]
    norm_num [data, A595Carried.Nonidentification.data]

theorem rate_eq (access : Bool) (ε strength h : ℝ) (l : Unit) :
    (mind access ε strength h).drift.rate l = 1 := by
  cases access <;> norm_num [mind, baseMind, withDrive,
    A595Carried.Source.withGain, A595Carried.Source.withAttention,
    A595Carried.Source.withOutput, data, A595Carried.Nonidentification.data,
    RationalMind.toInstance, EquationInstance.drift]
theorem horizon_eq (access : Bool) (ε strength h : ℝ) (t : Unit) :
    (mind access ε strength h).drift.τ t = 1 := by
  cases access <;> norm_num [mind, baseMind, withDrive,
    A595Carried.Source.withGain, A595Carried.Source.withAttention,
    A595Carried.Source.withOutput, data, A595Carried.Nonidentification.data,
    RationalMind.toInstance, EquationInstance.drift]
theorem activity_eq (access : Bool) (ε strength h : ℝ) :
    (mind access ε strength h).drift.activity.ν = 1 ∧
    (mind access ε strength h).drift.activity.σ = 1 ∧
    (mind access ε strength h).drift.activity.g = 1 / 10 ∧
    (mind access ε strength h).drift.β = 1 / 2 := by
  cases access <;> norm_num [mind, baseMind, withDrive,
    A595Carried.Source.withGain, A595Carried.Source.withAttention,
    A595Carried.Source.withOutput, data, A595Carried.Nonidentification.data,
    RationalMind.toInstance, EquationInstance.drift]

theorem eta_eq (access : Bool) (ε strength h : ℝ) (b : Fin 2) :
    (mind access ε strength h).drift.η b = if b = 0 then 1 else 3 := by
  cases access <;> fin_cases b <;> norm_num [mind, baseMind, withDrive,
    A595Carried.Source.withGain, A595Carried.Source.withAttention,
    A595Carried.Source.withOutput, data, A595Carried.Nonidentification.data,
    RationalMind.toInstance, EquationInstance.drift]

theorem response_eq (access : Bool) (ε strength h : ℝ) (z : Fin 2 → ℝ) (b : Fin 2) :
    (mind access ε strength h).drift.response z b = z b := by
  cases access <;> fin_cases b <;> norm_num [mind, baseMind, withDrive,
    A595Carried.Source.withGain, A595Carried.Source.withAttention,
    A595Carried.Source.withOutput, data, A595Carried.Nonidentification.data,
    RationalMind.toInstance, EquationInstance.drift, Fin.sum_univ_succ]

theorem residual_eq (access : Bool) (ε strength h : ℝ) (u : Fin 3 → ℝ)
    (s : State) (hs : PhysicalMindState s) (b : Fin 2) :
    assembledResidual (mind access ε strength h).drift u s () b = residual u s b := by
  have hr (j : Fin 3) : assembledPresenceRate (mind access ε strength h).drift s j =
      mindActivity s j - mindTrace s j () := by
    simp only [assembledPresenceRate, Fintype.sum_unique,
      presence_derivative access ε strength h _ (hs.2 j), rate_eq, one_mul]
  change (mind access ε strength h).delivery (fun i ↦ u i.val) b +
    ∑ j, (assembledPresenceRate (mind access ε strength h).drift s j -
      (mind access ε strength h).drift.presence (mindTrace s j) /
        (mind access ε strength h).drift.τ ()) * mindValue s j b () = _
  rw [delivery_eq]
  simp only [hr, presence_eq, horizon_eq, div_one]
  unfold residual
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- The scalar field evaluates every original coordinate. It contains
both II writers, both III value elements, D4 and the moving surprise gain. -/
theorem field_eq (access : Bool) (ε strength h : ℝ) (u q : Fin 3 → ℝ)
    (s : State) (hs : PhysicalMindState s) :
    assembledDrift (mind access ε strength h).drift u q s = field access strength u q s := by
  have he (i : Fin 3) : (mind access ε strength h).drift.drive
      (u i) (q i) (mindValue s i) = drive strength (u i) (q i) (mindValue s i) := by
    cases access <;> rfl
  have hR (r : Unit → ℝ) : (mind access ε strength h).drift.residue r =
      if access then r () else 0 := by
    cases access <;> norm_num [mind, baseMind, withDrive,
      A595Carried.Source.withGain, A595Carried.Source.withAttention,
      A595Carried.Source.withOutput, data, A595Carried.Nonidentification.data,
      RationalMind.toInstance, EquationInstance.drift, linearForm_apply]
  have hi : assembledInputs (mind access ε strength h).drift u q s =
      support access strength u q s := by
    funext i
    simp only [assembledInputs, rawInput, he, hR]
    have ht (z : ℝ) : (mind access ε strength h).drift.transform.ψ z = max z 0 := by
      cases access <;> rfl
    rw [ht]
    rfl
  have hg : (mind access ε strength h).drift.gain
      (fun t b ↦ |assembledResidual (mind access ε strength h).drift u s t b|) = gainAt u s := by
    cases access
    all_goals
      change 0 + 1 * (1 + Saturation.ratio
        (|assembledResidual _ u s () 0| + |assembledResidual _ u s () 1|)) = _
      rw [residual_eq, residual_eq]
      simp only [zero_add, one_mul, gainAt]
      all_goals exact hs
  funext c
  rcases c with ⟨i, j⟩ | (i | (⟨i, b, t⟩ | ⟨i, l⟩))
  · dsimp only [assembledDrift, Sum.elim_inl]
    rw [(activity_eq access ε strength h).2.2.2, presence_eq, he, hg]
    dsimp only [field, prediction]
    ring
  · dsimp only [assembledDrift, Sum.elim_inr, Sum.elim_inl]
    rw [(activity_eq access ε strength h).1, (activity_eq access ε strength h).2.1,
      (activity_eq access ε strength h).2.2.1, hi]
    exact one_mul _
  · cases t
    dsimp only [assembledDrift, Sum.elim_inr, Sum.elim_inl]
    rw [presence_eq, eta_eq, response_eq, residual_eq access ε strength h u s hs]
    rfl
  · cases l
    dsimp only [assembledDrift, Sum.elim_inr]
    rw [rate_eq]
    exact one_mul _

end
end MindFormal.A640ImaginedGoal
