import MindFormal.Run.RationalEnclosure
set_option linter.style.header false
set_option linter.style.whitespace false
set_option synthInstance.maxSize 4096

/-!
11.13 paragraph 6: the two-group member as rational data. Four contents in two groups, {0,1} and
{2,3}; one trace and one value horizon; ψ = [z]₊, R = 0, c(r) = r, D(u,q,v) = u + q, M = 10⁻⁶,
β = 1/2, σ = ν = λ = 1, g = 1/20, α = 1/100, Y = O = x, ι = 1/10, ω = 2, ρ = 2 (action refractory
time 1), value rate 1/10, identity response, no primary delivery, no world input; twenty-four
independent innovations, one for each relation, activity and value coordinate. Within each group
the two directed off-diagonal links are one, every other link zero. Two starting conditions of
the one instance: in `dormantA` content 0 has activity and trace 1/2, in `dormantB` content 2 does;
every other activity, trace and value is zero. Each schedule holds IV's first focus, on the active
content, through the unit horizon.
-/

namespace MindFormal
open RationalMind

/-- 11.13: the within-group links: W₀₁ = W₁₀ = W₂₃ = W₃₂ = 1. -/
def dormantLink (i k : Fin 4) : ℚ :=
  if (i = 0 ∧ k = 1) ∨ (i = 1 ∧ k = 0) ∨ (i = 2 ∧ k = 3) ∨ (i = 3 ∧ k = 2) then 1 else 0

/-- 11.13: a start with content a active (activity and trace 1/2), the within-group links, every
other coordinate zero. -/
def dormantStart (a : Fin 4) : CoordinateIndex (Fin 4) 1 (Fin 1) (Fin 1) → ℚ
  | .inl (i, k) => dormantLink i k
  | .inr (.inl i) => if i = a then 1/2 else 0
  | .inr (.inr (.inl _)) => 0
  | .inr (.inr (.inr (i, _))) => if i = a then 1/2 else 0

/-- 11.13: one independent source for each relation, activity and value coordinate. -/
def dormantLoading : CoordinateIndex (Fin 4) 1 (Fin 1) (Fin 1) → Fin 24 → ℚ
  | .inl (i, k) => fun j ↦ if j.val = 4 * i.val + k.val then 1 else 0
  | .inr (.inl i) => fun j ↦ if j.val = 16 + i.val then 1 else 0
  | .inr (.inr (.inl (i, _, _))) => fun j ↦ if j.val = 20 + i.val then 1 else 0
  | .inr (.inr (.inr _)) => fun _ ↦ 0

/-- 11.13 paragraph 6: the two-group member with content a active and IV's first focus on it for
the unit horizon. -/
def dormantRational (a : Fin 4) : RationalMind 4 1 (Fin 1) (Fin 1) (Fin 24) where
  horizons := [0]
  rates := [0]
  ν := 1
  σ := 1
  g := 1/20
  β := 1/2
  η := fun _ ↦ 1/10
  τ := fun _ ↦ 1
  rate := fun _ ↦ 1
  driveInput := 1
  driveFocus := 1
  residue := fun _ ↦ 0
  presence := fun _ ↦ 1
  delivery := fun _ _ ↦ 0
  response := fun _ _ ↦ 1
  gainFloor := 1/1000000
  gainWeight := fun _ _ ↦ 0
  gainCap := 0
  sensed := Finset.univ
  primary := ∅
  attentionActivity := 1
  attentionValue := fun _ _ ↦ 0
  outputActivity := 1
  outputValue := fun _ _ ↦ 0
  outputs := fun _ ↦ true
  awarenessBar := 1/100
  attentionBar := 1/10
  actionBar := 2
  pause := fun c ↦ if c then 2 else 1
  loading := dormantLoading
  start := dormantStart a
  schedule := [⟨1, fun _ ↦ [], fun i ↦ if i = a then 1 else 0⟩]

/-- 11.13: the start with group {0,1} active. -/
abbrev dormantA : RationalMind 4 1 (Fin 1) (Fin 1) (Fin 24) := dormantRational 0

/-- 11.13: the start with group {2,3} active. -/
abbrev dormantB : RationalMind 4 1 (Fin 1) (Fin 1) (Fin 24) := dormantRational 2

/-- 02.12: both data are admissible, decided by the kernel. -/
theorem dormant_admissible (a : Fin 4) : (dormantRational a).Admissible := by
  fin_cases a <;> decide +kernel

/-- 02.20: both data are well posed, decided by the kernel. -/
theorem dormant_wellPosed (a : Fin 4) : (dormantRational a).WellPosed := by
  fin_cases a <;> decide +kernel

end MindFormal
