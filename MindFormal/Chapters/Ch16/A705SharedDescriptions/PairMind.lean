import MindFormal.Equations.RationalMind

set_option linter.style.header false
set_option linter.style.longLine false

/-! 19.29 part 6: the two unlike minds of the acquired two-bit stream, as admitted rational
data. Each mind has three sensed contents: `0` its own private cue, `1` the content on which
the partner's returned act arrives, and `2` the answer content, which no input names. Both
first two contents are primary and are output ports; two value kinds with unequal rates,
`(1,2)` for the first mind and `(2,1)` for the second; one horizon and one trace rate;
nonconstant bounded gain; a positive focus effect; both native clocks, with unequal attention
refractory periods; every link, activity and value coordinate loads its own one of the 36
original sources (the first mind sources `0–17`, the second `18–35`); traces none. -/

namespace MindFormal.A705SharedDescriptions
noncomputable section
open Set RationalMind
open scoped NNReal

/-- The own source of each noisy coordinate of one mind: links `0–8`, activities
`9–11`, values `12–17`; traces have none. -/
def pairSource : CoordinateIndex (Fin 3) 2 Unit Unit → Option (Fin 18)
  | .inl (i, j) => some ⟨3 * i.val + j.val, by omega⟩
  | .inr (.inl i) => some ⟨9 + i.val, by omega⟩
  | .inr (.inr (.inl (i, b, _))) => some ⟨12 + 2 * i.val + b.val, by omega⟩
  | .inr (.inr (.inr _)) => none

/-- Mind `k`'s unit loading of its coordinates on the 36 sources. -/
def pairLoading (k : Bool) (c : CoordinateIndex (Fin 3) 2 Unit Unit) (j : Fin 36) : ℚ :=
  match pairSource c with
  | some s => if j.val = s.val + (if k then 18 else 0) then 1 else 0
  | none => 0

/-- Mind `k` of the pair (`false` the first, `true` the second). -/
def pairData (k : Bool) : RationalMind 3 2 Unit Unit (Fin 36) where
  horizons := [()]
  rates := [()]
  ν := 4
  σ := 1
  g := 13 / 100000
  β := 1 / 2
  η := fun b ↦ if k then (if b = 0 then 2 else 1) else (if b = 0 then 1 else 2)
  τ := fun _ ↦ 1
  rate := fun _ ↦ 8
  driveInput := 1
  driveFocus := 1 / 10 ^ 8
  residue := fun _ ↦ 0
  presence := fun _ ↦ 1
  delivery := fun b i ↦ if b.val = i.val then 1 / 10 else 0
  response := fun b b' ↦ if b = b' then 1 else 0
  gainFloor := 1
  gainWeight := fun _ _ ↦ 1 / 1000
  gainCap := 1
  sensed := Finset.univ
  primary := {0, 1}
  attentionActivity := 1
  attentionValue := fun _ _ ↦ 0
  outputActivity := 1
  outputValue := fun _ _ ↦ 0
  outputs := fun i ↦ decide (i.val < 2)
  awarenessBar := 1 / 100000
  attentionBar := 1 / 100
  actionBar := 7 / 200
  pause := fun c ↦ if c then (if k then 1 / 5 else 1 / 10) else 100
  loading := pairLoading k
  start := fun _ ↦ 0
  schedule := []

theorem pairData_admissible (k : Bool) : (pairData k).Admissible := by
  cases k <;> decide +kernel

/-- The two minds are unlike: their value rates differ. -/
theorem pairData_unlike : pairData false ≠ pairData true := by
  intro h
  have := congrArg (fun D : RationalMind 3 2 Unit Unit (Fin 36) ↦ D.η 0) h
  norm_num [pairData] at this

/-- Mind `k`'s admitted instance at original noise size `e`. -/
abbrev pairMind (k : Bool) (e : ℝ) : EquationInstance 3 2 Unit Unit (Fin 36) :=
  (pairData k).toInstance (pairData_admissible k) e

/-- Mind `k`'s complete drift. -/
abbrev pairDrift (k : Bool) : MindDriftData (Fin 3) 2 Unit Unit :=
  (pairMind k 0).drift

theorem pairMind_drift (k : Bool) (e : ℝ) : (pairMind k e).drift = pairDrift k := rfl

theorem pair_nu (k : Bool) : (pairDrift k).activity.ν = 4 := by
  change ((4 : ℚ) : ℝ) = 4; norm_num

theorem pair_sigma (k : Bool) : (pairDrift k).activity.σ = 1 := by
  change ((1 : ℚ) : ℝ) = 1; norm_num

theorem pair_g (k : Bool) : (pairDrift k).activity.g = 13 / 100000 := by
  change ((13 / 100000 : ℚ) : ℝ) = 13 / 100000; norm_num

theorem pair_beta (k : Bool) : (pairDrift k).β = 1 / 2 := by
  change ((1 / 2 : ℚ) : ℝ) = 1 / 2; norm_num

theorem pair_rate (k : Bool) (l : Unit) : (pairDrift k).rate l = 8 := by
  change ((8 : ℚ) : ℝ) = 8; norm_num

theorem pair_drive (k : Bool) (u q : ℝ) (v : Fin 2 → Unit → ℝ) :
    (pairDrift k).drive u q v = u + q / 10 ^ 8 := by
  change ((1 : ℚ) : ℝ) * u + ((1 / 10 ^ 8 : ℚ) : ℝ) * q = _
  push_cast; ring

theorem pair_residue (k : Bool) (r : Unit → ℝ) : (pairDrift k).residue r = 0 := by
  change ∑ l : Unit, ((0 : ℚ) : ℝ) * r l = 0
  simp

theorem pair_presence (k : Bool) (r : Unit → ℝ) : (pairDrift k).presence r = r () := by
  change ∑ l : Unit, ((1 : ℚ) : ℝ) * r l = r ()
  simp

theorem pair_psi (k : Bool) (z : ℝ) : (pairDrift k).transform.ψ z = max z 0 := rfl

theorem pair_gain (k : Bool) (z : Unit → Fin 2 → ℝ) (hz : 0 ≤ z) :
    1 ≤ (pairDrift k).gain z ∧ (pairDrift k).gain z ≤ 1002 / 1000 := by
  change 1 ≤ ((1 : ℚ) : ℝ) + ∑ t : Unit, ∑ b : Fin 2,
    ((1 / 1000 : ℚ) : ℝ) * min (z t b) ((1 : ℚ) : ℝ) ∧
    ((1 : ℚ) : ℝ) + ∑ t : Unit, ∑ b : Fin 2,
    ((1 / 1000 : ℚ) : ℝ) * min (z t b) ((1 : ℚ) : ℝ) ≤ _
  simp only [Fin.sum_univ_two, Finset.univ_unique, Finset.sum_singleton]
  have h0 := hz () 0
  have h1 := hz () 1
  simp only [Pi.zero_apply] at h0 h1
  have a0 : 0 ≤ min (z () 0) 1 := le_min h0 zero_le_one
  have a1 : 0 ≤ min (z () 1) 1 := le_min h1 zero_le_one
  have b0 : min (z () 0) 1 ≤ 1 := min_le_right _ _
  have b1 : min (z () 1) 1 ≤ 1 := min_le_right _ _
  push_cast
  constructor <;> nlinarith

end
end MindFormal.A705SharedDescriptions
