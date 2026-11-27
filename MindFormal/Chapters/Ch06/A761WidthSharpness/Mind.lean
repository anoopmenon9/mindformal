import MindFormal.Equations.RationalMind
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

/-! (SE21), the three-content member of 11.11's sharpness example, as an admitted
instance of EQUATIONS. The contents are the two cues `j = 0`, `ℓ = 1` and the sought
content `i = 2`, in the tie order `j, ℓ, i`; one trace rate and one value horizon, both
one; two value components; `ν = σ = 1`, `g = 1/10`, `β = 1/2`, awareness bar `1/5`;
`ψ = [·]₊`, `𝓡 = 0`, `c(r) = r`, constant gain `M = m`, learning rate `η = (m, m)`,
identity response, delivery `κ(u_B) = (u_i, 0)` with primary set `{i}`; attention read
`Y = v₂(1)`, threshold `ι = -1`, refractory `ρ = 2`; action read `O = x`, threshold ten,
action refractory one. The drive reads the content's first value magnitude:
`D(u, q, v) = u + q (1/10 + 20 |v₁(1)| / (1 + |v₁(1)|))`. Every innovation is an
independent constant loading of its own original source: `χ` on the sought activity,
`ς` on every other activity, relation and value coordinate, none on the traces. -/
namespace MindFormal.A761WidthSharpness
noncomputable section
open Set
open scoped NNReal

/-- The coordinates of the member, which also index its original sources. -/
abbrev Coord := CoordinateIndex (Fin 3) 2 Unit Unit
/-- A full state of the member. -/
abbrev State := MindState (Fin 3) 2 Unit Unit

/-- The rational part of (SE21): every constant and function of the member except its
learning rate, gain, drive and noise, which `mind` sets. -/
def data : RationalMind 3 2 Unit Unit Coord where
  horizons := [()]
  rates := [()]
  ν := 1
  σ := 1
  g := 1 / 10
  β := 1 / 2
  η := fun _ ↦ 1
  τ := fun _ ↦ 1
  rate := fun _ ↦ 1
  driveInput := 1
  driveFocus := 1 / 10
  residue := fun _ ↦ 0
  presence := fun _ ↦ 1
  delivery := fun b i ↦ if b = 0 ∧ i = 2 then 1 else 0
  response := fun b b' ↦ if b = b' then 1 else 0
  gainFloor := 1
  gainWeight := fun _ _ ↦ 0
  gainCap := 0
  sensed := {2}
  primary := {2}
  attentionActivity := 0
  attentionValue := fun b _ ↦ if b = 1 then 1 else 0
  outputActivity := 1
  outputValue := fun _ _ ↦ 0
  outputs := fun _ ↦ true
  awarenessBar := 1 / 5
  attentionBar := -1
  actionBar := 10
  pause := fun c ↦ if c then 2 else 1
  loading := fun c j ↦ if c = j then
    (match c with | .inr (.inr (.inr _)) => 0 | _ => 1) else 0
  start := fun _ ↦ 0
  schedule := [⟨1, fun _ ↦ [0], fun _ ↦ 0⟩]

theorem data_admissible : data.Admissible := by decide +kernel

/-- The saturating read of a value magnitude, `|z|/(1+|z|)`. -/
def sat (z : ℝ) : ℝ := |z| / (1 + |z|)

theorem sat_nonneg (z : ℝ) : 0 ≤ sat z := div_nonneg (abs_nonneg z) (by positivity)

theorem sat_lt_one (z : ℝ) : sat z < 1 := by
  unfold sat
  rw [div_lt_one (by positivity)]
  linarith

theorem sat_abs_mono {a b : ℝ} (h : |a| ≤ |b|) : sat a ≤ sat b := by
  unfold sat
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [abs_nonneg a, abs_nonneg b]

theorem sat_lipschitz : LipschitzWith 1 sat := by
  refine LipschitzWith.of_dist_le_mul fun a b ↦ ?_
  simp only [NNReal.coe_one, one_mul, Real.dist_eq]
  have ha := abs_nonneg a
  have hb := abs_nonneg b
  have hd : sat a - sat b = (|a| - |b|) / ((1 + |a|) * (1 + |b|)) := by
    unfold sat
    field_simp
    ring
  rw [hd, abs_div, abs_of_pos (by positivity : (0 : ℝ) < (1 + |a|) * (1 + |b|))]
  have h1 : 1 ≤ (1 + |a|) * (1 + |b|) := by nlinarith
  calc |(|a| - |b|)| / ((1 + |a|) * (1 + |b|)) ≤ |(|a| - |b|)| :=
        div_le_self (abs_nonneg _) h1
    _ ≤ |a - b| := abs_abs_sub_abs_le_abs_sub a b

theorem sat_one : sat 1 = 1 / 2 := by norm_num [sat]

theorem sat_zero : sat 0 = 0 := by norm_num [sat]

/-- (SE21)'s drive, reading the first value component at the horizon:
`D(u, q, v) = u + q (1/10 + 20 |v₁(1)|/(1 + |v₁(1)|))`. -/
def drive (u q : ℝ) (v : Fin 2 → Unit → ℝ) : ℝ := u + q * (1 / 10 + 20 * sat (v 0 ()))

/-- The noise level of each coordinate: `χ` on the sought activity, none on the traces,
`ς` on every other coordinate. -/
def level (χ ς : ℝ) : Coord → ℝ
  | .inr (.inl k) => if k = 2 then χ else ς
  | .inr (.inr (.inr _)) => 0
  | _ => ς

/-- Each coordinate is loaded on its own original source, at its level. -/
def noiseMatrix (χ ς : ℝ) (c j : Coord) : ℝ := if c = j then level χ ς c else 0

/-- The member of (SE21) with gain and learning rate `m`, sought activity noise `χ` and
noise `ς` on every other activity, relation and value coordinate. -/
def mind (m χ ς : ℝ) : EquationInstance 3 2 Unit Unit Coord :=
  { data.toInstance data_admissible 1 with
    η := fun _ ↦ m
    drive := drive
    gain := fun _ ↦ m
    amplitude := fun _ ↦ noiseMatrix χ ς }

theorem drive_branch (q : ℝ) :
    LocallyLipschitz (fun z : ℝ × (Fin 2 → Unit → ℝ) ↦ drive z.1 q z.2) := by
  have h1 : LocallyLipschitz (fun z : ℝ × (Fin 2 → Unit → ℝ) ↦ z.1) :=
    LipschitzWith.prod_fst.locallyLipschitz
  have h2 : LocallyLipschitz (fun z : ℝ × (Fin 2 → Unit → ℝ) ↦ sat (z.2 0 ())) :=
    (sat_lipschitz.comp ((LipschitzWith.eval ()).comp
      ((LipschitzWith.eval 0).comp LipschitzWith.prod_snd))).locallyLipschitz
  have h3 := localLipschitz_real_mul (LocallyLipschitz.const q)
    ((LocallyLipschitz.const (1 / 10 : ℝ)).add (localLipschitz_real_mul
      (LocallyLipschitz.const (20 : ℝ)) h2))
  exact h1.add h3

theorem drive_joint :
    LocallyLipschitz (fun z : ℝ × ℝ × (Fin 2 → Unit → ℝ) ↦ drive z.1 z.2.1 z.2.2) := by
  have h1 : LocallyLipschitz (fun z : ℝ × ℝ × (Fin 2 → Unit → ℝ) ↦ z.1) :=
    LipschitzWith.prod_fst.locallyLipschitz
  have hq : LocallyLipschitz (fun z : ℝ × ℝ × (Fin 2 → Unit → ℝ) ↦ z.2.1) :=
    (LipschitzWith.prod_fst.comp LipschitzWith.prod_snd).locallyLipschitz
  have h2 : LocallyLipschitz (fun z : ℝ × ℝ × (Fin 2 → Unit → ℝ) ↦ sat (z.2.2 0 ())) :=
    (sat_lipschitz.comp ((LipschitzWith.eval ()).comp ((LipschitzWith.eval 0).comp
      (LipschitzWith.prod_snd.comp LipschitzWith.prod_snd)))).locallyLipschitz
  have h3 := localLipschitz_real_mul hq
    ((LocallyLipschitz.const (1 / 10 : ℝ)).add (localLipschitz_real_mul
      (LocallyLipschitz.const (20 : ℝ)) h2))
  exact h1.add h3

theorem drive_bounds {u q : ℝ} (hu : 0 ≤ u) (hq : q ∈ ({0, 1} : Set ℝ))
    (v : Fin 2 → Unit → ℝ) : 0 ≤ drive u q v ∧ drive u q v ≤ u + 21 := by
  have hs := sat_nonneg (v 0 ())
  have hs1 := (sat_lt_one (v 0 ())).le
  rcases hq with rfl | rfl <;> simp only [drive] <;> constructor <;> nlinarith

theorem drive_abs_le {u q : ℝ} (hu : 0 ≤ u) (hq : q ∈ ({0, 1} : Set ℝ))
    (v : Fin 2 → Unit → ℝ) : |drive u q v| ≤ u + 21 := by
  have h := drive_bounds hu hq v
  rw [abs_of_nonneg h.1]
  exact h.2

theorem level_pos {χ ς : ℝ} (hχ : 0 < χ) (hς : 0 < ς) (c : Coord)
    (hc : ∀ i l, c ≠ .inr (.inr (.inr (i, l)))) : 0 < level χ ς c := by
  rcases c with ij | (k | (ibt | il))
  · exact hς
  · change 0 < (if k = 2 then χ else ς)
    split_ifs <;> assumption
  · exact hς
  · exact absurd rfl (hc il.1 il.2)

/-- The member is admitted: every field of EQUATIONS' C1–C3 and the declared signs. -/
theorem mind_admission {m χ ς : ℝ} (hm : 0 < m) (hχ : 0 < χ) (hς : 0 < ς) :
    InstanceAdmission (mind m χ ς) := by
  have A := data.admission data_admissible one_pos
  have hrow (c : Coord) (hc : ∀ i l, c ≠ .inr (.inr (.inr (i, l)))) :
      noiseMatrix χ ς c ≠ 0 := by
    intro h
    have := congrFun h c
    simp only [noiseMatrix, ↓reduceIte, Pi.zero_apply] at this
    exact (level_pos hχ hς c hc).ne' this
  refine { A with
    learning_positive := fun _ ↦ hm
    regular := { A.regular with
      drive := fun q _ ↦ lipschitzOnBalls_of_locallyLipschitz (drive_branch q) _
      gain := lipschitzOnBalls_of_locallyLipschitz (LocallyLipschitz.const m) _
      drive_growth := ⟨21, by norm_num, fun u hu q hq v ↦ ?_⟩
      gain_bound := ⟨m, hm.le, fun _ _ ↦ by
        change |m| ≤ m
        rw [abs_of_pos hm]⟩ }
    drive_bounded_lipschitz := lipschitzOnBalls_of_locallyLipschitz drive_joint _
    drive_nonnegative := fun u hu q hq v ↦ (drive_bounds hu hq v).1
    drive_input_monotone := fun q _ v x _ y _ hxy ↦ by
      change x + q * _ ≤ y + q * _
      linarith
    drive_attended := fun u _ v ↦ by
      change u + 0 * _ < u + 1 * _
      have := sat_nonneg (v 0 ())
      nlinarith
    drive_magnitude_monotone := fun u _ q hq v w hvw ↦ by
      change u + q * (1 / 10 + 20 * sat (v 0 ())) ≤ u + q * (1 / 10 + 20 * sat (w 0 ()))
      have hs := sat_abs_mono (hvw 0 ())
      have hq0 : 0 ≤ q := by rcases hq with rfl | rfl <;> norm_num
      nlinarith
    drive_magnitude_bounded := fun u hu q hq v b t ↦ ⟨u + 21, fun r ↦
      drive_abs_le hu hq _⟩
    drive_zero := fun v ↦ by
      change (0 : ℝ) + 0 * _ = 0
      ring
    gain_positive := fun _ _ ↦ hm
    gain_monotone := fun _ _ _ _ _ ↦ le_rfl
    amplitude_lipschitz := fun _ _ ↦ ⟨0, (LipschitzWith.const _).lipschitzOnWith⟩
    amplitude_growth := primitiveGrowth_of_lipschitz (LipschitzWith.const _) _
    activity_amplitude_bounded := ⟨∑ i : Fin 3, ‖noiseMatrix χ ς (.inr (.inl i))‖,
      fun _ _ i ↦ Finset.single_le_sum
        (f := fun i : Fin 3 ↦ ‖noiseMatrix χ ς (.inr (.inl i))‖)
        (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ i)⟩
    activity_noise_present := fun _ _ i ↦ hrow _ (fun _ _ h ↦ by cases h)
    relation_noise_present := fun _ _ i k ↦ hrow _ (fun _ _ h ↦ by cases h)
    value_noise_present := fun _ _ i t h ↦ by
      have := congrFun (congrFun h 0) (.inr (.inr (.inl (i, 0, t))))
      change noiseMatrix χ ς _ _ = 0 at this
      simp only [noiseMatrix, ↓reduceIte] at this
      exact (level_pos hχ hς (.inr (.inr (.inl (i, 0, t)))) (fun _ _ h ↦ by cases h)).ne' this
    trace_noise_zero := fun _ i l j ↦ by
      change (if _ then _ else _) = (0 : ℝ)
      split_ifs with h
      · subst h; rfl
      · rfl }
  have hb := drive_bounds hu hq v
  change |drive u q v| ≤ 21 * (1 + u + ‖v‖)
  rw [abs_of_nonneg hb.1]
  nlinarith [norm_nonneg v]

end
end MindFormal.A761WidthSharpness
