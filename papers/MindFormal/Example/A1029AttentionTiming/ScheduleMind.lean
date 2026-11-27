/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/
import MindFormal.Example.A1029AttentionTiming.ScheduleReadout
import MindFormal.Example.A1029AttentionTiming.Lock
import MindFormal.Example.PageReductions.LoadedBit
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

/-! Paper 2, attention timing, §7: the finite native schedule construction (22)–(26). `k + 2`
contents, two value elements, one horizon `τ = 1`, one trace of rate one, the cubic presence with
its plateau `c = 1` above trace one, a learning rate `η = 1/(4N²H)`, identity response, drive
`u + q`, positive linear residue, both relation writers at `β = 1/2` with gain one, zero world;
every activity, relation and value coordinate loaded on its own source at a positive amplitude.
The attention read is (24) for the prescribed winner word; nothing reads a time, index or
selection history. -/

namespace MindFormal.A1029AttentionTiming
noncomputable section
open Set MeasureTheory
open scoped NNReal

/-- The schedule's data: `k + 2` contents, `ms + 1` releases `0, ρ, …, ms ρ`, the prescribed
winners, and positive amplitudes for the activity and value innovations. -/
structure Schedule where
  k : ℕ
  ms : ℕ
  ms_pos : 1 ≤ ms
  word : Fin (ms + 1) → Fin (k + 2)
  ρ : ℝ
  ρ_pos : 0 < ρ
  α : ℝ
  α_nonneg : 0 ≤ α
  Gx : ℝ
  Gv : ℝ
  Gx_pos : 0 < Gx
  Gv_pos : 0 < Gv

namespace Schedule

variable (S : Schedule)

/-- `N_C = k + 2`. -/
def count : ℝ := (S.k : ℝ) + 2

/-- `H = ms ρ`. -/
def horizon : ℝ := S.ms * S.ρ

/-- The offsets `d_i = i − (N_C − 1)/2`: distinct, summing to zero. -/
def offset (i : Fin (S.k + 2)) : ℝ := (i : ℝ) - (S.count - 1) / 2

/-- `V = N_C`. -/
def depth : ℝ := S.count

/-- The learning rate `η = 1/(4N_C²H)`. -/
def learning : ℝ := 1 / (4 * S.count ^ 2 * S.horizon)

/-- (22): the common translation `z(t) = V(1 − e^{−N_C η t})`. -/
def shift (t : ℝ) : ℝ := S.depth * (1 - Real.exp (-(S.count * S.learning) * t))

/-- (22): the deterministic value reference. -/
def refValue (i : Fin (S.k + 2)) (t : ℝ) : Fin 2 → ℝ :=
  ![-S.depth + S.offset i + S.shift t, -S.depth - S.offset i + S.shift t]

/-- (23): the data points. -/
def point (q : Fin (S.k + 2) × Fin (S.ms + 1)) : Fin 2 → ℝ := S.refValue q.1 (q.2 * S.ρ)

/-- (23): the assigned scores `−3m + 1[i = w_m]`. -/
def score (q : Fin (S.k + 2) × Fin (S.ms + 1)) : ℝ :=
  -3 * (q.2 : ℝ) + if q.1 = S.word q.2 then 1 else 0

/-- (24)'s readout for this word. -/
def read : C(NativeReadState 2 Unit, ℝ) := scheduleRead S.point S.score

/-- `L_Y` for this word. -/
def lip : ℝ := readConst S.point S.score

/-- The threshold `ι = −3 ms − 1`. -/
def bar : ℝ := -3 * S.ms - 1

theorem count_ge : 2 ≤ S.count := by unfold count; have := Nat.cast_nonneg (α := ℝ) S.k; linarith

theorem horizon_pos : 0 < S.horizon := by
  unfold horizon
  have : (1 : ℝ) ≤ S.ms := by exact_mod_cast S.ms_pos
  have := S.ρ_pos
  positivity

theorem learning_pos : 0 < S.learning := by
  unfold learning; have := S.count_ge; have := S.horizon_pos; positivity

theorem shift_nonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ S.shift t := by
  unfold shift depth
  have := S.count_ge
  have hl := S.learning_pos
  have hp : 0 ≤ S.count * S.learning * t :=
    mul_nonneg (mul_nonneg (by linarith) hl.le) ht
  have : Real.exp (-(S.count * S.learning) * t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  nlinarith

theorem shift_small {t : ℝ} (htH : t ≤ S.horizon) : S.shift t ≤ 1 / 4 := by
  unfold shift depth
  have hc := S.count_ge
  have hl := S.learning_pos
  have hH := S.horizon_pos
  have hx : 1 - Real.exp (-(S.count * S.learning) * t) ≤ S.count * S.learning * t := by
    linarith [Real.add_one_le_exp (-(S.count * S.learning) * t)]
  have hval : S.count * (S.count * S.learning * t) ≤ 1 / 4 := by
    unfold learning
    rw [show S.count * (S.count * (1 / (4 * S.count ^ 2 * S.horizon)) * t) =
      t / (4 * S.horizon) by field_simp]
    rw [div_le_iff₀ (by positivity)]
    linarith
  nlinarith

theorem shift_strictMono : StrictMono S.shift := by
  intro a b hab
  unfold shift depth
  have hc := S.count_ge
  have hl := S.learning_pos
  have : Real.exp (-(S.count * S.learning) * b) < Real.exp (-(S.count * S.learning) * a) :=
    Real.exp_lt_exp.mpr (by
      have := mul_pos (mul_pos (by linarith : (0 : ℝ) < S.count) hl) (sub_pos.mpr hab)
      nlinarith)
  nlinarith

theorem offset_sep {i j : Fin (S.k + 2)} (h : i ≠ j) : 1 ≤ |S.offset j - S.offset i| := by
  unfold offset
  have hne : (i : ℕ) ≠ (j : ℕ) := fun he ↦ h (Fin.ext he)
  rw [show (j : ℝ) - (S.count - 1) / 2 - ((i : ℝ) - (S.count - 1) / 2) = (j : ℝ) - (i : ℝ) by
    ring]
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · have : (i : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast hlt
    rw [abs_of_pos (by linarith)]; linarith
  · have : (j : ℝ) + 1 ≤ (i : ℝ) := by exact_mod_cast hlt
    rw [abs_of_neg (by linarith)]; linarith

theorem release_le {m : Fin (S.ms + 1)} : (m : ℝ) * S.ρ ≤ S.horizon := by
  unfold horizon
  have : (m : ℝ) ≤ S.ms := by exact_mod_cast Nat.lt_succ_iff.mp m.2
  exact mul_le_mul_of_nonneg_right this S.ρ_pos.le

/-- Every higher-scored datum has a positive coordinate deficit (the incomparability of (22)). -/
theorem point_deficit (q q' : Fin (S.k + 2) × Fin (S.ms + 1)) (h : S.score q' < S.score q) :
    0 < deficit (S.point q') (S.point q) := by
  obtain ⟨i, m⟩ := q
  obtain ⟨j, m'⟩ := q'
  have hm : 0 ≤ (m : ℝ) * S.ρ := mul_nonneg (Nat.cast_nonneg _) S.ρ_pos.le
  have hm' : 0 ≤ (m' : ℝ) * S.ρ := mul_nonneg (Nat.cast_nonneg _) S.ρ_pos.le
  have hz := S.shift_nonneg hm
  have hz' := S.shift_nonneg hm'
  have hzs := S.shift_small (S.release_le (m := m))
  have hzs' := S.shift_small (S.release_le (m := m'))
  unfold deficit point refValue
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  by_cases hij : i = j
  · subst hij
    have hmm : m < m' := by
      by_contra hn
      push Not at hn
      unfold score at h
      simp only at h
      rcases eq_or_lt_of_le hn with he | hlt
      · rw [he] at h; exact lt_irrefl _ h
      · have : (m' : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hlt
        split_ifs at h <;> linarith
    have hz'' : S.shift ((m : ℝ) * S.ρ) < S.shift ((m' : ℝ) * S.ρ) :=
      S.shift_strictMono (mul_lt_mul_of_pos_right (by exact_mod_cast hmm) S.ρ_pos)
    have h1 : 0 < max (-S.depth + S.offset i + S.shift ((m' : ℝ) * S.ρ) -
        (-S.depth + S.offset i + S.shift ((m : ℝ) * S.ρ))) 0 :=
      lt_max_of_lt_left (by linarith)
    exact add_pos_of_pos_of_nonneg h1 (le_max_right _ _)
  · have hsep := S.offset_sep hij
    rcases le_abs'.mp hsep with hneg | hpos
    · refine add_pos_of_nonneg_of_pos (le_max_right _ _) (lt_max_of_lt_left ?_)
      linarith
    · exact add_pos_of_pos_of_nonneg (lt_max_of_lt_left (by linarith)) (le_max_right _ _)

theorem readPair_mk (x : ℝ) (w : Fin 2 → Unit → ℝ) (h : 0 ≤ x) :
    readPair ⟨(x, w), h⟩ = fun d ↦ w d () := rfl

/-- The value pair read from a state with value elements `v`. -/
theorem readPair_update (v : Fin 2 → Unit → ℝ) (b : Fin 2) (t : Unit) (r : ℝ) :
    (fun d ↦ Function.update v b (Function.update (v b) t r) d ()) =
      Function.update (fun d ↦ v d ()) b r := by
  funext d
  by_cases hd : d = b
  · subst hd; simp
  · simp [Function.update_of_ne hd]

/-- The checked primitive parameters (12-style): `ν = 1`, `σ = 2`, `g = 1/2`, `β = 1/2`, drive
`u + q`, residue `r`, gain one, trace rate one, delivery zero, awareness bar `α`, threshold `ι`,
focus pause `ρ`; activity amplitude `G_x`, value amplitude `G_v`, relation amplitude one. -/
def parameters : PageReductions.NativeBit.Parameters (S.k + 2) where
  activity := ⟨1, 2, 1/2, by norm_num, by norm_num, by norm_num, by norm_num⟩
  β := 1/2
  focus := 1
  residue := 1
  gain := 1
  rate := 1
  saturated := true
  κ := 0
  awareness := S.α
  attention := S.bar
  action := 1
  outputs := fun _ ↦ true
  pause := fun c ↦ if c then S.ρ else 1
  noise := fun c ↦ match c with
    | .inr (.inl _) => S.Gx
    | .inr (.inr (.inl _)) => S.Gv
    | _ => 1
  source := id
  β_pos := by norm_num
  β_lt_one := by norm_num
  focus_pos := by norm_num
  gain_pos := by norm_num
  rate_pos := by norm_num
  awareness_nonneg := S.α_nonneg
  pause_pos := fun c ↦ by cases c <;> simp [S.ρ_pos]
  noise_pos := fun c ↦ by
    rcases c with _ | (_ | (_ | _))
    · norm_num
    · exact S.Gx_pos
    · exact S.Gv_pos
    · norm_num
  κ_nonnegative := fun _ _ _ ↦ le_rfl

/-- The construction's instance. -/
def mind : EquationInstance (S.k + 2) 2 Unit Unit (PageReductions.NativeBit.Coord (S.k + 2)) :=
  { PageReductions.NativeBit.mind S.parameters with
    presence := PageReductions.SmoothPresence.presence
    η := fun _ ↦ S.learning
    reads := {
      attention := S.read
      output := (PageReductions.NativeBit.mind S.parameters).reads.output
      outputs := fun _ ↦ true
      awarenessBar := S.α
      attentionBar := S.bar
      actionBar := 1 } }

theorem read_growth : ∃ K : ℝ, 0 ≤ K ∧ ∀ z : NativeReadState 2 Unit,
    |S.read z| ≤ K * (1 + ‖z.val‖) := by
  set L := (2 * S.lip).toNNReal
  have hL : LipschitzWith L S.read := scheduleRead_lipschitz S.point S.score
  let z0 : NativeReadState 2 Unit := ⟨(0, 0), le_rfl⟩
  refine ⟨max |S.read z0| L, le_trans (abs_nonneg _) (le_max_left _ _), fun z ↦ ?_⟩
  have hd : dist (S.read z) (S.read z0) ≤ L * dist z z0 := hL.dist_le_mul z z0
  have hz : dist z z0 = ‖z.val‖ := by
    change dist z.val z0.val = _
    rw [show z0.val = 0 from rfl, dist_zero_right]
  rw [hz, Real.dist_eq] at hd
  have h1 := abs_sub_abs_le_abs_sub (S.read z) (S.read z0)
  have hm1 := le_max_left |S.read z0| (L : ℝ)
  have hm2 := le_max_right |S.read z0| (L : ℝ)
  have hn := norm_nonneg z.val
  nlinarith

theorem admission : InstanceAdmission S.mind := by
  have h := PageReductions.NativeBit.admission S.parameters
  have hL := scheduleRead_lipschitz S.point S.score
  exact { h with
    regular := { PageReductions.NativeBit.regular S.parameters with
      presence := admitted_lipschitz_on_balls PageReductions.SmoothPresence.presence_lipschitz _ }
    learning_positive := fun _ ↦ S.learning_pos
    presence_differentiable := fun r _ ↦
      (PageReductions.SmoothPresence.presence_deriv r).differentiableAt.differentiableWithinAt
    presence_derivative_lipschitz := PageReductions.SmoothPresence.derivative_regular
    presence_growth := PageReductions.SmoothPresence.presence_growth
    presence_nonnegative := PageReductions.SmoothPresence.presence_order.1
    presence_monotone := PageReductions.SmoothPresence.presence_order.2.1
    presence_zero := PageReductions.SmoothPresence.presence_order.2.2
    attention_bounded_lipschitz := fun _ _ ↦ ⟨_, hL.lipschitzOnWith⟩
    attention_lipschitz := hL.locallyLipschitz
    attention_growth := S.read_growth
    attention_activity_monotone := fun v x y _ ↦ le_of_eq rfl
    attention_value_monotone := fun b t ↦ Or.inr fun x v r r' hrr ↦ by
      simp only [Schedule.mind, Schedule.read, scheduleRead, ContinuousMap.coe_mk, readPair_mk]
      apply readValue_anti
      intro d
      by_cases hd : d = b
      · subst hd; simp [hrr]
      · simp [Function.update_of_ne hd] }

/-- The construction's constant loading. -/
def noise : ConstantInstanceNoise S.mind :=
  ⟨PageReductions.NativeBit.matrix S.parameters, fun _ ↦ rfl⟩

/-- The prepared start: activities `(α + 1)e^H`, zero relations, values on (22) at time zero,
traces `e^H + 1` (above the plateau through `H`). -/
def startState : MindState (Fin (S.k + 2)) 2 Unit Unit
  | .inl _ => 0
  | .inr (.inl _) => (S.α + 1) * Real.exp S.horizon
  | .inr (.inr (.inl (i, d, _))) => S.refValue i 0 d
  | .inr (.inr (.inr _)) => Real.exp S.horizon + 1

theorem startState_physical : PhysicalMindState S.startState := by
  refine ⟨fun i ↦ ?_, fun i l ↦ ?_⟩
  · change 0 ≤ (S.α + 1) * Real.exp S.horizon
    have := S.α_nonneg; positivity
  · change 0 ≤ Real.exp S.horizon + 1
    positivity

/-- The construction on a completed ground, under the zero world. -/
def experiment {Ω : Type*} [MeasurableSpace Ω]
    (G : EquationGround Ω (PageReductions.NativeBit.Coord (S.k + 2)))
    (hG : CompletedEquationGround G) :
    AdmittedExperiment Ω (S.k + 2) 2 Unit Unit (PageReductions.NativeBit.Coord (S.k + 2)) where
  mind := S.mind
  admission := S.admission
  constant := S.noise
  ground := G
  completed := hG
  world := zeroWorld _ G
  start := ⟨fun _ ↦ ⟨S.startState, S.startState_physical⟩, measurable_const⟩

end Schedule

end
end MindFormal.A1029AttentionTiming
