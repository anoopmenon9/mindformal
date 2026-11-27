/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/
import MindFormal.Example.PageReductions.FlatFamily
import MindFormal.Run.ChapterBundles
import MindFormal.Run.A1029AttentionTiming.DwellLaw
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

/-! Paper 2, attention timing, §4's first corner: a complete admitted two-content mind under
constant (zero) input, every activity, relation and value coordinate loaded on its own independent
source at a positive amplitude, both relation writers, III and D4 live, whose attention read is
the constant one with `α = ι = 0`. Both contents always qualify and the first in the fixed order
is reselected at every release, forever, on every path. -/

namespace MindFormal.A1029AttentionTiming
noncomputable section
open Set MeasureTheory
open scoped NNReal ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*} [Fintype T] [Fintype Λ]
  [Fintype J]

/-- The constant zero world: every input is zero at every time and the world ignores actions. -/
def zeroWorld (I : EquationInstance N n T Λ J) (G : EquationGround Ω J) : ConstructedWorld I G where
  world := fun _ _ _ ↦ 0
  causal := {
    joint := measurable_const
    history_progressive := fun _ ↦ measurable_const
    common_bound := Filter.Eventually.of_forall fun _ _ _ _ _ ↦
      ⟨0, le_rfl, fun _ _ ↦ by simp [strictPastInput]⟩ }
  nonnegative := fun _ _ _ _ _ ↦ by simp [strictPastInput]
  off_sensed := fun _ _ _ _ _ _ _ ↦ by simp [strictPastInput]

/-- Delivery from the first content's input: `κ(u_B) = u_{0}`. -/
def firstChannel : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 1 → ℝ) :=
  LinearMap.pi fun _ ↦ LinearMap.proj 0

/-- The corner's primitive constants: `ν = 1`, `σ = 1`, `g = 1/2`, `β = 1/2`, drive `u + q`,
residue `r` (positive linear), gain one, trace rate one, presence `c(r) = r`, awareness and
attention bars zero, focus pause `ρ`, every nontrace coordinate on its own source at amplitude
`ε`. -/
def lockParameters (ρ ε : ℝ) (hρ : 0 < ρ) (hε : 0 < ε) : PageReductions.Flat.Parameters 2 where
  activity := ⟨1, 1, 1/2, by norm_num, by norm_num, by norm_num, by norm_num⟩
  β := 1/2
  focus := 1
  residue := 1
  gain := 1
  rate := 1
  saturated := false
  κ := firstChannel
  awareness := 0
  attention := 0
  action := 1
  outputs := fun _ ↦ true
  pause := fun c ↦ if c then ρ else 1
  noise := fun _ ↦ ε
  source := id
  β_pos := by norm_num
  β_lt_one := by norm_num
  focus_pos := by norm_num
  gain_pos := by norm_num
  rate_pos := by norm_num
  awareness_nonneg := le_rfl
  pause_pos := fun c ↦ by cases c <;> simp [hρ]
  noise_pos := fun _ ↦ hε
  κ_nonnegative := fun u hu _ ↦ by simpa [firstChannel] using hu 0

/-- The constant attention read `Y ≡ 1`; it satisfies IV's non-strict monotonicity. -/
def constantRead : C(NativeReadState 1 Unit, ℝ) := ⟨fun _ ↦ 1, continuous_const⟩

/-- §4's first corner: the flat instance with the constant attention read. -/
def lockMind (ρ ε : ℝ) (hρ : 0 < ρ) (hε : 0 < ε) :
    EquationInstance 2 1 Unit Unit (PageReductions.Flat.Coord 2) :=
  { PageReductions.Flat.mind (lockParameters ρ ε hρ hε) with
    reads := {
      attention := constantRead
      output := ⟨fun z ↦ z.val.1, continuous_fst.comp continuous_subtype_val⟩
      outputs := fun _ ↦ true
      awarenessBar := 0
      attentionBar := 0
      actionBar := 1 } }

theorem lock_admission (ρ ε : ℝ) (hρ : 0 < ρ) (hε : 0 < ε) :
    InstanceAdmission (lockMind ρ ε hρ hε) := by
  let h := PageReductions.Flat.admission (lockParameters ρ ε hρ hε)
  exact { h with
    attention_bounded_lipschitz := fun _ _ ↦ ⟨0, (LipschitzWith.const 1).lipschitzOnWith⟩
    attention_lipschitz := (LipschitzWith.const 1).locallyLipschitz
    attention_growth := ⟨1, zero_le_one, fun z ↦ by
      change |(1 : ℝ)| ≤ 1 * (1 + ‖z.val‖)
      rw [abs_one, one_mul]; linarith [norm_nonneg z.val]⟩
    attention_activity_monotone := fun _ _ _ _ ↦ le_rfl
    attention_value_monotone := fun _ _ ↦ Or.inl (fun _ _ _ _ _ ↦ le_rfl) }

/-- The corner's constant loading: each nontrace coordinate on its own source, amplitude `ε`. -/
def lockNoise (ρ ε : ℝ) (hρ : 0 < ρ) (hε : 0 < ε) : ConstantInstanceNoise (lockMind ρ ε hρ hε) :=
  ⟨PageReductions.Flat.matrix (lockParameters ρ ε hρ hε), fun _ ↦ rfl⟩

/-- The corner on a completed ground, from any admitted start, under the zero world. -/
def lockExperiment (ρ ε : ℝ) (hρ : 0 < ρ) (hε : 0 < ε)
    (G : EquationGround Ω (PageReductions.Flat.Coord 2)) (hG : CompletedEquationGround G)
    (s₀ : EquationStart G 2 1 Unit Unit) :
    AdmittedExperiment Ω 2 1 Unit Unit (PageReductions.Flat.Coord 2) where
  mind := lockMind ρ ε hρ hε
  admission := lock_admission ρ ε hρ hε
  constant := lockNoise ρ ε hρ hε
  ground := G
  completed := hG
  world := zeroWorld _ G
  start := s₀

/-- The loading is independent and positive: each nontrace coordinate loads only its own source,
at amplitude `ε`; traces carry none. -/
theorem lock_matrix (ρ ε : ℝ) (hρ : 0 < ρ) (hε : 0 < ε) (c j : PageReductions.Flat.Coord 2) :
    (lockNoise ρ ε hρ hε).matrix c j =
      match c with
      | .inr (.inr (.inr _)) => 0
      | _ => if j = c then ε else 0 := by
  rcases c with c | (c | (c | c)) <;> rfl

/-- On every path, content `0` qualifies and wins every open race (all scores equal, tie order). -/
theorem lock_wins (G : PhysicalGlobalData 2 1 Unit Unit)
    (hreads : G.reads = (lockMind 1 1 one_pos one_pos).reads) (s : ℝ) :
    NativeWinner (focusGuard G s) (focusScore G s) 0 := by
  have hx := (G.realPath s).property.1
  refine ⟨?_, fun j _ ↦ ?_, fun j _ _ ↦ Fin.zero_le j⟩
  · rw [focusGuard, focus_guard, hreads]
    simp only [lockMind, constantRead, ContinuousMap.coe_mk, sub_zero, le_min_iff]
    exact ⟨hx 0, zero_le_one⟩
  · rw [focusScore, focus_score, focus_score, hreads]
    simp [lockMind, constantRead]

/-- **The lock.** In §4's first corner, on every path and for every slot `k`, the `k`-th native
focus event selects content `0` at `kρ`. -/
theorem lock_forever (ρ ε : ℝ) (hρ : 0 < ρ) (hε : 0 < ε)
    (G : EquationGround Ω (PageReductions.Flat.Coord 2)) (hG : CompletedEquationGround G)
    (s₀ : EquationStart G 2 1 Unit Unit) (ω : Ω) (k : ℕ) :
    ((lockExperiment ρ ε hρ hε G hG s₀).data.toPhysicalNoiseData.globalData ω).event true k =
      some (k * ρ, 0) := by
  set R := (lockExperiment ρ ε hρ hε G hG s₀).data.toPhysicalNoiseData.globalData ω
  have hreads : R.reads = (lockMind 1 1 one_pos one_pos).reads := rfl
  have hp : R.pause true = ρ := by
    change (lockParameters ρ ε hρ hε).pause true = ρ
    simp [lockParameters]
  have hw := lock_wins R hreads
  set H : ℝ≥0 := (k * ρ).toNNReal
  have hH : (k : ℝ) * ρ ≤ H := Real.le_coe_toNNReal _
  have h0 : ((R.native H true).search 0).event = some (0, 0) :=
    event_of_wins_at (R.native H true) (R.native H true).initial_release H.coe_nonneg (hw 0)
  have hk := reselect (R.native H true) h0 k (fun ℓ _ hℓ ↦ by
    rw [hp]
    refine ⟨le_trans ?_ hH, hw _⟩
    have : (ℓ : ℝ) ≤ k := by exact_mod_cast hℓ
    nlinarith)
  rw [zero_add, zero_add] at hk
  have he := event_of_native R hk
  rwa [hp] at he

/-- The corner's input is constant: zero at every time on every path. -/
theorem lock_input (ρ ε : ℝ) (hρ : 0 < ρ) (hε : 0 < ε)
    (G : EquationGround Ω (PageReductions.Flat.Coord 2)) (hG : CompletedEquationGround G)
    (s₀ : EquationStart G 2 1 Unit Unit) (ω : Ω) (t : ℝ) :
    ((lockExperiment ρ ε hρ hε G hG s₀).data.toPhysicalNoiseData.globalData ω).input t = 0 := by
  unfold PhysicalGlobalData.input
  simp only [PhysicalNoiseData.globalData]
  split_ifs <;> rfl

/-- In the corner the first selection is content `0` at time zero, its dwell count is infinite,
its uninterrupted pulse never ends, and content `1` is never selected. -/
theorem lock_endless (ρ ε : ℝ) (hρ : 0 < ρ) (hε : 0 < ε)
    (G : EquationGround Ω (PageReductions.Flat.Coord 2)) (hG : CompletedEquationGround G)
    (s₀ : EquationStart G 2 1 Unit Unit) (ω : Ω) :
    let R := (lockExperiment ρ ε hρ hε G hG s₀).data.toPhysicalNoiseData.globalData ω
    R.event true 0 = some (0, 0) ∧ dwellCount R 0 0 = ⊤ ∧ pulseDwell R 0 0 = ⊤ ∧
      ∀ k t, R.event true k ≠ some (t, 1) := by
  intro R
  have h0 : R.event true 0 = some (0, 0) := by
    simpa using lock_forever ρ ε hρ hε G hG s₀ ω 0
  have hN : dwellCount R 0 0 = ⊤ := by
    rcases dwellCount_spec R 0 0 with ⟨h, -⟩ | ⟨M, -, -, hf, -⟩
    · exact h
    · exact absurd (lock_wins R rfl _) hf
  refine ⟨h0, hN, ?_, fun k t he ↦ ?_⟩
  · rw [pulseDwell_eq R h0, hN]
    have hne : ENNReal.ofReal (R.pause true) ≠ 0 := by
      rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]; exact R.pause_pos true
    exact ENNReal.mul_top hne
  · rw [lock_forever ρ ε hρ hε G hG s₀ ω k] at he
    exact absurd (Prod.mk.inj (Option.some.inj he)).2 (by decide)

/-- §3's adaptation route: the flat corner with negative linear residue `−χ r`. -/
def residueParameters (χ : ℝ) : PageReductions.Flat.Parameters 2 :=
  { lockParameters 1 1 one_pos one_pos with residue := -χ }

/-- A negative linear residue is admitted: it lies within the locked class. -/
theorem residue_admission (χ : ℝ) :
    InstanceAdmission (PageReductions.Flat.mind (residueParameters χ)) :=
  PageReductions.Flat.admission _

theorem residue_form (χ : ℝ) :
    (∀ r, (PageReductions.Flat.mind (residueParameters χ)).drift.residue r = -χ * r ()) ∧
      ∀ u q v, (PageReductions.Flat.mind (residueParameters χ)).drift.drive u q v = u + 1 * q :=
  ⟨fun _ ↦ rfl, fun _ _ _ ↦ rfl⟩

end
end MindFormal.A1029AttentionTiming
