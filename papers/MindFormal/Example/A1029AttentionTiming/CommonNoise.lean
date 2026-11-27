/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/
import MindFormal.Example.PageReductions.NativeBitFamily
import MindFormal.Example.A1029AttentionTiming.Lock
import MindFormal.Run.A1029AttentionTiming.CommonLock
import MindFormal.Run.A1029AttentionTiming.Margins
import MindFormal.Run.A1029AttentionTiming.Departure
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

/-! Paper 2, attention timing, §4's second corner: a complete admitted two-content mind with the
activity read `Y = x`, `α = ι = 0`, the bounded transform `ψ(z) = [z]₊/(1 + [z]₊)`, `σ = 3` and
`g = 1/2`, under the zero world, every activity, relation and value coordinate carrying a
positive constant innovation, the two activity coordinates on one common source. Every share is
below `1/3`, so both targets are zero whatever the links and values do; equal entering activities
then have identical reflected paths, and the tie order reselects content `0` forever. -/

namespace MindFormal.A1029AttentionTiming
noncomputable section
open Set MeasureTheory
open scoped NNReal ENNReal
attribute [local instance] Classical.decEq Classical.propDecidable

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The common source: content `1`'s activity coordinate loads content `0`'s source; every other
coordinate loads its own. -/
def commonSource (c : PageReductions.NativeBit.Coord 2) : PageReductions.NativeBit.Coord 2 :=
  if c = .inr (.inl 1) then .inr (.inl 0) else c

/-- The corner's primitive constants: `ν = 1`, `σ = 3`, `g = 1/2`, `β = 1/2`, drive `u + q`,
positive linear residue `r`, gain one, trace rate one, presence `c(r) = r`, identity delivery,
awareness and attention bars zero, focus pause `ρ`, every nontrace coordinate at amplitude `ε`. -/
def commonParameters (ρ ε : ℝ) (hρ : 0 < ρ) (hε : 0 < ε) :
    PageReductions.NativeBit.Parameters 2 where
  activity := ⟨1, 3, 1 / 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
  β := 1 / 2
  focus := 1
  residue := 1
  gain := 1
  rate := 1
  saturated := false
  κ := LinearMap.id
  awareness := 0
  attention := 0
  action := 1
  outputs := fun _ ↦ true
  pause := fun c ↦ if c then ρ else 1
  noise := fun _ ↦ ε
  source := commonSource
  β_pos := by norm_num
  β_lt_one := by norm_num
  focus_pos := by norm_num
  gain_pos := by norm_num
  rate_pos := by norm_num
  awareness_nonneg := le_rfl
  pause_pos := fun c ↦ by cases c <;> simp [hρ]
  noise_pos := fun _ ↦ hε
  κ_nonnegative := fun _ hu ↦ hu

/-- §4's second corner. -/
abbrev commonMind (ρ ε : ℝ) (hρ : 0 < ρ) (hε : 0 < ε) :
    EquationInstance 2 2 Unit Unit (PageReductions.NativeBit.Coord 2) :=
  PageReductions.NativeBit.mind (commonParameters ρ ε hρ hε)

/-- The corner on a completed ground, from any admitted start, under the zero world. -/
def commonExperiment (ρ ε : ℝ) (hρ : 0 < ρ) (hε : 0 < ε)
    (G : EquationGround Ω (PageReductions.NativeBit.Coord 2)) (hG : CompletedEquationGround G)
    (s₀ : EquationStart G 2 2 Unit Unit) :
    AdmittedExperiment Ω 2 2 Unit Unit (PageReductions.NativeBit.Coord 2) where
  mind := commonMind ρ ε hρ hε
  admission := PageReductions.NativeBit.admission _
  constant := PageReductions.NativeBit.constantNoise _
  ground := G
  completed := hG
  world := zeroWorld _ G
  start := s₀

/-- Every nontrace coordinate carries amplitude `ε` on its source; both activity coordinates on
content `0`'s. -/
theorem common_matrix (ρ ε : ℝ) (hρ : 0 < ρ) (hε : 0 < ε) (c j : PageReductions.NativeBit.Coord 2) :
    (PageReductions.NativeBit.constantNoise (commonParameters ρ ε hρ hε)).matrix c j =
      match c with
      | .inr (.inr (.inr _)) => 0
      | _ => if j = commonSource c then ε else 0 := by
  rcases c with c | (c | (c | c)) <;> rfl

/-- Both targets are zero on every run, whatever the links and values do. -/
theorem common_target (ρ ε : ℝ) (hρ : 0 < ρ) (hε : 0 < ε)
    (G : EquationGround Ω (PageReductions.NativeBit.Coord 2)) (hG : CompletedEquationGround G)
    (s₀ : EquationStart G 2 2 Unit Unit) (ω : Ω) (i : Fin 2) (s : ℝ) :
    ((commonExperiment ρ ε hρ hε G hG s₀).data.toPhysicalNoiseData.globalData ω).target i s =
      0 := by
  set R := (commonExperiment ρ ε hρ hε G hG s₀).data.toPhysicalNoiseData.globalData ω
  unfold PhysicalGlobalData.target normalizedTarget
  set Jv := assembledInputs R.data (R.input s) (R.pulse s) (R.state s)
  have hJ : ∀ k, 0 ≤ Jv k ∧ Jv k < 1 := fun k ↦ Saturation.ratio_bounds (le_max_right _ 0)
  have hσ : R.data.activity.σ = 3 := rfl
  have hg : R.data.activity.g = 1 / 2 := rfl
  rw [hσ, hg]
  apply max_eq_right
  have hpool : 3 ≤ pool 3 Jv := by
    unfold pool
    have := Finset.sum_nonneg fun k (_ : k ∈ Finset.univ) ↦ (hJ k).1
    linarith
  have hlt : Jv i / pool 3 Jv < 1 / 2 := by
    rw [div_lt_iff₀ (by linarith)]
    linarith [(hJ i).2]
  linarith

/-- The two activity coordinates share one innovation on every path. -/
theorem common_driver (ρ ε : ℝ) (hρ : 0 < ρ) (hε : 0 < ε)
    (G : EquationGround Ω (PageReductions.NativeBit.Coord 2)) (hG : CompletedEquationGround G)
    (s₀ : EquationStart G 2 2 Unit Unit) (ω : Ω) (t : ℝ≥0) :
    ((commonExperiment ρ ε hρ hε G hG s₀).data.toPhysicalNoiseData.globalData ω).driver t
        (.inr (.inl 1)) =
      ((commonExperiment ρ ε hρ hε G hG s₀).data.toPhysicalNoiseData.globalData ω).driver t
        (.inr (.inl 0)) := by
  set E := commonExperiment ρ ε hρ hε G hG s₀
  by_cases hg : E.data.toPhysicalNoiseData.Good ω
  · rw [admitted_driver E hg, admitted_driver E hg]
    unfold loadedSum
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    congr 1
  · change (if hz : E.data.toPhysicalNoiseData.Good ω then
        (⟨fun t ↦ E.data.toPhysicalNoiseData.driver.path t ω, hz.1⟩ :
          C(ℝ≥0, MindState (Fin 2) 2 Unit Unit)) else 0) t _ =
      (if hz : E.data.toPhysicalNoiseData.Good ω then
        (⟨fun t ↦ E.data.toPhysicalNoiseData.driver.path t ω, hz.1⟩ :
          C(ℝ≥0, MindState (Fin 2) 2 Unit Unit)) else 0) t _
    rw [dite_eq_right_iff.mpr (fun h ↦ absurd h hg)]
    rfl

/-- Equal entering activities stay equal on every path: identical reflected paths. -/
theorem common_equal (ρ ε : ℝ) (hρ : 0 < ρ) (hε : 0 < ε)
    (G : EquationGround Ω (PageReductions.NativeBit.Coord 2)) (hG : CompletedEquationGround G)
    (s₀ : EquationStart G 2 2 Unit Unit)
    (hstart : ∀ ω, mindActivity (s₀.state ω).val 0 = mindActivity (s₀.state ω).val 1)
    (ω : Ω) (t : ℝ) :
    mindActivity (((commonExperiment ρ ε hρ hε G hG s₀).data.toPhysicalNoiseData.globalData
        ω).state t) 1 =
      mindActivity (((commonExperiment ρ ε hρ hε G hG s₀).data.toPhysicalNoiseData.globalData
        ω).state t) 0 := by
  set R := (commonExperiment ρ ε hρ hε G hG s₀).data.toPhysicalNoiseData.globalData ω
  have h0 : mindActivity (R.state 0) 1 = mindActivity (R.state 0) 0 := by
    rw [physicalGlobal_state_zero]
    exact (hstart ω).symm
  rcases le_or_gt 0 t with ht | ht
  · exact equal_paths R (fun s _ ↦ by rw [common_target, common_target]) h0
      (fun s _ ↦ common_driver ρ ε hρ hε G hG s₀ ω s.toNNReal) t ⟨ht, le_rfl⟩
  · have he : R.state t = R.state 0 := by
      change (R.realPath t).val = (R.realPath 0).val
      simp [PhysicalGlobalData.realPath, Real.toNNReal_of_nonpos ht.le]
    rw [he]
    exact h0

/-- On every path content `0` wins every open race: equal activities, tie order. -/
theorem common_wins (ρ ε : ℝ) (hρ : 0 < ρ) (hε : 0 < ε)
    (G : EquationGround Ω (PageReductions.NativeBit.Coord 2)) (hG : CompletedEquationGround G)
    (s₀ : EquationStart G 2 2 Unit Unit)
    (hstart : ∀ ω, mindActivity (s₀.state ω).val 0 = mindActivity (s₀.state ω).val 1)
    (ω : Ω) (t : ℝ) :
    NativeWinner
      (focusGuard ((commonExperiment ρ ε hρ hε G hG s₀).data.toPhysicalNoiseData.globalData ω) t)
      (focusScore ((commonExperiment ρ ε hρ hε G hG s₀).data.toPhysicalNoiseData.globalData ω) t)
      0 := by
  rw [subclass_wins (commonExperiment ρ ε hρ hε G hG s₀) (fun _ ↦ rfl) rfl le_rfl ω t 0]
  refine ⟨fun j ↦ ?_, fun j hj ↦ absurd hj (Fin.not_lt_zero j)⟩
  fin_cases j
  · exact le_rfl
  · exact (common_equal ρ ε hρ hε G hG s₀ hstart ω t).le

/-- **The lock.** On every path and for every slot `k`, the `k`-th native focus event selects
content `0` at `kρ`. -/
theorem common_forever (ρ ε : ℝ) (hρ : 0 < ρ) (hε : 0 < ε)
    (G : EquationGround Ω (PageReductions.NativeBit.Coord 2)) (hG : CompletedEquationGround G)
    (s₀ : EquationStart G 2 2 Unit Unit)
    (hstart : ∀ ω, mindActivity (s₀.state ω).val 0 = mindActivity (s₀.state ω).val 1)
    (ω : Ω) (k : ℕ) :
    ((commonExperiment ρ ε hρ hε G hG s₀).data.toPhysicalNoiseData.globalData ω).event true k =
      some (k * ρ, 0) := by
  set R := (commonExperiment ρ ε hρ hε G hG s₀).data.toPhysicalNoiseData.globalData ω
  have hp : R.pause true = ρ := by
    change (commonParameters ρ ε hρ hε).pause true = ρ
    simp [commonParameters]
  have hw := common_wins ρ ε hρ hε G hG s₀ hstart ω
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
theorem common_input (ρ ε : ℝ) (hρ : 0 < ρ) (hε : 0 < ε)
    (G : EquationGround Ω (PageReductions.NativeBit.Coord 2)) (hG : CompletedEquationGround G)
    (s₀ : EquationStart G 2 2 Unit Unit) (ω : Ω) (t : ℝ) :
    ((commonExperiment ρ ε hρ hε G hG s₀).data.toPhysicalNoiseData.globalData ω).input t = 0 := by
  unfold PhysicalGlobalData.input
  simp only [PhysicalNoiseData.globalData]
  split_ifs <;> rfl

/-- The first selection is content `0` at time zero, its dwell count is infinite, its
uninterrupted pulse never ends, and content `1` is never selected. -/
theorem common_endless (ρ ε : ℝ) (hρ : 0 < ρ) (hε : 0 < ε)
    (G : EquationGround Ω (PageReductions.NativeBit.Coord 2)) (hG : CompletedEquationGround G)
    (s₀ : EquationStart G 2 2 Unit Unit)
    (hstart : ∀ ω, mindActivity (s₀.state ω).val 0 = mindActivity (s₀.state ω).val 1)
    (ω : Ω) :
    let R := (commonExperiment ρ ε hρ hε G hG s₀).data.toPhysicalNoiseData.globalData ω
    (∀ t, R.input t = 0) ∧ R.event true 0 = some (0, 0) ∧ dwellCount R 0 0 = ⊤ ∧
      pulseDwell R 0 0 = ⊤ ∧ ∀ k t, R.event true k ≠ some (t, 1) := by
  intro R
  have h0 : R.event true 0 = some (0, 0) := by
    simpa using common_forever ρ ε hρ hε G hG s₀ hstart ω 0
  have hN : dwellCount R 0 0 = ⊤ := by
    rcases dwellCount_spec R 0 0 with ⟨h, -⟩ | ⟨M, -, -, hf, -⟩
    · exact h
    · exact absurd (common_wins ρ ε hρ hε G hG s₀ hstart ω _) hf
  refine ⟨common_input ρ ε hρ hε G hG s₀ ω, h0, hN, ?_, fun k t he ↦ ?_⟩
  · rw [pulseDwell_eq R h0, hN]
    have hne : ENNReal.ofReal (R.pause true) ≠ 0 := by
      rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]; exact R.pause_pos true
    exact ENNReal.mul_top hne
  · rw [common_forever ρ ε hρ hε G hG s₀ hstart ω k] at he
    exact absurd (Prod.mk.inj (Option.some.inj he)).2 (by decide)

end
end MindFormal.A1029AttentionTiming
