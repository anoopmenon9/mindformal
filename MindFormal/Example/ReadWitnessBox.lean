import MindFormal.Example.ReadWitness
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.ReadWitness
noncomputable section
open Set MeasureTheory
open scoped BigOperators NNReal

/-- The coefficient environment for a read: activities/traces in [0,1],
links/values within a millionth of preparation, every binary focus mode,
and both possible returned inputs. It is the existing corridor box. -/
def coefficientBox (W : Fin 4 → Fin 4 → ℚ) (v : Fin 4 → Fin 2 → ℚ)
    (u : Fin 4 → ℚ) : RationalMind.Var 4 2 Unit Unit → ℚ × ℚ
  | .inl (.inl (i, j)) => (W i j - 1 / 1000000, W i j + 1 / 1000000)
  | .inl (.inr (.inr (.inl (i, b, _)))) => (v i b - 1 / 1000000, v i b + 1 / 1000000)
  | .inl _ => (0,1)
  | .inr (.inl i) => (u i, u i + slow)
  | .inr (.inr _) => (0,1)

/-- The finite rational inequalities the kit checks on the complete writers.
The range calculation is the existing RExpr evaluator, checked by the kernel. -/
def DriftChecked (σ g α : ℚ) (W : Fin 4 → Fin 4 → ℚ)
    (v : Fin 4 → Fin 2 → ℚ) (race : Bool) (u : Fin 4 → ℚ) : Prop :=
  (∀ i j,
    let e := RExpr.bound (coefficientBox W v u)
      ((data σ g α W v race).driftE (.inl (i, j)))
    e.ok = true ∧ e.mag ≤ 1 / 100000000) ∧
  (∀ i b,
    let e := RExpr.bound (coefficientBox W v u)
      ((data σ g α W v race).driftE (.inr (.inr (.inl (i, b, ())))))
    e.ok = true ∧ e.mag ≤ 1 / 100000000)

instance (σ g α : ℚ) (W : Fin 4 → Fin 4 → ℚ)
    (v : Fin 4 → Fin 2 → ℚ) (race : Bool) (u : Fin 4 → ℚ) :
    Decidable (DriftChecked σ g α W v race u) := by unfold DriftChecked; infer_instance

variable {σ g α : ℚ} {W : Fin 4 → Fin 4 → ℚ} {v : Fin 4 → Fin 2 → ℚ} {race : Bool}

/-- The numerical expression box includes every original corridor state,
every allowed returned input and every native focus mode. -/
theorem coefficient_mem (u : Fin 4 → ℚ) (s : MindState (Fin 4) 2 Unit Unit)
    (hs : InCorridorBox (start σ g α W v race).val 1 1 (1 / 1000000) (1 / 1000000) s)
    (z q : Fin 4 → ℝ) (hz : ∀ i, (u i : ℝ) ≤ z i ∧ z i ≤ (u i : ℝ) + slow)
    (hq : ∀ i, q i ∈ ({0,1} : Set ℝ)) :
    RExpr.InBox (coefficientBox W v u) (Sum.elim s (Sum.elim z q)) := by
  intro c
  rcases c with (ij | (i | (iba | il))) | (i | i)
  · obtain ⟨i,j⟩ := ij
    have hh := abs_le.mp (hs.2.2.1 i j)
    norm_num [coefficientBox]
    change -(1 / 1000000 : ℝ) ≤ s (.inl (i, j)) - (W i j : ℝ) ∧
      s (.inl (i, j)) - (W i j : ℝ) ≤ 1 / 1000000 at hh
    constructor <;> linarith [hh.1,hh.2]
  · simpa [coefficientBox, mindActivity] using hs.1 i
  · obtain ⟨i,b,a⟩ := iba
    have hh := abs_le.mp (hs.2.2.2 i b a)
    change -(1 / 1000000 : ℝ) ≤ s (.inr (.inr (.inl (i, b, a)))) - (v i b : ℝ) ∧
      s (.inr (.inr (.inl (i, b, a)))) - (v i b : ℝ) ≤ 1 / 1000000 at hh
    norm_num [coefficientBox]
    constructor <;> linarith [hh.1,hh.2]
  · obtain ⟨i,l⟩ := il
    simpa [coefficientBox, mindTrace] using hs.2.1 i l
  · simpa [coefficientBox] using hz i
  · have hh : q i = 0 ∨ q i = 1 := by simpa using hq i
    rcases hh with h | h <;> simp [coefficientBox,h]

variable (hD : (data σ g α W v race).Admissible)

/-- RExpr's sound interval evaluator bounds an original drift coordinate.
Only finite rational checks and an arbitrary coefficient-box state are inputs. -/
theorem drift_bound (u : Fin 4 → ℚ) (c : CoordinateIndex (Fin 4) 2 Unit Unit)
    (checked : let e := RExpr.bound (coefficientBox W v u) ((data σ g α W v race).driftE c)
      e.ok = true ∧ e.mag ≤ 1 / 100000000)
    (s : MindState (Fin 4) 2 Unit Unit)
    (hs : InCorridorBox (start σ g α W v race).val 1 1 (1 / 1000000) (1 / 1000000) s)
    (z q : Fin 4 → ℝ) (hz : ∀ i, (u i : ℝ) ≤ z i ∧ z i ≤ (u i : ℝ) + slow)
    (hq : ∀ i, q i ∈ ({0,1} : Set ℝ)) :
    |assembledDrift (mind hD).drift z q s c| ≤ 1 / 100000000 := by
  have he := (RExpr.bound_sound (coefficientBox W v u)
    ((data σ g α W v race).driftE c) checked.1).1 _ (coefficient_mem u s hs z q hz hq)
  have ha := RExpr.abs_le_mag he
  have hb : ((RExpr.bound (coefficientBox W v u)
      ((data σ g α W v race).driftE c)).mag : ℝ) ≤ 1 / 100000000 := by
    have hh : ((RExpr.bound (coefficientBox W v u)
        ((data σ g α W v race).driftE c)).mag : ℝ) ≤ ((1 / 100000000 : ℚ) : ℝ) :=
      Rat.cast_le.mpr checked.2
    norm_num at hh ⊢
    exact hh
  have hd := (data σ g α W v race).drift_eval hD z q s (fun i l ↦ (hs.2.1 i l).1) c
  change assembledDrift (mind hD).drift z q s c = _ at hd
  rw [hd]
  exact ha.trans hb

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Every field of the original OwnBox is constructed from the checked
rational coefficient bounds. The activity, link and value ranges on the run
are its theorem's conclusions; no such path bound occurs among these inputs. -/
def box (G : EquationGround Ω Unit) (hG : CompletedEquationGround G)
    (u : Fin 4 → ℚ) (hu : ∀ i, 0 ≤ u i)
    (hg : (1 / 100000000 : ℚ) ≤ g) (hc : DriftChecked σ g α W v race u) :
    OwnBox (experiment hD G hG u hu) 10 where
  starts := {start σ g α W v race}
  inputs := {z | ∀ i, (u i : ℝ) ≤ z i ∧ z i ≤ (u i : ℝ) + slow}
  X := 1
  Xr := 1
  ρW := 1 / 1000000
  ρv := 1 / 1000000
  KW := 1 / 100000000
  Kv := 1 / 100000000
  ϖx := 1 / 1000000000
  ϖW := 1 / 1000000000
  ϖv := 1 / 1000000000
  lam := 1
  allowance := fun _ ↦ 1 / 1000000000
  loading := fun c ↦ match c with
    | .inr (.inr (.inr _)) => 0
    | _ => 1 / 1000000000000000
  allowance_pos := fun _ ↦ by norm_num
  allowance_x := fun _ ↦ le_rfl
  allowance_W := fun _ _ ↦ le_rfl
  allowance_v := fun _ _ _ ↦ le_rfl
  trace_cap := le_rfl
  trace_start := by rintro s0 rfl i l; norm_num [start,data,mindTrace]
  rate_cap := fun _ ↦ by
    norm_num [experiment,mind,RationalMind.toInstance,data,EquationInstance.drift]
  KW_nonneg := by norm_num
  Kv_nonneg := by norm_num
  relation_cap := by
    rintro s0 rfl s hs z q _ hz hq i j
    exact drift_bound hD u (.inl (i, j)) (hc.1 i j) s hs z q hz hq
  value_cap := by
    rintro s0 rfl s hs z q _ hz hq i b a
    cases a
    exact drift_bound hD u (.inr (.inr (.inl (i, b, ())))) (hc.2 i b) s hs z q hz hq
  loading_cap := by
    intro _ _ _ _ _ _ _ _ _ _ c
    rcases c with c | (c | (c | c)) <;>
      norm_num [experiment,mind,RationalMind.toInstance,data]
  close_W := by norm_num
  close_v := by norm_num
  close_x := by
    rintro s0 rfl i
    have hg' : (1 / 100000000 : ℝ) ≤ (g : ℝ) := by
      have hh : ((1 / 100000000 : ℚ) : ℝ) ≤ (g : ℝ) := Rat.cast_le.mpr hg
      norm_num at hh ⊢
      exact hh
    have hg1 : (g : ℝ) < 1 := by exact_mod_cast hD.g_lt_one
    dsimp [experiment,mind,RationalMind.toInstance,start,data,mindActivity,EquationInstance.drift]
    norm_num only [Rat.cast_zero]
    rw [max_eq_right (by linarith)]
    linarith
  stream := univ
  stream_measurable := MeasurableSet.univ
  failure := 0
  stream_mass := by
    let := G.probability
    change 1 - 0 ≤ G.μ.real univ
    simp
  start_mem := fun _ _ ↦ rfl
  world_mem := fun _ _ h _ t _ i ↦ returned_bounds u (actionPast t h) i

end
end MindFormal.ReadWitness
