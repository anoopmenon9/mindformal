import MindFormal.Example.A654StandardsWhole.HistoryData
import MindFormal.Run.OwnBox

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A654StandardsWhole.History
noncomputable section
open Set MeasureTheory
open scoped BigOperators NNReal
attribute [local instance] Classical.propDecidable Classical.decEq

variable {Ω : Type*} [MeasurableSpace Ω]

def constructedWorld {rateParam : ℚ} (hr : 0 < rateParam) (k x : ℚ)
    (G : EquationGround Ω Unit) (u : ℚ) (hu : 0 ≤ u) :
    ConstructedWorld (mind hr k x) G where
  world := fun _ h _ ↦ returned u h
  causal := {
    joint := (returned_measurable u |>.comp actionPast_measurable).comp
      ((measurable_coe_nnreal_real.comp measurable_fst.fst).prodMk
        (measurable_subtype_coe.comp measurable_fst.snd))
    history_progressive := fun _ ↦ (returned_measurable u |>.comp actionPast_measurable).comp
      ((measurable_coe_nnreal_real.comp
        (measurable_subtype_coe.comp measurable_fst.fst)).prodMk
          (measurable_subtype_coe.comp measurable_fst.snd))
    common_bound := .of_forall fun _ h _ _ _ ↦
      ⟨(u : ℝ) + ReadWitness.slow, by
        exact add_nonneg (by exact_mod_cast hu) (by norm_num [ReadWitness.slow]),
        fun t _ ↦ by
          apply (pi_norm_le_iff_of_nonneg (by
            exact add_nonneg (by exact_mod_cast hu) (by norm_num [ReadWitness.slow]))).mpr
          intro i
          change ‖returned u (actionPast t h) i‖ ≤ _
          rw [Real.norm_eq_abs, abs_of_nonneg ((returned_bounds u _ i).1.trans'
            (by exact_mod_cast hu))]
          exact (returned_bounds u _ i).2⟩ }
  nonnegative := by
    intro _ h _ t _ i
    change (0 : ℝ) ≤ returned u (actionPast t h) i
    exact (returned_bounds u (actionPast t h) i).1.trans' (by exact_mod_cast hu)
  off_sensed := fun _ _ _ _ _ i hi ↦ False.elim (hi (Finset.mem_univ i))

def experiment {rateParam : ℚ} (hr : 0 < rateParam) (k x : ℚ)
    (G : EquationGround Ω Unit) (hG : CompletedEquationGround G)
    (u : ℚ) (hx : 0 ≤ x) (hu : 0 ≤ u) : StateExperiment Ω 1 2 Unit Unit Unit where
  mind := mind hr k x
  admission := (data rateParam k x).admission (admissible hr) (by norm_num)
  ground := G
  completed := hG
  world := constructedWorld hr k x G u hu
  start := ⟨fun _ ↦ prepared x hx, measurable_const⟩
  start_sq := by let := G.probability; exact memLp_const _
  horizon := 3
  radius := 20
  radius_pos := by norm_num
  inputBound := 20
  allow := fun _ _ ↦ 1 / 1000000000
  allow_pos := fun _ _ _ ↦ by norm_num
  bound := fun _ ↦ 1 / 1000000000000000
  bound_pos := fun _ ↦ by norm_num
  amp_bound := by
    intro c z _ _ _
    rcases c with c | (c | (c | c)) <;>
      norm_num [mind, RationalMind.toInstance, data]

def coefficientBox (u : ℚ) : RationalMind.Var 1 2 Unit Unit → ℚ × ℚ
  | .inl (.inl _) => (-1 / 1000000, 1 / 1000000)
  | .inl (.inr (.inr (.inl _))) => (-1 / 1000000, 1 / 1000000)
  | .inl (.inr (.inr (.inr _))) => (0,10)
  | .inl _ => (0,1)
  | .inr (.inl _) => (u, u + ReadWitness.slow)
  | .inr (.inr _) => (0,1)

def DriftChecked (rateParam k x u : ℚ) : Prop :=
  (∀ i j,
    let e := RExpr.bound (coefficientBox u) ((data rateParam k x).driftE (.inl (i,j)))
    e.ok = true ∧ e.mag ≤ 1 / 100000000) ∧
  (∀ i b,
    let e := RExpr.bound (coefficientBox u)
      ((data rateParam k x).driftE (.inr (.inr (.inl (i,b,())))))
    e.ok = true ∧ e.mag ≤ 1 / 100000000)

instance (rateParam k x u : ℚ) : Decidable (DriftChecked rateParam k x u) := by
  unfold DriftChecked
  infer_instance

theorem coefficient_mem (x u : ℚ) (hx : 0 ≤ x) (s : MindState (Fin 1) 2 Unit Unit)
    (hs : InCorridorBox (prepared x hx).val 1 10 (1 / 1000000) (1 / 1000000) s)
    (z q : Fin 1 → ℝ) (hz : ∀ i, (u : ℝ) ≤ z i ∧ z i ≤ (u : ℝ) + ReadWitness.slow)
    (hq : ∀ i, q i ∈ ({0,1} : Set ℝ)) :
    RExpr.InBox (coefficientBox u) (Sum.elim s (Sum.elim z q)) := by
  intro c
  rcases c with (⟨i,j⟩ | (i | (⟨i,b,a⟩ | ⟨i,l⟩))) | (i | i)
  · simpa [coefficientBox, mindRelation, prepared, data, abs_le, neg_div] using hs.2.2.1 i j
  · simpa [coefficientBox, mindActivity] using hs.1 i
  · simpa [coefficientBox, mindValue, prepared, data, abs_le, neg_div] using hs.2.2.2 i b a
  · simpa [coefficientBox, mindTrace] using hs.2.1 i l
  · simpa [coefficientBox] using hz i
  · rcases (show q i = 0 ∨ q i = 1 by simpa using hq i) with h | h <;>
      simp [coefficientBox,h]

theorem drift_bound {rateParam : ℚ} (hr : 0 < rateParam) (k x u : ℚ) (hx : 0 ≤ x)
    (c : CoordinateIndex (Fin 1) 2 Unit Unit)
    (checked : let e := RExpr.bound (coefficientBox u) ((data rateParam k x).driftE c)
      e.ok = true ∧ e.mag ≤ 1 / 100000000)
    (s : MindState (Fin 1) 2 Unit Unit)
    (hs : InCorridorBox (prepared x hx).val 1 10 (1 / 1000000) (1 / 1000000) s)
    (z q : Fin 1 → ℝ) (hz : ∀ i, (u : ℝ) ≤ z i ∧ z i ≤ (u : ℝ) + ReadWitness.slow)
    (hq : ∀ i, q i ∈ ({0,1} : Set ℝ)) :
    |assembledDrift (mind hr k x).drift z q s c| ≤ 1 / 100000000 := by
  have he := (RExpr.bound_sound (coefficientBox u) ((data rateParam k x).driftE c)
    checked.1).1 _ (coefficient_mem x u hx s hs z q hz hq)
  have hd := (data rateParam k x).drift_eval (admissible hr) z q s
    (fun i l ↦ (hs.2.1 i l).1) c
  change assembledDrift (mind hr k x).drift z q s c = _ at hd
  rw [hd]
  have hb : ((RExpr.bound (coefficientBox u) ((data rateParam k x).driftE c)).mag : ℝ) ≤
      ((1 / 100000000 : ℚ) : ℝ) := Rat.cast_le.mpr checked.2
  norm_num at hb
  exact (RExpr.abs_le_mag he).trans hb

def box {rateParam : ℚ} (hr : 0 < rateParam) (k x : ℚ)
    (G : EquationGround Ω Unit) (hG : CompletedEquationGround G)
    (u : ℚ) (hx : 0 ≤ x) (hx1 : x ≤ 9 / 10) (hu : 0 ≤ u)
    (hc : DriftChecked rateParam k x u) :
    OwnBox (experiment hr k x G hG u hx hu) 3 where
  starts := {prepared x hx}
  inputs := {z | ∀ i, (u : ℝ) ≤ z i ∧ z i ≤ (u : ℝ) + ReadWitness.slow}
  X := 1
  Xr := 10
  ρW := 1 / 1000000
  ρv := 1 / 1000000
  KW := 1 / 100000000
  Kv := 1 / 100000000
  ϖx := 1 / 1000000000
  ϖW := 1 / 1000000000
  ϖv := 1 / 1000000000
  lam := rateParam
  allowance := fun _ ↦ 1 / 1000000000
  loading := fun c ↦ match c with
    | .inr (.inr (.inr _)) => 0
    | _ => 1 / 1000000000000000
  allowance_pos := fun _ ↦ by norm_num
  allowance_x := fun _ ↦ le_rfl
  allowance_W := fun _ _ ↦ le_rfl
  allowance_v := fun _ _ _ ↦ le_rfl
  trace_cap := by norm_num
  trace_start := by rintro s0 rfl i l; norm_num [prepared,data,mindTrace]
  rate_cap := fun _ ↦ le_rfl
  KW_nonneg := by norm_num
  Kv_nonneg := by norm_num
  relation_cap := by
    rintro s0 rfl s hs z q _ hz hq i j
    exact drift_bound hr k x u hx (.inl (i,j)) (hc.1 i j) s hs z q hz hq
  value_cap := by
    rintro s0 rfl s hs z q _ hz hq i b a
    cases a
    exact drift_bound hr k x u hx (.inr (.inr (.inl (i,b,())))) (hc.2 i b) s hs z q hz hq
  loading_cap := by
    intro _ _ _ _ _ _ _ _ _ _ c
    rcases c with c | (c | (c | c)) <;>
      norm_num [experiment,mind,RationalMind.toInstance,data]
  close_W := by norm_num
  close_v := by norm_num
  close_x := by
    rintro s0 rfl i
    have hx' : (x : ℝ) ≤ ((9 / 10 : ℚ) : ℝ) := Rat.cast_le.mpr hx1
    norm_num at hx'
    dsimp [experiment, mind, RationalMind.toInstance, prepared, data, mindActivity,
      EquationInstance.drift]
    norm_num only [Rat.cast_div, Rat.cast_ofNat]
    rw [max_eq_right (by linarith)]
    norm_num
  stream := univ
  stream_measurable := MeasurableSet.univ
  failure := 0
  stream_mass := by
    let := G.probability
    change 1 - (0 : ℝ) ≤ G.μ.real univ
    simp
  start_mem := fun _ _ ↦ rfl
  world_mem := fun _ _ h _ t _ i ↦ returned_bounds u (actionPast t h) i

end
end MindFormal.A654StandardsWhole.History
