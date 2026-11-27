import MindFormal.Example.PaymentMind
import MindFormal.Run.SupportHistory
import MindFormal.Run.HomogeneousActWorld
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

/-! The original constructed-world and own-noise experiment interfaces,
instantiated for the common active payment family. Every emitted act returns
a pulse on the nonprimary port; the primary input remains exactly one. -/
namespace MindFormal.PaymentMind
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators
attribute [local instance] Classical.propDecidable

def returned (t : ℝ) (h : FiniteActionHistory (Fin 2)) : Fin 2 → ℝ :=
  fun i ↦ if i = 0 then (1 / 100) * ∑ j, historyPulse 1 h t j else 1

theorem returned_measurable : Measurable
    (fun p : ℝ × FiniteActionHistory (Fin 2) ↦ returned p.1 (actionPast p.1 p.2)) := by
  apply Measurable.of_eval
  intro i
  by_cases hi : i = 0
  · simp only [returned, hi, ite_true]
    exact measurable_const.mul (Finset.measurable_sum _ fun j _ ↦
      ((measurable_pi_apply j).comp (measurable_historyPulse_joint 1)).comp
        (measurable_fst.prodMk actionPast_measurable))
  · simp only [returned, hi, ite_false]
    exact measurable_const

theorem returned_bounds (t : ℝ) (h : FiniteActionHistory (Fin 2)) :
    0 ≤ returned t h ∧ ‖returned t h‖ ≤ 1 ∧ returned t h 1 = 1 ∧
      returned t h 0 ≤ 1 / 50 := by
  have hp (j : Fin 2) : 0 ≤ historyPulse 1 h t j ∧ historyPulse 1 h t j ≤ 1 := by
    rcases historyPulse_binary 1 h t j with he | he <;> simp_all
  have hs : 0 ≤ ∑ j, historyPulse 1 h t j := Finset.sum_nonneg fun j _ ↦ (hp j).1
  have hu : (∑ j, historyPulse 1 h t j) ≤ 2 := by
    simpa using Finset.sum_le_sum (s := Finset.univ) (f := fun j ↦ historyPulse 1 h t j)
      (g := fun _ ↦ (1 : ℝ)) (fun j _ ↦ (hp j).2)
  have hb (i : Fin 2) : 0 ≤ returned t h i ∧ returned t h i ≤ 1 := by
    unfold returned
    split_ifs <;> constructor <;> linarith
  refine ⟨fun i ↦ (hb i).1, (pi_norm_le_iff_of_nonneg zero_le_one).mpr ?_,
    by norm_num [returned], ?_⟩
  · intro i
    rw [Real.norm_eq_abs, abs_of_nonneg (hb i).1]
    exact (hb i).2
  · norm_num [returned]
    simp only [Fin.sum_univ_two] at hu
    linarith

/-- Each full act slot causes a strictly positive nonprimary pulse after
its own timestamp, including slots beyond the first. -/
theorem returns_every_act (h : FiniteActionHistory (Fin 2)) (k : ℕ) (a t : ℝ) (i : Fin 2)
    (hk : h.val k = (a, Sum.inl i)) (ha : a < t) (ht : t < a + 1) :
    1 / 100 ≤ returned t (actionPast t h) 0 := by
  have hv : historyPulse 1 (actionPast t h) t i = 1 := by
    unfold historyPulse
    apply ite_eq_left
    refine ⟨k, ?_, ?_, ?_⟩ <;> simp [actionPast, hk, ha, ha.le, ht]
  have hp (j : Fin 2) : 0 ≤ historyPulse 1 (actionPast t h) t j := by
    rcases historyPulse_binary 1 (actionPast t h) t j with he | he <;> simp_all
  have hs := Finset.single_le_sum (fun j _ ↦ hp j) (Finset.mem_univ i)
  rw [hv] at hs
  norm_num [returned]
  simp only [Fin.sum_univ_two] at hs
  linarith

theorem returned_zero (h : FiniteActionHistory (Fin 2)) (hh : ChronologicalHistory h) :
    returned 0 (actionPast 0 h) = input := by
  have hz (i : Fin 2) : historyPulse 1 (actionPast 0 h) 0 i = 0 := by
    unfold historyPulse
    apply ite_eq_right
    rintro ⟨k, hk, _, _⟩
    dsimp only [actionPast] at hk
    split_ifs at hk with ht
    · exact (not_lt_of_ge (hh.1 k i hk)) ht
    · simp [emptyActionSlot] at hk
  funext i
  fin_cases i <;> norm_num [returned, input, hz]

variable {Ω : Type*} [MeasurableSpace Ω]

theorem returned_causal (G : EquationGround Ω Coord) :
    CausalWorldHyp G.μ G.filtration (fun t h (_ : Ω) ↦ returned t h) := by
  refine {
    joint := by
      change Measurable (fun p : (ℝ≥0 × {h : FiniteActionHistory (Fin 2) //
        ChronologicalHistory h}) × Ω ↦ returned p.1.1 (actionPast p.1.1 p.1.2.val))
      let f : (ℝ≥0 × {h : FiniteActionHistory (Fin 2) // ChronologicalHistory h}) × Ω →
          ℝ × FiniteActionHistory (Fin 2) := fun p ↦ (p.1.1, p.1.2.val)
      have hf : Measurable f := by unfold f; fun_prop
      exact returned_measurable.comp (f := f) hf
    history_progressive := by
      intro T
      let : MeasurableSpace Ω := G.filtration T
      change Measurable (fun p : (Set.Iic T × {h : FiniteActionHistory (Fin 2) //
        ChronologicalHistory h}) × Ω ↦ returned (p.1.1 : ℝ≥0)
          (actionPast (p.1.1 : ℝ≥0) p.1.2.val))
      let f : (Set.Iic T × {h : FiniteActionHistory (Fin 2) // ChronologicalHistory h}) × Ω →
          ℝ × FiniteActionHistory (Fin 2) := fun p ↦ ((p.1.1 : ℝ≥0), p.1.2.val)
      have hf : Measurable f := by unfold f; fun_prop
      exact returned_measurable.comp (f := f) hf
    common_bound := Filter.Eventually.of_forall fun _ h _ _ _ ↦
      ⟨1, zero_le_one, fun t _ ↦ (returned_bounds t (actionPast t h)).2.1⟩ }

def world (e : ℝ) (G : EquationGround Ω Coord) : ConstructedWorld (mind e) G where
  world := fun t h _ ↦ returned t h
  causal := returned_causal G
  nonnegative := fun _ h _ t _ ↦ (returned_bounds t (actionPast t h)).1
  off_sensed := fun _ _ _ _ _ i hi ↦ False.elim (hi (Finset.mem_univ i))

def experiment {e : ℝ} (he : 0 < e) (p v : ℝ) (hp : 0 ≤ p)
    (G : EquationGround Ω Coord) (hG : CompletedEquationGround G) :
    StateExperiment Ω 2 1 Unit Unit Coord where
  mind := mind e
  admission := admission he
  ground := G
  completed := hG
  world := world e G
  start := ⟨fun _ ↦ physicalState p v hp, measurable_const⟩
  start_sq := by let := G.probability; exact memLp_const _
  horizon := 1
  radius := 4
  radius_pos := by norm_num
  inputBound := 2
  allow := fun _ _ ↦ 1
  allow_pos := fun _ _ _ ↦ zero_lt_one
  bound := fun _ ↦ e
  bound_pos := fun _ ↦ he
  amp_bound := by
    intro c z _ _ _
    rcases c with c | (c | (c | c)) <;>
      simp [mind, RationalMind.toInstance, data, apply_ite, sq_nonneg]

theorem own_start {e : ℝ} (he : 0 < e) (p v : ℝ) (hp : 0 ≤ p)
    (G : EquationGround Ω Coord) (hG : CompletedEquationGround G) (ω : Ω) :
    ((experiment he p v hp G hG).supportHistory ω).state 0 = state p v := by
  rw [physicalGlobal_state_zero]
  rfl

/-- Both native clocks actually fire at zero with the strict proxy winner. -/
theorem own_onset {e : ℝ} (he : 0 < e) (p v : ℝ) (hp : 0 ≤ p)
    (G : EquationGround Ω Coord) (hG : CompletedEquationGround G) (ω : Ω) (H : ℝ≥0) (c : Bool) :
    ((((experiment he p v hp G hG).supportHistory ω).native H c).search 0).event = some (0, 0) := by
  let R := (experiment he p v hp G hG).supportHistory ω
  let S := R.native H c
  have hs : R.realPath 0 = physicalState p v hp := Subtype.ext (own_start he p v hp G hG ω)
  exact ((S.search 0).reindex_event rfl rfl S.initial_release).symm.trans
    (native_onset e p v hp c H H.coe_nonneg R.realPath hs
      ((S.search 0).reindex rfl rfl S.initial_release))

/-- Initial world input is derived on the original run's common good set. -/
theorem own_input {e : ℝ} (he : 0 < e) (p v : ℝ) (hp : 0 ≤ p)
    (G : EquationGround Ω Coord) (hG : CompletedEquationGround G) (ω : Ω)
    (hω : (experiment he p v hp G hG).own.data.toPhysicalNoiseData.Good ω) :
    ((experiment he p v hp G hG).supportHistory ω).input 0 = input := by
  unfold PhysicalGlobalData.input
  rw [max_self, Real.toNNReal_zero]
  change (if (experiment he p v hp G hG).own.data.toPhysicalNoiseData.Good ω then
    returned 0 (actionPast 0
      ((((experiment he p v hp G hG).supportHistory ω).toFinite 0).coupledHistory false).val)
      else 0) = input
  rw [ite_eq_left hω]
  exact returned_zero _
    ((((experiment he p v hp G hG).supportHistory ω).toFinite 0).coupledHistory false).property

/-- Every real-time primary delivery on a good draw is exactly one,
regardless of which and how many native acts have occurred. -/
theorem own_primary {e : ℝ} (he : 0 < e) (p v : ℝ) (hp : 0 ≤ p)
    (G : EquationGround Ω Coord) (hG : CompletedEquationGround G) (ω : Ω)
    (hω : (experiment he p v hp G hG).own.data.toPhysicalNoiseData.Good ω) (t : ℝ) :
    ((experiment he p v hp G hG).supportHistory ω).input t 1 = 1 := by
  unfold PhysicalGlobalData.input
  change (if (experiment he p v hp G hG).own.data.toPhysicalNoiseData.Good ω then
    returned (max t 0) (actionPast (max t 0)
      ((((experiment he p v hp G hG).supportHistory ω).toFinite t.toNNReal).coupledHistory
        false).val) else 0) 1 = 1
  rw [ite_eq_left hω]
  exact (returned_bounds _ _).2.2.1

/-- The actual Equation IV coefficient at onset is the selected pulse. -/
theorem own_pulse {e : ℝ} (he : 0 < e) (p v : ℝ) (hp : 0 ≤ p)
    (G : EquationGround Ω Coord) (hG : CompletedEquationGround G) (ω : Ω) :
    ((experiment he p v hp G hG).supportHistory ω).pulse 0 = focus := by
  let R := (experiment he p v hp G hG).supportHistory ω
  let S := R.native 0 true
  have hit : (S.search 0).event = some (0, 0) := own_onset he p v hp G hG ω 0 true
  funext i
  have hv : (∃ k t, (S.search k).event = some (t, i) ∧ t ≤ 0 ∧
      0 < t + R.pause true) ↔ i = 0 := by
    constructor
    · rintro ⟨k, t, hk, _, _⟩
      have hcap := native_event_index_cap S hk
      have hk0 : k = 0 := by simpa using hcap
      rw [hk0, hit] at hk
      exact (congrArg Prod.snd (Option.some.inj hk)).symm
    · rintro rfl
      exact ⟨0, 0, hit, le_rfl, by simpa using R.pause_pos true⟩
  have h : R.pulse 0 i = if i = 0 then 1 else 0 := if_congr hv rfl rfl
  change R.pulse 0 i = focus i
  rw [h]
  fin_cases i <;> norm_num [focus]

theorem own_returns_every_act {e : ℝ} (he : 0 < e) (p v : ℝ) (hp : 0 ≤ p)
    (G : EquationGround Ω Coord) (hG : CompletedEquationGround G) (ω : Ω)
    (hω : (experiment he p v hp G hG).own.data.toPhysicalNoiseData.Good ω)
    (t : ℝ) (ht0 : 0 ≤ t) (k : ℕ) (a : ℝ) (i : Fin 2)
    (hk : ((((experiment he p v hp G hG).supportHistory ω).toFinite t.toNNReal).coupledHistory
      false).val.val k = (a, Sum.inl i))
    (ha : a < t) (ht : t < a + 1) :
    1 / 100 ≤ ((experiment he p v hp G hG).supportHistory ω).input t 0 := by
  unfold PhysicalGlobalData.input
  rw [max_eq_left ht0]
  change (1 / 100 : ℝ) ≤ (if (experiment he p v hp G hG).own.data.toPhysicalNoiseData.Good ω
    then returned t (actionPast t
      ((((experiment he p v hp G hG).supportHistory ω).toFinite t.toNNReal).coupledHistory
        false).val) else 0) 0
  rw [ite_eq_left hω]
  exact returns_every_act _ k a t i hk ha ht

end
end MindFormal.PaymentMind
