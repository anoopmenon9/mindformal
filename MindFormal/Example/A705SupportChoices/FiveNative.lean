import MindFormal.Example.A705SupportChoices.FiveRun
import MindFormal.Example.A705SupportChoices.FiveCases
import MindFormal.Run.A678NativeEncounter.Events
import MindFormal.Run.CountableContinuationRepair.SharpEvent

set_option linter.style.header false
set_option linter.style.longLine false
set_option backward.isDefEq.respectTransparency false

/-! 19.16.9: the five-mind experiment's native acts on one realized history. A member's
native action guard and score are `x + v₀/100 - 3/20` and `x + v₀/100` on its sharp path;
V's native first-crossing record turns race margins into recorded acts with the carried
refractory release `105`; so every mind's realization with small innovations from the
prepared start satisfies the run interface. -/

namespace MindFormal.A705SupportChoices
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld CountableContinuationRepair FiveBands
open scoped NNReal BigOperators

/-- The analysis horizon. -/
def fiveH : ℝ≥0 := ⟨441, by norm_num⟩

theorem fiveH_coe : (fiveH : ℝ) = 441 := rfl

/-- The number of a mind's partners whose prepared commitment is the new act. -/
def kOf (S0 : Fin 5 → Bool) (a : Fin 5) : ℕ := ((Finset.univ.erase a).filter (fun j ↦ S0 j = true)).card

theorem kOf_le (S0 : Fin 5 → Bool) (a : Fin 5) : kOf S0 a ≤ 4 := by
  unfold kOf
  calc _ ≤ (Finset.univ.erase a).card := Finset.card_filter_le _ _
    _ = 4 := by rw [Finset.card_erase_of_mem (Finset.mem_univ a)]; simp

theorem payoffOf_eq (S0 : Fin 5 → Bool) (a : Fin 5) (L : Bool) :
    payoffOf S0 a L = if L then (kOf S0 a : ℝ) else 4 - kOf S0 a := by
  unfold payoffOf coordinationPayoff kOf
  simp only [Function.update_self, ite_self, sub_zero]
  have hupd : ∀ j ∈ Finset.univ.erase a, Function.update S0 a L j = S0 j := fun j hj ↦
    Function.update_of_ne (Finset.ne_of_mem_erase hj) _ _
  rw [Finset.sum_congr rfl fun j hj ↦ by rw [hupd j hj]]
  have hc : (Finset.univ.erase a).card = 4 := by rw [Finset.card_erase_of_mem (Finset.mem_univ a)]; simp
  cases L
  · have h : ∀ j, (if false = S0 j then (1:ℝ) else 0) = 1 - (if S0 j = true then 1 else 0) := fun j ↦ by
      cases S0 j <;> simp
    simp only [h, Finset.sum_sub_distrib, Finset.sum_const, hc, Finset.sum_boole, Bool.false_eq_true, ite_false]
    norm_num
  · have h : ∀ j, (if true = S0 j then (1:ℝ) else 0) = (if S0 j = true then 1 else 0) := fun j ↦ by
      cases S0 j <;> simp
    simp only [h, Finset.sum_boole, ite_true]

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} [ℱ.IsRightContinuous] {B : Fin 90 → ℝ≥0 → Ω → ℝ}
  {hB : BrownianFiltration μ ℱ B} {hnull : ∀ s : Set Ω, μ s = 0 → MeasurableSet[ℱ 0] s}
  {X : FiveSetup}

/-- The native action guard on a realization. -/
theorem five_guard {ω : Ω} {a : Fin 5} (R : SharpRealization (fiveExperiment hB hnull X) a ω)
    {s : ℝ} (hs : s ∈ Icc 0 (fiveH : ℝ)) (i : Fin 3) :
    (fiveExperiment hB hnull X).observed.nativeGuard fiveH ω a false s i = guardR R.path i s := by
  have hp : PhysicalMindState ((fiveExperiment hB hnull X).observed.path a s.toNNReal ω) := by
    rw [← R.state s]; exact R.path.physical s
  rw [A678NativeEncounter.guard_at (fiveExperiment hB hnull X) fiveH ω a false hs]
  have hstate : physicalRetract ((fiveExperiment hB hnull X).observed.path a s.toNNReal ω) =
      ⟨_, hp⟩ := Subtype.ext (physicalRetract_of_physical hp)
  rw [hstate]
  simp only [PhysicalNativeReads.guards, ContinuousMap.coe_mk, Bool.false_eq_true, ite_false]
  rw [five_member]
  change (if decide (i.val < 2) = true then
      linearRead ((1 : ℚ) : ℝ) (fun b t ↦ (((if b = 0 then 1 / 100 else 0) : ℚ) : ℝ))
        (mindActivity ((fiveExperiment hB hnull X).observed.path a s.toNNReal ω) i,
          mindValue ((fiveExperiment hB hnull X).observed.path a s.toNNReal ω) i) -
        ((3 / 20 : ℚ) : ℝ) else -1) = _
  rw [linearRead_apply, ← R.state s]
  unfold guardR xA vV
  by_cases hi : i.val < 2
  · simp only [hi, decide_true, ite_true, Fin.sum_univ_two, Finset.univ_unique, Finset.sum_singleton]
    push_cast; simp; ring
  · simp only [hi, decide_false, Bool.false_eq_true, ite_false]

/-- The native action score on a realization. -/
theorem five_score {ω : Ω} {a : Fin 5} (R : SharpRealization (fiveExperiment hB hnull X) a ω)
    {s : ℝ} (hs : s ∈ Icc 0 (fiveH : ℝ)) (i : Fin 3) :
    (fiveExperiment hB hnull X).observed.nativeScore fiveH ω a false s i = scoreR R.path i s := by
  have hp : PhysicalMindState ((fiveExperiment hB hnull X).observed.path a s.toNNReal ω) := by
    rw [← R.state s]; exact R.path.physical s
  rw [A678NativeEncounter.score_at (fiveExperiment hB hnull X) fiveH ω a false hs]
  have hstate : physicalRetract ((fiveExperiment hB hnull X).observed.path a s.toNNReal ω) =
      ⟨_, hp⟩ := Subtype.ext (physicalRetract_of_physical hp)
  rw [hstate]
  simp only [PhysicalNativeReads.scores, ContinuousMap.coe_mk, Bool.false_eq_true, ite_false]
  rw [five_member]
  change linearRead ((1 : ℚ) : ℝ) (fun b t ↦ (((if b = 0 then 1 / 100 else 0) : ℚ) : ℝ))
        (mindActivity ((fiveExperiment hB hnull X).observed.path a s.toNNReal ω) i,
          mindValue ((fiveExperiment hB hnull X).observed.path a s.toNNReal ω) i) = _
  rw [linearRead_apply, ← R.state s]
  unfold scoreR xA vV
  simp only [Fin.sum_univ_two, Finset.univ_unique, Finset.sum_singleton]
  push_cast; simp; ring

/-- The run interface of each mind's realization with small innovations from its start. -/
theorem five_runHyp {ω : Ω} {a : Fin 5} (R : SharpRealization (fiveExperiment hB hnull X) a ω)
    (h0 : (fiveExperiment hB hnull X).observed.path a 0 ω = fiveStart (X.S0 a))
    (hξ : ∀ t ∈ Icc (0 : ℝ) 441, ∀ c, |R.path.driver t.toNNReal c| ≤ (pw : ℝ)) :
    RunHyp R.path X.S0 a (kOf X.S0 a)
      (fun b ↦ ((fiveExperiment hB hnull X).observed.records fiveH ω b false).val)
      ((fiveExperiment hB hnull X).observed.nativeRelease fiveH ω a false) ∧
    (∀ i, xA R.path i 0 = 0) ∧ (∀ i, rT R.path i 0 = 0) ∧ (∀ i, vT R.path i 0 = startV (X.S0 a) i) := by
  have hG : R.path.data = fiveDrift := R.data
  have hst0 : R.path.state 0 = fiveStart (X.S0 a) := by rw [R.state 0]; simpa using h0
  have hin (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 441) (i : Fin 3) : R.path.input t i =
      fiveInput X.S0 t (fun b j ↦ ((actionPast t ((fiveExperiment hB hnull X).observed.records fiveH ω b false).val).val j).2) a i := by
    rw [R.input t]
    have htH : t.toNNReal ≤ fiveH := by
      rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ ht.1, fiveH_coe]; exact ht.2
    rw [five_input_eq hB hnull X htH ω a i, Real.coe_toNNReal _ ht.1]
  have hub (t : ℝ) (i : Fin 3) : 0 ≤ R.path.input t i ∧ R.path.input t i ≤ 1 := by
    rw [R.input t, five_input_eq hB hnull X (le_refl t.toNNReal) ω a i]
    exact fiveInput_bounds _ _ _ a i
  have hgood : Good R.path 441 := five_good R.path hG (by norm_num)
    (fun i ↦ by rw [hst0]; rfl) (fun i ↦ by rw [hst0]; rfl) (fun i j ↦ by rw [hst0]; rfl) hub hξ
  refine ⟨⟨hgood, hin, payoffOf_eq X.S0 a, ?_, ?_⟩, fun i ↦ by unfold xA; rw [hst0]; rfl,
    fun i ↦ by unfold rT; rw [hst0]; rfl, fun i ↦ ?_⟩
  · rw [A678NativeEncounter.release_zero (fiveExperiment hB hnull X) fiveH ω a false, five_release]; rfl
  · intro m w L U hL0 hLU hrel hU hbefore hqual hdom
    have hU' : U ≤ (fiveH : ℝ) := by rw [fiveH_coe]; exact hU
    have hrel0 : 0 ≤ (fiveExperiment hB hnull X).observed.nativeRelease fiveH ω a false m := by
      unfold ObservedContinuation.nativeRelease; exact le_max_of_le_right (NNReal.coe_nonneg _)
    have hrm : (fiveExperiment hB hnull X).observed.RaceMargin fiveH ω a false m w L U := by
      refine ⟨hrel, hU', fun t ht htL j ↦ ?_, ?_, fun t ht j hj hgj ↦ ?_⟩
      · have htH : t ∈ Icc 0 (fiveH : ℝ) := ⟨hrel0.trans ht, by linarith⟩
        rw [five_guard R htH]; exact hbefore t ht htL j
      · rw [five_guard R ⟨hrel0.trans hrel, hU'⟩]; exact hqual
      · have htH : t ∈ Icc 0 (fiveH : ℝ) := ⟨hL0.trans ht.1, ht.2.trans hU'⟩
        rw [five_guard R htH] at hgj
        obtain ⟨h1, h2⟩ := hdom t ht j hj hgj
        rw [five_guard R htH, five_score R htH, five_score R htH]
        exact ⟨h1, h2⟩
    obtain ⟨t, ht, hrec⟩ := hrm.native_mark
    refine ⟨t, ht, hrec, ?_⟩
    rw [A678NativeEncounter.release_next (fiveExperiment hB hnull X) fiveH ω a false m t w hrec, five_member]
    norm_num [fiveMind, fiveData, RationalMind.toInstance]
  · unfold vT
    have hd : R.path.driver ((0 : ℝ).toNNReal) (.inr (.inr (.inl (i, 0, ())))) = 0 := by
      rw [Real.toNNReal_zero, R.path.driver_zero]; rfl
    rw [hd, sub_zero, hst0]
    unfold startV v3
    fin_cases i <;> cases X.S0 a <;> simp [mindValue, fiveStart]

end
end MindFormal.A705SupportChoices
