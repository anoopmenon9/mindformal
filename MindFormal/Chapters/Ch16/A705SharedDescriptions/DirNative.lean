import MindFormal.Chapters.Ch16.A705SharedDescriptions.DirWorld
import MindFormal.Chapters.Ch16.A705SharedDescriptions.PairRead

set_option linter.style.header false
set_option linter.style.longLine false
set_option backward.isDefEq.respectTransparency false

/-! 19.29.38: the family's native guards, its received input by period, and one original-noise event
on which every activity and link innovation stays within `10⁻⁶` and every value innovation within
its own allowance. -/

namespace MindFormal.A705SharedDescriptions
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld A630TwoRaces CountableContinuationRepair
  CountableScopeRepair
open scoped NNReal ENNReal

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} [ℱ.IsRightContinuous] {B : Fin 36 → ℝ≥0 → Ω → ℝ}
  {hB : BrownianFiltration μ ℱ B} {hnull : ∀ s : Set Ω, μ s = 0 → MeasurableSet[ℱ 0] s}
  {F : PairFamily} {X : PairSetup ℱ}

/-- The action guard on a realization: an output port's action read less the bar, the answer
content `−1`, for a mind whose outputs are the two cue contents and whose activity weight is one. -/
theorem fam_guard (hout : ∀ a, (F.D a).outputs = fun i ↦ decide (i.val < 2))
    (hoa : ∀ a, (F.D a).outputActivity = 1) {H : ℝ≥0} {ω : Ω} {a : Bool}
    (R : SharpRealization (famExperiment hB hnull F X) a ω) {s : ℝ} (hs : s ∈ Icc 0 (H : ℝ)) (i : Fin 3) :
    (famExperiment hB hnull F X).observed.nativeGuard H ω a false s i =
      if i.val < 2 then mindActivity (R.path.state s) i +
        ∑ b : Fin 2, ((F.D a).outputValue b () : ℝ) * mindValue (R.path.state s) i b () -
          (F.D a).actionBar else -1 := by
  have hp : PhysicalMindState ((famExperiment hB hnull F X).observed.path a s.toNNReal ω) := by
    rw [← R.state s]; exact R.path.physical s
  rw [guardProcess_native (famExperiment hB hnull F X).observed a false H ω hs i]
  have hstate : physicalRetract ((famExperiment hB hnull F X).observed.path a s.toNNReal ω) =
      ⟨_, hp⟩ := Subtype.ext (physicalRetract_of_physical hp)
  simp only [guardProcess, hstate, PhysicalNativeReads.guards, ContinuousMap.coe_mk,
    Bool.false_eq_true, ite_false]
  rw [R.state s]
  change (if (F.D a).outputs i = true then
      linearRead ((F.D a).outputActivity : ℝ) (fun b t ↦ ((F.D a).outputValue b t : ℝ))
        (mindActivity ((famExperiment hB hnull F X).observed.path a s.toNNReal ω) i,
        mindValue ((famExperiment hB hnull F X).observed.path a s.toNNReal ω) i) -
        ((F.D a).actionBar : ℝ) else -1) = _
  rw [linearRead_apply, hout a, hoa a]
  by_cases hi : i.val < 2
  · simp only [hi, decide_true, ite_true, Rat.cast_one, one_mul, Finset.univ_unique,
      Finset.sum_singleton, PUnit.default_eq_unit]
  · simp only [hi, decide_false, Bool.false_eq_true, ite_false]

/-- The native release of the first action slot is zero. -/
theorem fam_release0 (H : ℝ≥0) (ω : Ω) (a : Bool) :
    (famExperiment hB hnull F X).observed.nativeRelease H ω a false 0 = 0 := by
  unfold ObservedContinuation.nativeRelease
  rw [((famExperiment hB hnull F X).observed.nativeSchedule H ω a false).initial_release,
    fam_release hB hnull F X a ω false]
  simp

/-- The input a realization receives before `13/2`: training, blank and its own cue. -/
theorem fam_input_early {ω : Ω} {a : Bool} (R : SharpRealization (famExperiment hB hnull F X) a ω)
    {s : ℝ} (hs0 : 0 ≤ s) (hs : s < 13 / 2) (i : Fin 3) :
    R.path.input s i = (if s < 4 then 1 / 40 else 0) +
      (if 11 / 2 ≤ s ∧ i.val = 0 then X.bit a ω / 20 else 0) := by
  rw [R.input s]
  rw [fam_input_eq hB hnull F X (le_refl s.toNNReal) ω a i]
  rw [Real.coe_toNNReal _ hs0, famInput_early _ (by linarith) _ _ _]
  unfold pairInput pairReturn
  have hn : ¬ (13 / 2 : ℝ) ≤ s := not_le.mpr hs
  simp only [hn, false_and, ite_false, add_zero]

/-- The first slot predicate the world returns on content `i`: an act on `pairSwap i` by `25/4`. -/
def SendsOn (x : ActionSlot (Fin 3)) (i : Fin 3) : Prop := x.1 ≤ 25 / 4 ∧ x.2 = Sum.inl (pairSwap i)

instance (x : ActionSlot (Fin 3)) (i : Fin 3) : Decidable (SendsOn x i) := by
  unfold SendsOn; infer_instance

theorem fam_return (h : FiniteActionHistory (Fin 3)) {s : ℝ} (hs : 13 / 2 ≤ s) (i : Fin 3) :
    pairReturn s ((actionPast s h).val 0) i = if SendsOn (h.val 0) i then 1 / 20 else 0 := by
  have hslot : (actionPast s h).val 0 = if (h.val 0).1 < s then h.val 0 else emptyActionSlot (Fin 3) := rfl
  rw [hslot]
  unfold pairReturn SendsOn
  by_cases hlt : (h.val 0).1 < s
  · simp only [hlt, ite_true, hs, true_and]
  · simp only [hlt, ite_false, hs, true_and]
    have hn : ¬ ((h.val 0).1 ≤ 25 / 4 ∧ (h.val 0).2 = Sum.inl (pairSwap i)) := by
      rintro ⟨h1, -⟩; exact hlt (by linarith)
    have h1 : ¬ ((emptyActionSlot (Fin 3)).1 ≤ 25 / 4 ∧
        (emptyActionSlot (Fin 3)).2 = Sum.inl (pairSwap i)) := by simp [emptyActionSlot]
    simp only [h1, hn, ite_false]

/-- The query input from `13/2` until `19/2`: the own cue and whatever the partner's first slot
returns. -/
theorem fam_input_query {ω : Ω} {a : Bool} (R : SharpRealization (famExperiment hB hnull F X) a ω)
    {H : ℝ≥0} (hH : (19 / 2 : ℝ) ≤ H) {s : ℝ} (hs : s ∈ Ico (13 / 2 : ℝ) (19 / 2)) (i : Fin 3) :
    R.path.input s i = (if i.val = 0 then X.bit a ω / 20 else 0) +
      (if SendsOn (((famExperiment hB hnull F X).observed.records H ω (!a) false).val.val 0) i
        then 1 / 20 else 0) := by
  have hs0 : 0 ≤ s := by linarith [hs.1]
  rw [R.input s]
  have ht : s.toNNReal ≤ H := by
    rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hs0]; linarith [hs.2]
  rw [fam_input_eq hB hnull F X ht ω a i, Real.coe_toNNReal _ hs0, famInput_early _ hs.2]
  unfold pairInput
  rw [fam_return _ hs.1 i, ite_eq_right (by linarith [hs.1] : ¬ s < 4)]
  have h55 : (11 / 2 : ℝ) ≤ s := by linarith [hs.1]
  simp only [h55, true_and, zero_add]

/-- With every input ended at `19/2`, nothing arrives after it. -/
theorem fam_input_ended (hend : F.endq = true) {ω : Ω} {a : Bool}
    (R : SharpRealization (famExperiment hB hnull F X) a ω) {s : ℝ} (hs : 19 / 2 ≤ s) (i : Fin 3) :
    R.path.input s i = 0 := by
  have hs0 : 0 ≤ s := by linarith
  rw [R.input s, fam_input_eq hB hnull F X (le_refl s.toNNReal) ω a i, Real.coe_toNNReal _ hs0]
  unfold famInput
  rw [ite_eq_left_iff.mpr (fun hh ↦ absurd ⟨hend, hs⟩ hh)]

/-- One original-noise event: both realizations exist from the prepared start, and through `Hn`
every coordinate's innovation stays within its allowance `b c`, at the price of the rows. -/
theorem fam_noise_event (X : PairSetup ℱ) (Hn : ℝ≥0) (b : CoordinateIndex (Fin 3) 2 Unit Unit → ℝ)
    (hb : ∀ c, 0 < b c) (G : Bool → CoordinateIndex (Fin 3) 2 Unit Unit → ℝ)
    (hrow : ∀ a c z, (∑' j, ‖(famMind F a X.e).amplitude z c j‖ₑ ^ 2) ≤ ENNReal.ofReal (G a c ^ 2)) :
    ∃ good : Set Ω, MeasurableSet good ∧
      1 - min 1 (∑ k : (Σ _ : Bool, CoordinateIndex (Fin 3) 2 Unit Unit),
        rowPrice (b k.2) (G k.1 k.2 ^ 2 * (Hn : ℝ))) ≤ μ.real good ∧ ∀ ω ∈ good,
      (∀ a, (famExperiment hB hnull F X).observed.path a 0 ω = pairStart) ∧
      ∀ a, ∃ R : SharpRealization (famExperiment hB hnull F X) a ω,
        ∀ t ∈ Icc (0 : ℝ) Hn, ∀ c, |R.path.driver t.toNNReal c| ≤ b c := by
  have hτ : IsStoppingTime ℱ (fun _ : Ω ↦ (⊤ : WithTop ℝ≥0)) := fun _ ↦ MeasurableSet.const _
  let bad : (Σ _ : Bool, CoordinateIndex (Fin 3) 2 Unit Unit) → Set Ω := fun k ↦
    {ω | (∃ t ≤ Hn, b k.2 ≤ |CompleteProjection.stoppedInnovation (famExperiment hB hnull F X)
        k.1 (@coordinateWeight _ (fun a b ↦ Classical.propDecidable (a = b)) k.2) (fun _ ↦ ⊤) t ω|) ∧
      CompleteProjection.stoppedBracket (famExperiment hB hnull F X) k.1
        (@coordinateWeight _ (fun a b ↦ Classical.propDecidable (a = b)) k.2) Hn
        (fun _ ↦ ⊤) ω ≤ ENNReal.ofReal (G k.1 k.2 ^ 2 * (Hn : ℝ))}
  have hp : ∀ k, μ.real (bad k) ≤ rowPrice (b k.2) (G k.1 k.2 ^ 2 * (Hn : ℝ)) := fun k ↦
    CompleteProjection.stopped_tail (famExperiment hB hnull F X) k.1
      (@coordinateWeight _ (fun a b ↦ Classical.propDecidable (a = b)) k.2) Hn
      (fun _ ↦ ⊤) hτ (by positivity) (hb k.2)
  have hQ : ∀ᵐ ω ∂μ, (∀ a, (famExperiment hB hnull F X).observed.path a 0 ω = pairStart) ∧
      ∀ a, Nonempty (SharpRealization (famExperiment hB hnull F X) a ω) := by
    filter_upwards [fam_initial hB hnull F X,
      sharp_native (famExperiment hB hnull F X) false (fam_floor hB hnull F X false),
      sharp_native (famExperiment hB hnull F X) true (fam_floor hB hnull F X true)] with ω h0 hA hB'
    refine ⟨h0, fun a ↦ ?_⟩
    cases a
    · obtain ⟨P, hd, hs, hi, hm, hn⟩ := hA; exact ⟨⟨P, hd, hs, hi, hm, hn⟩⟩
    · obtain ⟨P, hd, hs, hi, hm, hn⟩ := hB'; exact ⟨⟨P, hd, hs, hi, hm, hn⟩⟩
  obtain ⟨good, hgm, -, hg, hmass⟩ := finite_certificate_event μ univ MeasurableSet.univ (ε := 0)
    (by simp) bad (fun k ↦ rowPrice (b k.2) (G k.1 k.2 ^ 2 * (Hn : ℝ))) hp hQ
  refine ⟨good, hgm, by simpa using hmass, fun ω hω ↦ ⟨(hg ω hω).1.1, fun a ↦ ?_⟩⟩
  let R := Classical.choice ((hg ω hω).1.2 a)
  refine ⟨R, fun t ht c ↦ ?_⟩
  by_contra hcon
  push Not at hcon
  apply (hg ω hω).2 ⟨a, c⟩
  have hbr : CompleteProjection.stoppedBracket (famExperiment hB hnull F X) a
      (@coordinateWeight _ (fun a b ↦ Classical.propDecidable (a = b)) c) Hn
      (fun _ ↦ ⊤) ω ≤ ENNReal.ofReal (G a c ^ 2 * (Hn : ℝ)) :=
    bracket_before (famExperiment hB hnull F X) a Hn (fun _ ↦ ⊤) ω c (G a c)
      (fun s _ _ ↦ hrow a c _)
  refine ⟨⟨t.toNNReal, ?_, ?_⟩, hbr⟩
  · rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ ht.1]; exact ht.2
  · rw [R.innovation] at hcon
    change b c ≤ |CompleteProjection.innovation (famExperiment hB hnull F X) a
      (@coordinateWeight _ (fun a b ↦ Classical.propDecidable (a = b)) c)
      (ItoFiltration.stopTime ⊤ t.toNNReal) ω|
    rw [ItoFiltration.stopTime_of_le le_top, coordinate_innovation]
    exact hcon.le

end
end MindFormal.A705SharedDescriptions
