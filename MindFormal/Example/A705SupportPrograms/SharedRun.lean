import MindFormal.Example.A705SupportPrograms.SharedMind
import MindFormal.Example.A617PaperConsumers.FormationCoefficients
import MindFormal.Run.NativeWindow

set_option linter.style.header false
set_option linter.style.longLine false

/-! The shared completion's actual run in any world: its constants, start, constant gain, presence,
raw input, relation and value writers, native guards and pauses, with every coordinate retained. -/
namespace MindFormal.A705SupportPrograms.Shared
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

open A617PaperConsumers.Formation (drive Values drive_bounds valueRow ValueRows valueCorrection
  correction_bound)

/-- State-level: the relation prediction is bounded by the row's links. -/
theorem prediction_bound (z : MindState (Fin 6) 2 Unit Unit) {W X : ℝ}
    (hz : PhysicalMindState z) (hx : ∀ i, mindActivity z i ≤ X)
    (hW : ∀ i j, |mindRelation z i j| ≤ W) (i : Fin 6) :
    |∑ j, mindRelation z i j * mindActivity z j| ≤ 6 * (W * X) := by
  have hW0 := (abs_nonneg _).trans (hW i i)
  calc
    _ ≤ ∑ j, |mindRelation z i j * mindActivity z j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j : Fin 6, W * X := Finset.sum_le_sum fun j _ ↦ by
      rw [abs_mul, abs_of_nonneg (hz.1 j)]
      exact mul_le_mul (hW i j) (hx j) (hz.1 j) hW0
    _ = _ := by simp

/-- The full II coefficient with constant gain `.01`, presence `r`, `β = .99`, every pulse and
arbitrary values. -/
theorem relation_drift_bound (z : MindState (Fin 6) 2 Unit Unit) (u q : Fin 6 → ℝ) {U W : ℝ}
    (hz : PhysicalMindState z) (hx : ∀ i, mindActivity z i ≤ 1)
    (hr : ∀ i, mindTrace z i () ≤ 1) (hW : ∀ i j, |mindRelation z i j| ≤ W)
    (hu : ∀ i, 0 ≤ u i ∧ u i ≤ U) (hq : ∀ i, q i ∈ ({0, 1} : Set ℝ)) (i j : Fin 6) :
    |assembledDrift (canonicalPresenceData (mind amplitude).drift) u q z (.inl (i, j))| ≤
      (1 / 100 : ℝ) * ((1 / 100) * (U + 201 / 10000 + 6 * W) + (99 / 100) * (1 + W)) := by
  let d := canonicalPresenceData (mind amplitude).drift
  have hW0 : 0 ≤ W := (abs_nonneg _).trans (hW i j)
  have hβ : d.β = (99 / 100 : ℝ) := by
    norm_num [d, mind, base, A617PaperConsumers.Formation.base, RationalMind.toInstance,
      EquationInstance.drift, canonicalPresenceData]
  have hp0 : d.presence (mindTrace z j) = mindTrace z j () := by
    simp [d, mind, base, A617PaperConsumers.Formation.base, RationalMind.toInstance,
      EquationInstance.drift, canonicalPresenceData]
  have hC : |d.presence (mindTrace z j)| ≤ 1 := by
    rw [hp0]; exact abs_le.mpr ⟨by linarith [hz.2 j ()], hr j⟩
  have hp := prediction_bound z hz hx hW i
  have hd := drive_bounds (hu i).1 (hq i) (mindValue z i)
  have hU0 : 0 ≤ U := (hu i).1.trans (hu i).2
  have he : |d.drive (u i) (q i) (mindValue z i)| ≤ U + 201 / 10000 := by
    change |drive (u i) (q i) (mindValue z i)| ≤ _
    exact abs_le.mpr ⟨by linarith [hd.1, (hu i).1], by linarith [hd.2, (hu i).2]⟩
  have hM : d.gain (fun a b ↦ |assembledResidual d u z a b|) = 1 / 100 := by
    simp [d, canonicalPresenceData, EquationInstance.drift, mind, A617PaperConsumers.Formation.gain]
  have hdrift : assembledDrift d u q z (.inl (i, j)) =
      ((1 - d.β) * d.presence (mindTrace z j) *
        (d.drive (u i) (q i) (mindValue z i) - ∑ l, mindRelation z i l * mindActivity z l) +
        d.β * mindActivity z i * (d.presence (mindTrace z j) - mindRelation z i j)) *
        d.gain (fun a b ↦ |assembledResidual d u z a b|) := rfl
  rw [hdrift, hM, hβ]
  have hfirst : |(1 - 99 / 100) * d.presence (mindTrace z j) *
      (d.drive (u i) (q i) (mindValue z i) - ∑ l, mindRelation z i l * mindActivity z l)| ≤
      (1 / 100 : ℝ) * (U + 201 / 10000 + 6 * W) := by
    rw [abs_mul, abs_mul]
    have h1 : |(1 - 99 / 100 : ℝ)| = 1 / 100 := by norm_num
    rw [h1]
    have hs : |d.drive (u i) (q i) (mindValue z i) - ∑ l, mindRelation z i l * mindActivity z l| ≤
        U + 201 / 10000 + 6 * W :=
      (abs_sub _ _).trans (add_le_add he (by linarith [hp]))
    have hh := mul_le_mul hC hs (abs_nonneg _) (by norm_num)
    nlinarith [abs_nonneg (d.drive (u i) (q i) (mindValue z i) -
      ∑ l, mindRelation z i l * mindActivity z l)]
  have hsecond : |(99 / 100 : ℝ) * mindActivity z i *
      (d.presence (mindTrace z j) - mindRelation z i j)| ≤ (99 / 100) * (1 + W) := by
    rw [abs_mul, abs_mul, abs_of_nonneg (hz.1 i)]
    have hs : |d.presence (mindTrace z j) - mindRelation z i j| ≤ 1 + W :=
      (abs_sub _ _).trans (add_le_add hC (hW i j))
    have hx' := hx i
    have hx0 := hz.1 i
    nlinarith [abs_nonneg (d.presence (mindTrace z j) - mindRelation z i j)]
  rw [abs_mul]
  have hsum := (abs_add_le _ _).trans (add_le_add hfirst hsecond)
  rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 100)]
  nlinarith [abs_nonneg ((1 - 99 / 100) * d.presence (mindTrace z j) *
      (d.drive (u i) (q i) (mindValue z i) - ∑ l, mindRelation z i l * mindActivity z l) +
      99 / 100 * mindActivity z i * (d.presence (mindTrace z j) - mindRelation z i j))]

/-- The raw input differs from the received input by at most the drive surplus, the residue and the
prediction. -/
theorem input_perturbation (z : MindState (Fin 6) 2 Unit Unit) (u q : Fin 6 → ℝ) {W X : ℝ}
    (hz : PhysicalMindState z) (hx : ∀ i, mindActivity z i ≤ X)
    (hr : ∀ i, mindTrace z i () ≤ 1) (hW : ∀ i j, |mindRelation z i j| ≤ W)
    (hu : ∀ i, 0 ≤ u i) (hq : ∀ i, q i ∈ ({0, 1} : Set ℝ)) (i : Fin 6) :
    |assembledInputs (canonicalPresenceData (mind amplitude).drift) u q z i - u i| ≤
      211 / 10000 + 6 * (W * X) := by
  let d := canonicalPresenceData (mind amplitude).drift
  have hp := prediction_bound z hz hx hW i
  have hd := drive_bounds (hu i) (hq i) (mindValue z i)
  have hres : d.residue (mindTrace z i) = mindTrace z i () / 1000 := by
    simp [d, mind, base, A617PaperConsumers.Formation.base, RationalMind.toInstance,
      EquationInstance.drift, canonicalPresenceData]
    ring
  have hJ : assembledInputs d u q z i =
      max (drive (u i) (q i) (mindValue z i) + mindTrace z i () / 1000 +
        ∑ j, mindRelation z i j * mindActivity z j) 0 := by
    norm_num [d, assembledInputs, rawInput, canonicalPresenceData, mind, base,
      A617PaperConsumers.Formation.base, RationalMind.toInstance, EquationInstance.drift,
      positivePartTransform, oneContentDriftData]
    ring_nf
  rw [hJ]
  have hr0 := hz.2 i ()
  have hr1 := hr i
  have hpa := abs_le.mp hp
  have hW0 : 0 ≤ W := (abs_nonneg _).trans (hW i i)
  have hX0 : 0 ≤ X := (hz.1 i).trans (hx i)
  have hWX : 0 ≤ W * X := mul_nonneg hW0 hX0
  have hu0 := hu i
  rcases le_total 0 (drive (u i) (q i) (mindValue z i) + mindTrace z i () / 1000 +
      ∑ j, mindRelation z i j * mindActivity z j) with h | h
  · rw [max_eq_left h, abs_le]; constructor <;> nlinarith
  · rw [max_eq_right h, abs_le]; constructor <;> nlinarith

variable (G : PhysicalGlobalData 6 2 Unit Unit)
  (hdata : G.data = canonicalPresenceData (mind amplitude).drift)
  (hreads : G.reads = (mind amplitude).reads)
  (hstart : G.state 0 = (A617PaperConsumers.Formation.start : PhysicalState 6 2 Unit Unit).val)

include hdata in
theorem physical_constants :
    G.data.activity.ν = 100 ∧ G.data.activity.σ = 1 ∧
    G.data.activity.g = 1 / 10 ∧ G.data.rate () = 10 ∧ G.data.β = 99 / 100 := by
  rw [hdata]
  norm_num [canonicalPresenceData, mind, base, A617PaperConsumers.Formation.base,
    RationalMind.toInstance, EquationInstance.drift]

include hreads in
theorem action_guard (t : ℝ) (i : Fin 6) :
    G.reads.guards false (G.realPath t) i =
      if i.val < 3 then G.x t i + G.v t i 0 () - G.v t i 1 () - 3 / 10 else -1 := by
  rw [hreads]
  norm_num [mind, base, A617PaperConsumers.Formation.base, RationalMind.toInstance,
    PhysicalNativeReads.guards, RationalMind.readMap, physicalReadState, linearForm_apply,
    linearRead_apply, PhysicalGlobalData.x, PhysicalGlobalData.v, PhysicalGlobalData.state,
    PhysicalGlobalData.realPath, Fin.sum_univ_succ]
  split_ifs <;> ring

include hreads in
theorem action_score (t : ℝ) (i : Fin 6) :
    G.reads.scores false (G.realPath t) i = G.x t i + G.v t i 0 () - G.v t i 1 () := by
  rw [hreads]
  norm_num [mind, base, A617PaperConsumers.Formation.base, RationalMind.toInstance,
    PhysicalNativeReads.scores, RationalMind.readMap, physicalReadState, linearForm_apply,
    linearRead_apply, PhysicalGlobalData.x, PhysicalGlobalData.v, PhysicalGlobalData.state,
    PhysicalGlobalData.realPath, Fin.sum_univ_succ]
  ring

include hstart in
theorem start_activity (i : Fin 6) : G.x 0 i = 0 := by
  change G.state 0 (.inr (.inl i)) = 0
  rw [hstart]
  simp [A617PaperConsumers.Formation.start, A617PaperConsumers.Formation.initial]

include hstart in
theorem start_trace (i : Fin 6) : G.r 0 i () = 0 := by
  change G.state 0 (.inr (.inr (.inr (i, ())))) = 0
  rw [hstart]
  simp [A617PaperConsumers.Formation.start, A617PaperConsumers.Formation.initial]

include hstart in
theorem start_value (i : Fin 6) (b : Fin 2) : G.v 0 i b () = 0 := by
  change G.state 0 (.inr (.inr (.inl (i, b, ())))) = 0
  rw [hstart]
  simp [A617PaperConsumers.Formation.start, A617PaperConsumers.Formation.initial]

include hstart in
theorem start_relation (i j : Fin 6) :
    G.W 0 i j = (A617PaperConsumers.Formation.initialRelation i j : ℝ) := by
  change G.state 0 (.inl (i, j)) = _
  rw [hstart]
  simp [A617PaperConsumers.Formation.start, A617PaperConsumers.Formation.initial]

end
end MindFormal.A705SupportPrograms.Shared
