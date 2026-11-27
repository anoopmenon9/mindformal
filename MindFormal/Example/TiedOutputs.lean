import MindFormal.Run.RationalRun
set_option linter.style.header false
set_option linter.style.whitespace false
set_option synthInstance.maxSize 4096

/-!
03.10: an admitted mind whose two output reads are the same constant. Two contents, one value
element, one horizon and one trace rate; every coefficient as in the two-content example; both
contents are outputs with action read O = 0 (zero activity and value weights) and action bar
ω = 0; eight independent innovations. Its run, at any positive noise, has both outputs eligible
with equal scores at the first action release on every realization: the state's continuous noise
does not prevent a tie, and the fixed order selects the first output.
-/

namespace MindFormal
noncomputable section
open Set MeasureTheory RationalMind

/-- 03.10: the two-content mind with constant, equal output reads. -/
def tiedRational : RationalMind 2 1 (Fin 1) (Fin 1) (Fin 8) where
  horizons := [0]
  rates := [0]
  ν := 1
  σ := 1
  g := 1/4
  β := 1/2
  η := fun _ ↦ 1/2
  τ := fun _ ↦ 1
  rate := fun _ ↦ 1
  driveInput := 1
  driveFocus := 1/2
  residue := fun _ ↦ 0
  presence := fun _ ↦ 1
  delivery := fun _ _ ↦ 0
  response := fun _ _ ↦ 1
  gainFloor := 1
  gainWeight := fun _ _ ↦ 0
  gainCap := 0
  sensed := Finset.univ
  primary := ∅
  attentionActivity := 1
  attentionValue := fun _ _ ↦ 0
  outputActivity := 0
  outputValue := fun _ _ ↦ 0
  outputs := fun _ ↦ true
  awarenessBar := 1/8
  attentionBar := 1/2
  actionBar := 0
  pause := fun _ ↦ 1
  loading := fun c j ↦ match c with
    | .inl (i, k) => if j.val = 2 * i.val + k.val then 1 else 0
    | .inr (.inl i) => if j.val = 4 + i.val then 1 else 0
    | .inr (.inr (.inl (i, _, _))) => if j.val = 6 + i.val then 1 else 0
    | .inr (.inr (.inr _)) => 0
  start := fun c ↦ match c with
    | .inr (.inl _) => 1/4
    | .inr (.inr (.inr _)) => 1/4
    | _ => 0
  schedule := [⟨1, fun _ ↦ [1/2], fun _ ↦ 0⟩]

theorem tiedRational_admissible : tiedRational.Admissible := by decide +kernel

theorem tiedRational_wellPosed : tiedRational.WellPosed := by decide +kernel

theorem tiedRational_sensed : tiedRational.sensed = Finset.univ := rfl

variable {Ω : Type*} [MeasurableSpace Ω]

/-- 03.10: the tied mind run as an admitted experiment at noise size one. -/
def tiedExperiment (G : EquationGround Ω (Fin 8)) (hG : CompletedEquationGround G) :
    AdmittedExperiment Ω 2 1 (Fin 1) (Fin 1) (Fin 8) :=
  tiedRational.experiment tiedRational_admissible tiedRational_wellPosed tiedRational_sensed
    one_pos G hG

/-- 03.10: on every realization and every horizon, both outputs are eligible at the first action
release with equal scores, and the first action search selects output 0 there by the fixed
order. -/
theorem tied_first_action (G : EquationGround Ω (Fin 8)) (hG : CompletedEquationGround G)
    (z : Ω) {H : ℝ} (hH : 0 ≤ H) :
    let S := (tiedExperiment G hG).data.toPhysicalBrownianData
    let D := S.globalData z
    (∀ j, 0 ≤ S.reads.guards false (D.realPath 0) j) ∧
      (∀ j, S.reads.scores false (D.realPath 0) j = S.reads.scores false (D.realPath 0) 0) ∧
      ((D.native H false).search 0).event = some (0, 0) := by
  intro S D
  have hg (s : PhysicalState 2 1 (Fin 1) (Fin 1)) (j : Fin 2) : S.reads.guards false s j = 0 := by
    change (if tiedRational.outputs j then readMap tiedRational.outputActivity
      tiedRational.outputValue (physicalReadState j s) - (tiedRational.actionBar : ℝ) else -1) = 0
    simp [tiedRational, readMap, linearRead_apply]
  have hsc (s : PhysicalState 2 1 (Fin 1) (Fin 1)) (j : Fin 2) : S.reads.scores false s j = 0 := by
    change readMap tiedRational.outputActivity tiedRational.outputValue (physicalReadState j s) = 0
    simp [tiedRational, readMap, linearRead_apply]
  have hrel : (D.native H false).release 0 = 0 := (D.native H false).initial_release
  refine ⟨fun j ↦ (hg _ j).ge, fun j ↦ by rw [hsc, hsc], ?_⟩
  have hg' (s : PhysicalState 2 1 (Fin 1) (Fin 1)) (j : Fin 2) : D.reads.guards false s j = 0 :=
    hg s j
  have hsc' (s : PhysicalState 2 1 (Fin 1) (Fin 1)) (j : Fin 2) : D.reads.scores false s j = 0 :=
    hsc s j
  have h := (native_release_iff ((D.native H false).search 0) (by rw [hrel]; exact hH) 0).mpr
    ⟨by rw [hrel, hg'], fun j _ ↦ by rw [hrel, hsc', hsc'], fun j _ _ ↦ Fin.zero_le j⟩
  rw [h, hrel]

end
end MindFormal
