import MindFormal.Equations.ReadRecalibration
import MindFormal.Run.DiagonalOwn
set_option linter.style.header false

/-! Increasing read recalibration on the independently constructed own run.
All coefficients and state units stay fixed. The only extra hold is the
entry's admission regularity of the two composed reads. -/
namespace MindFormal
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal
namespace ReadRecalibration
variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]
variable (E : StateExperiment Ω N n T Λ J) (hO hY : ℝ → ℝ)
  (hOm : StrictMono hO) (hYm : StrictMono hY)
  (hOL : LocallyLipschitz (hO ∘ E.mind.reads.output))
  (hYL : LocallyLipschitz (hY ∘ E.mind.reads.attention))
  (hOB : ∀ R : ℝ, 0 ≤ R → ∃ K : ℝ≥0,
    LipschitzOnWith K (hO ∘ E.mind.reads.output) {z | ‖z.val‖ ≤ R})
  (hYB : ∀ R : ℝ, 0 ≤ R → ∃ K : ℝ≥0,
    LipschitzOnWith K (hY ∘ E.mind.reads.attention) {z | ‖z.val‖ ≤ R})
  (hOG : ∃ K : ℝ, 0 ≤ K ∧ ∀ z, |hO (E.mind.reads.output z)| ≤ K * (1 + ‖z.val‖))
  (hYG : ∃ K : ℝ, 0 ≤ K ∧ ∀ z, |hY (E.mind.reads.attention z)| ≤ K * (1 + ‖z.val‖))

/-- Recalibration leaves every amplitude row and argument fixed. -/
theorem primitive_amplitude (z : InstanceArguments N n T Λ) :
    (recalibrate E.mind hO hY hOL hYL).amplitude z = diagonalRows (fun _ ↦ 1)
      (E.mind.amplitude (diagonalMap (fun _ : CoordinateIndex (Fin N) n T Λ ↦ (1 : ℝ)⁻¹)
        z.1, z.2)) := by
  simp only [inv_one, diagonalMap_one,
    diagonalRows_one, recalibrate]

/-- Recalibration leaves the full extended drift fixed on every real argument. -/
theorem drift (u q : Fin N → ℝ) (s : MindState (Fin N) n T Λ) :
    assembledDrift (extendMindData (recalibrate E.mind hO hY hOL hYL).drift) u q s =
      assembledDrift (extendMindData E.mind.drift) u q s := rfl

include hOm hYm in
/-- Threshold tests keep both the awareness minimum and the output mask. -/
theorem guard_test (c : Bool) (s : MindState (Fin N) n T Λ) (i : Fin N) :
    0 ≤ E.mind.reads.guards c (physicalRetract s) i ↔
      0 ≤ (recalibrate E.mind hO hY hOL hYL).reads.guards c (physicalRetract s) i := by
  cases c
  · cases hm : E.mind.reads.outputs i <;>
      simp [PhysicalNativeReads.guards, recalibrate, hm, sub_nonneg, hOm.le_iff_le]
  · simp [PhysicalNativeReads.guards, recalibrate, sub_nonneg, hYm.le_iff_le]

include hOm hYm in
/-- Strict increase preserves all score comparisons and every tie. -/
theorem score_order (c : Bool) (s : MindState (Fin N) n T Λ) (i j : Fin N) :
    E.mind.reads.scores c (physicalRetract s) i ≤ E.mind.reads.scores c (physicalRetract s) j ↔
      (recalibrate E.mind hO hY hOL hYL).reads.scores c (physicalRetract s) i ≤
        (recalibrate E.mind hO hY hOL hYL).reads.scores c (physicalRetract s) j := by
  cases c <;> simp [PhysicalNativeReads.scores, recalibrate, hOm.le_iff_le, hYm.le_iff_le]

/-- The original experiment with recalibrated reads and thresholds. Its
admission is derived from the original primitives and composed-read hold. -/
def experiment : StateExperiment Ω N n T Λ J :=
  DiagonalOwn.experiment E (recalibrate E.mind hO hY hOL hYL)
    (admitted E.admission hO hY hOm hYm hOL hYL hOB hYB hOG hYG)
    (fun _ ↦ 1) (fun _ ↦ one_ne_zero) (fun _ ↦ rfl) (fun _ _ ↦ rfl) rfl
    (primitive_amplitude E hO hY hOL hYL)

local notation "E'" => experiment E hO hY hOm hYm hOL hYL hOB hYB hOG hYG

/-- The independently constructed own state is unchanged through the horizon. -/
theorem own_state :
    ∀ᵐ ω ∂E.ground.μ, ∀ t : ℝ≥0, t ≤ E.horizon →
      (((E').supportHistory ω).path t).val = ((E.supportHistory ω).path t).val := by
  simpa only [experiment, diagonalMap_one, ContinuousLinearMap.id_apply] using
    DiagonalOwn.own_state E (recalibrate E.mind hO hY hOL hYL)
      (admitted E.admission hO hY hOm hYm hOL hYL hOB hYB hOG hYG)
      (fun _ ↦ 1) (fun _ ↦ one_ne_zero) (fun _ ↦ rfl) (fun _ _ ↦ rfl) rfl
      (primitive_amplitude E hO hY hOL hYL) rfl
      (by simpa only [diagonalMap_one, ContinuousLinearMap.id_apply] using
        guard_test E hO hY hOm hYm hOL hYL)
      (by simpa only [diagonalMap_one, ContinuousLinearMap.id_apply] using
        score_order E hO hY hOm hYm hOL hYL)
      (by simpa only [diagonalMap_one, ContinuousLinearMap.id_apply] using drift E hO hY hOL hYL)

/-- Every timed native slot of both clocks agrees on every prefix horizon. -/
theorem own_records :
    ∀ᵐ ω ∂E.ground.μ, ∀ H : ℝ≥0, H ≤ E.horizon → ∀ c k,
      (E').supportRecord H c k ω = E.supportRecord H c k ω := by
  simpa only [experiment, diagonalMap_one, ContinuousLinearMap.id_apply] using
    DiagonalOwn.own_records E (recalibrate E.mind hO hY hOL hYL)
      (admitted E.admission hO hY hOm hYm hOL hYL hOB hYB hOG hYG)
      (fun _ ↦ 1) (fun _ ↦ one_ne_zero) (fun _ ↦ rfl) (fun _ _ ↦ rfl) rfl
      (primitive_amplitude E hO hY hOL hYL) rfl
      (by simpa only [diagonalMap_one, ContinuousLinearMap.id_apply] using
        guard_test E hO hY hOm hYm hOL hYL)
      (by simpa only [diagonalMap_one, ContinuousLinearMap.id_apply] using
        score_order E hO hY hOm hYm hOL hYL)
      (by simpa only [diagonalMap_one, ContinuousLinearMap.id_apply] using drift E hO hY hOL hYL)

/-- The same world input and native focus occur at every horizon time. -/
theorem own_input_focus :
    ∀ᵐ ω ∂E.ground.μ, ∀ t : ℝ≥0, t ≤ E.horizon →
      ((E').supportHistory ω).input t = (E.supportHistory ω).input t ∧
      ((E').supportHistory ω).pulse t = (E.supportHistory ω).pulse t := by
  simpa only [experiment, diagonalMap_one, ContinuousLinearMap.id_apply] using
    DiagonalOwn.own_input_focus E (recalibrate E.mind hO hY hOL hYL)
      (admitted E.admission hO hY hOm hYm hOL hYL hOB hYB hOG hYG)
      (fun _ ↦ 1) (fun _ ↦ one_ne_zero) (fun _ ↦ rfl) (fun _ _ ↦ rfl) rfl
      (primitive_amplitude E hO hY hOL hYL) rfl
      (by simpa only [diagonalMap_one, ContinuousLinearMap.id_apply] using
        guard_test E hO hY hOm hYm hOL hYL)
      (by simpa only [diagonalMap_one, ContinuousLinearMap.id_apply] using
        score_order E hO hY hOm hYm hOL hYL)
      (by simpa only [diagonalMap_one, ContinuousLinearMap.id_apply] using drift E hO hY hOL hYL)

/-- The whole native loading is unchanged, retaining every cross-loading. -/
theorem own_loading :
    ∀ᵐ ω ∂E.ground.μ, ∀ t : ℝ≥0, t ≤ E.horizon →
      (E').ownLoading ω t = E.ownLoading ω t := by
  simpa only [experiment, diagonalRows_one, ContinuousLinearMap.id_apply] using
    DiagonalOwn.own_loading E (recalibrate E.mind hO hY hOL hYL)
      (admitted E.admission hO hY hOm hYm hOL hYL hOB hYB hOG hYG)
      (fun _ ↦ 1) (fun _ ↦ one_ne_zero) (fun _ ↦ rfl) (fun _ _ ↦ rfl) rfl
      (primitive_amplitude E hO hY hOL hYL) rfl
      (by simpa only [diagonalMap_one, ContinuousLinearMap.id_apply] using
        guard_test E hO hY hOm hYm hOL hYL)
      (by simpa only [diagonalMap_one, ContinuousLinearMap.id_apply] using
        score_order E hO hY hOm hYm hOL hYL)
      (by simpa only [diagonalMap_one, ContinuousLinearMap.id_apply] using drift E hO hY hOL hYL)

/-- The independently constructed own driver is unchanged at every time. -/
theorem own_driver :
    ∀ᵐ ω ∂E.ground.μ, ∀ t : ℝ≥0, (E').ownPath t ω = E.ownPath t ω := by
  simpa only [experiment, diagonalMap_one, ContinuousLinearMap.id_apply] using
    DiagonalOwn.own_driver E (recalibrate E.mind hO hY hOL hYL)
      (admitted E.admission hO hY hOm hYm hOL hYL hOB hYB hOG hYG)
      (fun _ ↦ 1) (fun _ ↦ one_ne_zero) (fun _ ↦ rfl) (fun _ _ ↦ rfl) rfl
      (primitive_amplitude E hO hY hOL hYL) rfl
      (by simpa only [diagonalMap_one, ContinuousLinearMap.id_apply] using
        guard_test E hO hY hOm hYm hOL hYL)
      (by simpa only [diagonalMap_one, ContinuousLinearMap.id_apply] using
        score_order E hO hY hOm hYm hOL hYL)
      (by simpa only [diagonalMap_one, ContinuousLinearMap.id_apply] using drift E hO hY hOL hYL)

include hOm hYm in
/-- Increasing read units preserve both timed records on every continuous
path, with each threshold and tie checked by the original native rule. -/
theorem path_records {X : ℝ≥0 → Ω → MindState (Fin N) n T Λ}
    (hX : ∀ ω, Continuous fun t ↦ X t ω) (H : ℝ≥0) (ω : Ω) :
    procRecords (recalibrate E.mind hO hY hOL hYL).reads E.mind.pause
      E.admission.pause_positive hX H ω =
      procRecords E.mind.reads E.mind.pause E.admission.pause_positive hX H ω := by
  exact procRecords_map E.mind.reads E.mind.pause E.admission.pause_positive
    (recalibrate E.mind hO hY hOL hYL).reads (ContinuousMap.id _)
    (guard_test E hO hY hOm hYm hOL hYL) (score_order E hO hY hOm hYm hOL hYL) hX H ω

/-- Positive affine recalibration on the same experiment. All composed-read
regularity is proved from the original admission. -/
def affineExperiment (aO bO aY bY : ℝ) (hO : 0 < aO) (hY : 0 < aY) :
    StateExperiment Ω N n T Λ J :=
  experiment E (fun x ↦ aO*x+bO) (fun x ↦ aY*x+bY)
    (fun x y h ↦ by change aO*x+bO < aO*y+bO; nlinarith)
    (fun x y h ↦ by change aY*x+bY < aY*y+bY; nlinarith)
    (affine_local aO bO E.admission.output_lipschitz)
    (affine_local aY bY E.admission.attention_lipschitz)
    (affine_balls aO bO E.admission.output_bounded_lipschitz)
    (affine_balls aY bY E.admission.attention_bounded_lipschitz)
    (affine_growth aO bO E.admission.output_growth)
    (affine_growth aY bY E.admission.attention_growth)

end ReadRecalibration
end
end MindFormal
