import MindFormal.Run.ActualWriting
import MindFormal.Run.SupportRecords
import MindFormal.Run.ResidualState
import MindFormal.Run.ConditionalRoutes.Native

set_option linter.style.header false

/-! Exact episode restrictions of one constructed own-noise run. These
identities carry the entire physical array, the ordinary activity regulator,
the original innovation increments and both native clocks through a cut. -/

namespace MindFormal.AstraCarried
noncomputable section
open Set MeasureTheory
open scoped NNReal

theorem coupling_ext {H : ℝ} {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]
    {D E : PhysicalCouplingData H N n T Λ}
    (hd : D.data = E.data) (hs : D.start = E.start) (hi : D.driver = E.driver)
    (hw : D.world.read = E.world.read) (hp : D.pause = E.pause)
    (hg : D.guard = E.guard) (ho : D.score = E.score) : D = E := by
  have wx : ∀ X Y : PhysicalWorld H N, X.read = Y.read → X = Y := by
    rintro ⟨_, _, _, _⟩ ⟨_, _, _, _⟩ hh
    cases hh
    rfl
  have hworld : D.world = E.world := wx _ _ hw
  cases D
  cases E
  cases hd
  cases hs
  cases hi
  cases hworld
  cases hp
  cases hg
  cases ho
  rfl

variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]

/-- A cut stores physical coordinates and the actual unfinished pulse and
both release remainders. The original native prefix supplies the decoder. -/
def carried (E : StateExperiment Ω N n T Λ J) (t : ℝ≥0) (ω : Ω) :
    CurrentMindState N n T Λ :=
  let R := E.supportHistory ω
  let h := (R.toFinite t).coupledHistory
  (R.path t, RetainedClock.remainingPulse t (R.pause true) 0 (h true).val,
    fun c ↦ RetainedClock.remainingRelease t (R.pause c) 0 (h c).val)

theorem carried_arrays (E : StateExperiment Ω N n T Λ J) (t : ℝ≥0) (ω : Ω) :
    (carried E t ω).1.val = (E.supportHistory ω).state t := by
  change ((E.supportHistory ω).path t).val =
    ((E.supportHistory ω).path (t : ℝ).toNNReal).val
  rw [Real.toNNReal_coe]

theorem carried_measurable (E : StateExperiment Ω N n T Λ J) (t : ℝ≥0) :
    Measurable (carried E t) := by
  have hm := physicalBrownian_adapted_stopping E.own.data.toPhysicalNoiseData
  have hx := (hm.1 t).mono (E.ground.filtration.le t) le_rfl
  have hh := (hm.2.1 t).mono (E.ground.filtration.le t) le_rfl
  have hh' (c : Bool) : Measurable
      (fun ω ↦ (((E.supportHistory ω).toFinite t).coupledHistory c).val) :=
    measurable_subtype_coe.comp ((measurable_pi_apply c).comp hh)
  apply hx.prodMk
  apply Measurable.prodMk
  · exact (RetainedClock.remainingPulse_measurable t (E.mind.pause true)).comp
      (measurable_const.prodMk (hh' true))
  · apply Measurable.of_eval
    intro c
    exact (RetainedClock.remainingRelease_measurable t (E.mind.pause c)).comp
      (measurable_const.prodMk (hh' c))

/-- No equation is restarted at a calendar boundary. This includes both
signed II writers, every III value, D4, and the actual ordinary K^x increment. -/
theorem coordinate_handoff (E : StateExperiment Ω N n T Λ J) (ω : Ω)
    (c : CoordinateIndex (Fin N) n T Λ) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    let R := E.supportHistory ω
    R.state t c = R.state s c +
      (∫ r in s..t, assembledDrift R.data (R.input r) (R.pulse r) (R.state r) c) +
      (R.driver t.toNNReal c - R.driver s.toNNReal c) +
      (match c with
       | .inr (.inl i) => R.realPush t i - R.realPush s i
       | _ => 0) := by
  let R := E.supportHistory ω
  have ht := E.support_history_equation ω t (hs.trans hst) c
  have h0 := E.support_history_equation ω s hs c
  have hi := intervalIntegral.integral_add_adjacent_intervals
    (physicalGlobal_drift_coordinate_integrable R c le_rfl hs)
    (physicalGlobal_drift_coordinate_integrable R c hs hst)
  dsimp only at ht h0 ⊢
  rcases c with ij | (i | (iba | il)) <;> dsimp only at ht h0 hi ⊢ <;> linarith

/-- The displayed II integrand is the actual full writer evaluated on the
same received input, carried traces, full bank and surprise gain. -/
theorem both_writers (E : StateExperiment Ω N n T Λ J) (ω : Ω) (t : ℝ)
    (i j : Fin N) :
    let R := E.supportHistory ω
    assembledDrift R.data (R.input t) (R.pulse t) (R.state t) (.inl (i, j)) =
      actualGain R t * writerFactor R.data.β (actualPresence R j t)
        (mindActivity (R.state t) i) (actualError R i t) (mindRelation (R.state t) i j) :=
  actual_writer_drift (E.supportHistory ω) i j t

end
end MindFormal.AstraCarried
