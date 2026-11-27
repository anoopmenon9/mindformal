import MindFormal.Chapters.Ch04.RetainedMeans
import MindFormal.Equations.AssembledDrift
set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal
noncomputable section
open Set MeasureTheory
open scoped NNReal

variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]
  {𝒩 : NoiseCase Ω (CoordinateIndex (Fin N) n T Λ) J}

/-- 04.33 TC6--TC13: on ONE constructed event the calibrated wrong
read occurs and every later renewal of the examined content is excluded,
with its pulse expired by finish+rho. retainedWrongReadCalibration is the
missing TC3--TC6 full-pool native-read step. otherContentWearCalibration is
the missing TC8--TC10 transformed III bound INCLUDING all other contents;
its score margin is explicit. No one-thought formula is used in its place. -/
theorem live_04_33 (C : LearningRun Ω N n T Λ J 𝒩)
    (hY : LocallyLipschitz C.data.reads.attention) (examined wrong : Fin N)
    (k : ℕ) {L U finish : ℝ}
    (retainedWrongReadCalibration : LearningWindowCalibration C k wrong L U)
    (otherContentWearCalibration : ∀ z ∈ C.good, ∀ t ∈ Icc finish (C.horizon : ℝ),
      C.refAttention z examined t < C.data.reads.attentionBar-C.control.scoreError _ hY) :
    1-C.control.failure ≤ C.data.μ.real {z | z ∈ C.act k wrong L U ∧
      (∀ j t, finish ≤ t → ((C.focus z).search j).event ≠ some (t,examined)) ∧
      (∀ t ∈ Icc 0 (C.horizon : ℝ), finish+C.data.pause true ≤ t →
        (C.data.toPhysicalNoiseData.globalData z).pulse t examined = 0)} := by
  refine (learningRun_good_spec C).2.1.trans (measureReal_mono ?_)
  intro z hz
  exact ⟨learningRun_window_on_good C k wrong retainedWrongReadCalibration.margins
    retainedWrongReadCalibration.release hz,
    learningRun_focus_excluded C hY examined otherContentWearCalibration z hz,
    learningRun_focus_pulse_end C hY examined otherContentWearCalibration z hz⟩

/-- 04.33 TC11: a full-state reference net decline exceeding 2E gives
actual net decline of the chosen activity or learned link on the common
event. valueDriveCutCalibration names the missing complete value-dependent
drive, pool and both-writer bounds. No monotonicity of Brownian paths is asserted. -/
theorem live_04_33_cut (C : LearningRun Ω N n T Λ J 𝒩)
    (j : CoordinateIndex (Fin N) n T Λ) {s t : ℝ}
    (hs : s ∈ Icc 0 (C.horizon : ℝ)) (ht : t ∈ Icc 0 (C.horizon : ℝ))
    (valueDriveCutCalibration : ∀ z ∈ C.good,
      C.refCoordinate z j t+2*C.control.error < C.refCoordinate z j s) :
    1-C.control.failure ≤ C.data.μ.real {z | C.coordinate z j t < C.coordinate z j s} := by
  refine (learningRun_good_spec C).2.1.trans (measureReal_mono ?_)
  intro z hz
  have hd := (abs_le.mp (learningRun_coordinate_distance C z hz j t ht)).2
  have hs' := (abs_le.mp (learningRun_coordinate_distance C z hz j s hs)).1
  have hm := valueDriveCutCalibration z hz
  change C.coordinate z j t < C.coordinate z j s
  linarith

end
end MindFormal
