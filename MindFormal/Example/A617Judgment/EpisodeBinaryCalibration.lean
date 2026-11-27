import MindFormal.Example.A617Judgment.EpisodeCalibrationBattery
import MindFormal.Tools.A617Judgment.EpisodeBinary
set_option linter.style.header false

namespace MindFormal.A617Judgment.EpisodeFamily
noncomputable section
open MeasureTheory Episodes
open scoped BigOperators NNReal
attribute [local instance] Classical.decEq Classical.propDecidable
local instance : DecidableEq (Fin 2) := Classical.decEq _
variable {Ω : Type*} [MeasurableSpace Ω]

def BinaryCalibrationBattery (B : EquationGround Ω (Coord 4)) (hB : CompletedEquationGround B)
    (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (ε qfail : ℝ) : Prop :=
  ∃ P : Parameters, ∃ U s : ℝ, 0 < U ∧ 0 < s ∧
    s = probabilityUnit (1/2-P.activity.g)
      (amplitude P U*b*P.rate/((P.rate+a)*(P.rate+b))) P.activity.σ ∧
    ∀ (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1),
      let R := binaryTable r a b hr0 hr1 ha hb
      ∀ (q : ℝ≥0) (hq : 0 < (q : ℝ))
        (hcap : ∀ i, -(q : ℝ) ≤ (presentationGenerator R binaryLabel).Q i i)
        (clock : ClockRealization B q ((presentationGenerator R binaryLabel).markLaw q hq hcap)),
      ∃ C : TrainingRead (presentationGenerator R binaryLabel)
          (presentationOccupancy R binaryLabel),
        C.P.activity.σ = P.activity.σ ∧ C.P.activity.g = P.activity.g ∧ C.P.rate = P.rate ∧
        C.D.U = U ∧ calibrationUnit R C = s ∧ 2*C.price q < qfail ∧
        NativeCalibrationBattery B hB R binaryLabel q hq hcap clock C s ε qfail 0

theorem binary_calibration_battery (B : EquationGround Ω (Coord 4)) (hB : CompletedEquationGround B)
    (a b : ℝ) (ha : 0 < a) (hb : 0 < b) {ε qfail : ℝ}
    (hε : 0 < ε) (hqfail : 0 < qfail) : BinaryCalibrationBattery B hB a b ha hb ε qfail := by
  let R0 := binaryTable (1/2) a b (by norm_num) (by norm_num) ha hb
  obtain ⟨P,U,s,hU,hs,hsform,hcommon⟩ :=
    finite_common_native_battery B hB R0 binaryLabel hε hqfail 0
  have hc : R0.calibrationCoefficient (amplitude P U) P.rate =
      amplitude P U*b*P.rate/((P.rate+a)*(P.rate+b)) := by
    dsimp only [Table.calibrationCoefficient,R0,binaryTable]
    norm_num only [Fintype.card_fin,Nat.cast_ofNat]
    field_simp
  rw [hc] at hsform
  refine ⟨P,U,s,hU,hs,hsform,?_⟩
  intro r hr0 hr1 R q hq hcap clock
  obtain ⟨C,hσ,hg,hr,hCU,hunit,hprice,hread⟩ := hcommon R rfl rfl
    (binaryTable_balanced r a b hr0 hr1 ha hb) q hq hcap clock
  exact ⟨C,hσ,hg,hr,hCU,hunit,by simpa using hprice,hread⟩

end
end MindFormal.A617Judgment.EpisodeFamily
