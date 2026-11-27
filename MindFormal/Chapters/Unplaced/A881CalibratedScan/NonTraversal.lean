import MindTag
import MindFormal.Example.A881CalibratedScan.NonTraversal

set_option linter.style.header false
set_option linter.style.longLine false

namespace MindFormal.A881CalibratedScan
noncomputable section
open Set MeasureTheory A705SupportPrograms
open CompanionNativeSupport.ReleaseDeadline
open A617PaperConsumers.Formation (Billed billedRow)

variable {Ω : Type*} [MeasurableSpace Ω]

/-- 11.9.4, L888: the permitted repeated-winner counterfamily, on its
literal finite native horizon. Every activity, W and v diagonal loading is
strictly positive, every original innovation is bounded on the constructed
positive-probability event, and both refractory races select the same content
twice. This does not assert a forever fixed winner with positive noise.
The native sequential race supplies one focus at a time; it fails to supply
the exhaustive one-pass policy needed by the serial calibrated corner. -/
@[clause "11.9" 4]
theorem result_11_9_4_L888 (B : EquationGround Ω Coord) (hB : CompletedEquationGround B) :
    InstanceAdmission (Shared.mind Shared.amplitude) ∧
    (∀ z : InstanceArguments 6 2 Unit Unit,
      (∀ i, 0 < (Shared.mind Shared.amplitude).amplitude z (.inr (.inl i)) (.inr (.inl i))) ∧
      (∀ i j, 0 < (Shared.mind Shared.amplitude).amplitude z (.inl (i, j)) (.inl (i, j))) ∧
      (∀ i b t, 0 < (Shared.mind Shared.amplitude).amplitude z
        (.inr (.inr (.inl (i, b, t)))) (.inr (.inr (.inl (i, b, t)))))) ∧
    ∃ good : Set Ω, MeasurableSet good ∧ 0 < B.μ.real good ∧
      B.μ.real goodᶜ ≤ 567 / 10 ^ 6 ∧
      ∀ ω ∈ good,
        (∀ t ∈ Icc (0 : ℝ) horizon, ∀ d : Billed,
          |((experiment B hB).supportHistory ω).driver t.toNNReal (billedRow d)| ≤ radius) ∧
        ∀ race : Bool, ∃ t, 0 < t ∧ t ≤ 1 / 100 ∧
          ((((experiment B hB).supportHistory ω).native horizon race).search 0).event = some (t, 2) ∧
          ((((experiment B hB).supportHistory ω).native horizon race).search 1).event = some (t + 1 / 5, 2) ∧
          ∀ k, 2 ≤ k →
            ((((experiment B hB).supportHistory ω).native horizon race).search k).event = none :=
  native_repeated_winner B hB

end
end MindFormal.A881CalibratedScan
