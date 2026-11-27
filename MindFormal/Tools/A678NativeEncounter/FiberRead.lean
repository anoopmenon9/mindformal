import MindFormal.Tools.BinaryInformation
import Mathlib.MeasureTheory.MeasurableSpace.Constructions

set_option linter.style.header false

namespace MindFormal.A678NativeEncounter
noncomputable section
open Set MeasureTheory ProbabilityTheory

variable {Ω Key Y : Type*} [MeasurableSpace Ω] [MeasurableSpace Y]

/-- Equality of the complete declared received data, with no ancillary
coding coordinate. The quotient carries its final measurable structure:
an event is measurable precisely when its inverse image in the actual
experimental sample space is measurable. -/
def receivedSetoid (key : Ω → Key) : Setoid Ω := Setoid.ker key

abbrev ReceivedQuotient (key : Ω → Key) := Quotient (receivedSetoid key)

def receivedFactor (key : Ω → Key) (read : Ω → Y)
    (hf : ∀ x y, key x = key y → read x = read y) : ReceivedQuotient key → Y :=
  Quotient.lift read hf

omit [MeasurableSpace Ω] [MeasurableSpace Y] in
theorem received_factor_identifies (key : Ω → Key) (read : Ω → Y)
    (hf : ∀ x y, key x = key y → read x = read y) (ω : Ω) :
    receivedFactor key read hf (Quotient.mk'' ω) = read ω := rfl

/-- A measurable native read descends after fiber constancy has been
proved from the native equations. Fiber constancy is not inferred from
measurability and no unreceived state is appended to the key. -/
theorem received_factor_measurable (key : Ω → Key) (read : Ω → Y)
    (hf : ∀ x y, key x = key y → read x = read y) (hm : Measurable read) :
    Measurable (receivedFactor key read hf) :=
  measurable_from_quotient.mpr hm

/-- The two-error lower bound applies to every measurable native read
after its received factorization, including an own random seed in key. -/
theorem received_errors (key : Ω → Key) (P Q : Measure (ReceivedQuotient key))
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (read : Ω → Y) (hf : ∀ x y, key x = key y → read x = read y)
    (hm : Measurable read) (decision : Set Y) (hd : MeasurableSet decision) :
    1 - Page.totalVariation P Q ≤
      (P.map (receivedFactor key read hf)).real decision +
        (Q.map (receivedFactor key read hf)).real decisionᶜ := by
  have hfactor := received_factor_measurable key read hf hm
  simpa only [Measure.map_apply hfactor hd, Measure.map_apply hfactor hd.compl,
    Measure.real, preimage_compl] using
      Page.binary_errors_lower P Q (hfactor hd)

end
end MindFormal.A678NativeEncounter
