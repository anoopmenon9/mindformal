import MindFormal.Run.A699Shared.NativeInitial
import MindFormal.Run.A699Shared.NativeSplit
import MindFormal.Tools.A699Shared.SplitBounds
import MindTag
set_option linter.style.header false

namespace MindFormal.A699Shared
noncomputable section

/-- 10.10.8; L699, G08. P: every supplied complete native experiment on
its original Brownian ground, any finite concept set and closed horizon.
H: the physical activity floor is zero with no upper regulator; specified
entering activities; deterministic integrable full-target enclosures on a
priced event until the first concept arrives. The independent branch takes
the printed constant activity rows and independence of those ORIGINAL
innovations. Other writers, loadings, clocks and returned input stay in E.
C: the constructed scalar reflected first-hit laws give the closed-interval
Stieltjes lower and upper products, with strict survival 1-F(t) and weak
survival 1-F(t-). Earlier-priority rivals are strict, later rivals weak;
all-weak gives non-exclusive first labels. One enclosure charge is paid.
The dependence-free branch copies arbitrary adapted native innovations and
gives every split-time lower bound and the own-hit upper bound; verified
scalar bounds and their supremum preserve the result. Actual initial atoms
and exact initially-aware/zero-deadline label probabilities are included,
as are the scalar atom at zero, its zero left value, and no-hit mass at
infinity. There is no subthreshold or positive-horizon restriction.
Sol instantiates NativeRaceEnclosure from its complete writer bounds and
chooses the strict-rival mask from the printed priority order. These are
actual native events and constructed comparison laws, not supplied CDFs.
Supplied steps: none; G10's separate Gaussian-integral evaluation is not
an input to this race identity. -/
@[clause "10.10" 8]
theorem result_10_10_8_L699 :
    (type_of% (@native_comparison_race)) ∧
    (type_of% (@native_adapted_comparison_split)) ∧
    (type_of% (@split_bound_substitution)) ∧
    (type_of% (@split_bound_sup)) ∧
    (type_of% (@native_start_nonnegative)) ∧
    (type_of% (@native_initial_atoms)) ∧
    (type_of% (@native_initial_race)) ∧
    (type_of% (@movingPassageLaw_initial)) ∧
    (type_of% (@survivalSet_mass)) ∧
    (type_of% (@compactFirstHit_finite_or_top)) ∧
    (type_of% (@nativeConceptTimes_measurable)) ∧
    (type_of% (@nativeDriver_measurable)) :=
  ⟨@native_comparison_race, @native_adapted_comparison_split,
    @split_bound_substitution, @split_bound_sup, @native_start_nonnegative,
    @native_initial_atoms, @native_initial_race, @movingPassageLaw_initial,
    @survivalSet_mass, @compactFirstHit_finite_or_top,
    @nativeConceptTimes_measurable, @nativeDriver_measurable⟩

end
end MindFormal.A699Shared
