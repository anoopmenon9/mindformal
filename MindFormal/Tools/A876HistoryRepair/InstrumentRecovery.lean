import Mathlib.MeasureTheory.Measure.Map

set_option linter.style.header false

/-! Recovery on a declared instrument uses only the measurable value-level
sets of the quantity being recovered. No final measurable structure on the
instrument, or measurable descent of arbitrary instrument subsets, is assumed. -/

namespace MindFormal.A876HistoryRepair
noncomputable section
open Set MeasureTheory

/-- Constancy of a quantity on the fibers of the declared observation. -/
def FiberConstant {M I V : Type*} (observe : M → I) (quantity : M → V) : Prop :=
  ∀ m m', observe m = observe m' → quantity m = quantity m'

/-- Quantity-specific implementation data: images of its measurable value
levels are measurable in the declared instrument. This condition mentions
only sets of the form `observe '' (quantity ⁻¹' s)`, not arbitrary subsets
of the instrument and not a putative recovery function. -/
def MeasurableLevels {M I V : Type*} [MeasurableSpace I] [MeasurableSpace V]
    (observe : M → I) (quantity : M → V) : Prop :=
  ∀ s : Set V, MeasurableSet s → MeasurableSet (observe '' (quantity ⁻¹' s))

theorem factorization_iff {M I V : Type*} (observe : M → I)
    (onto : Function.Surjective observe) (quantity : M → V) :
    (∃ recover : I → V, ∀ m, recover (observe m) = quantity m) ↔
      FiberConstant observe quantity := by
  constructor
  · rintro ⟨recover, hr⟩ m m' he
    rw [← hr m, ← hr m', he]
  · intro hc
    let pick : I → M := fun i ↦ Classical.choose (onto i)
    have hpick (i : I) : observe (pick i) = i := Classical.choose_spec (onto i)
    exact ⟨quantity ∘ pick, fun m ↦ hc _ m (hpick (observe m))⟩

/-- For a surjective instrument and a genuine factor, the quantity's level
image is exactly the factor's preimage. This proves both necessity and
sufficiency of the quantity-specific measurable-level data. -/
theorem level_image_eq_preimage {M I V : Type*} (observe : M → I)
    (onto : Function.Surjective observe) (quantity : M → V) (recover : I → V)
    (factor : ∀ m, recover (observe m) = quantity m) (s : Set V) :
    observe '' (quantity ⁻¹' s) = recover ⁻¹' s := by
  ext i
  constructor
  · rintro ⟨m, hm, rfl⟩
    simpa only [mem_preimage, factor] using hm
  · intro hi
    obtain ⟨m, rfl⟩ := onto i
    exact ⟨m, by simpa only [mem_preimage, ← factor m] using hi, rfl⟩

/-- Measurable recovery is characterized without assuming it: algebraic
fiber constancy and the quantity's measurable level images are jointly
necessary and sufficient, for any declared instrument measurable space. -/
theorem measurable_factorization_iff {M I V : Type*}
    [MeasurableSpace I] [MeasurableSpace V] (observe : M → I)
    (onto : Function.Surjective observe) (quantity : M → V) :
    (∃ recover : I → V, Measurable recover ∧
      ∀ m, recover (observe m) = quantity m) ↔
      FiberConstant observe quantity ∧ MeasurableLevels observe quantity := by
  constructor
  · rintro ⟨recover, hm, hr⟩
    refine ⟨(factorization_iff observe onto quantity).mp ⟨recover, hr⟩, ?_⟩
    intro s hs
    rw [level_image_eq_preimage observe onto quantity recover hr s]
    exact hm hs
  · rintro ⟨hc, hl⟩
    obtain ⟨recover, hr⟩ := (factorization_iff observe onto quantity).mpr hc
    refine ⟨recover, ?_, hr⟩
    intro s hs
    rw [← level_image_eq_preimage observe onto quantity recover hr s]
    exact hl s hs

theorem measurable_recovery_iff_of_levels {M I V : Type*}
    [MeasurableSpace I] [MeasurableSpace V] (observe : M → I)
    (onto : Function.Surjective observe) (quantity : M → V)
    (levels : MeasurableLevels observe quantity) :
    (∃ recover : I → V, Measurable recover ∧
      ∀ m, recover (observe m) = quantity m) ↔ FiberConstant observe quantity := by
  rw [measurable_factorization_iff observe onto quantity]
  exact and_iff_left levels

/-- The controlled profile retains the complete record distribution for
each member of the declared allowed experiment family. -/
def controlledProfile {P M R : Type*} [MeasurableSpace R]
    (law : P → M → Measure R) (allowed : Set P) (m : M) : allowed → Measure R :=
  fun p ↦ law p m

def controlledObservation {P M R : Type*} [MeasurableSpace R]
    (law : P → M → Measure R) (allowed : Set P) (m : M) :
    Set.range (controlledProfile law allowed) :=
  ⟨controlledProfile law allowed m, ⟨m, rfl⟩⟩

theorem controlledObservation_surjective {P M R : Type*} [MeasurableSpace R]
    (law : P → M → Measure R) (allowed : Set P) :
    Function.Surjective (controlledObservation law allowed) := by
  rintro ⟨_, m, rfl⟩
  exact ⟨m, rfl⟩

theorem controlledObservation_eq_iff {P M R : Type*} [MeasurableSpace R]
    (law : P → M → Measure R) (allowed : Set P) (m m' : M) :
    controlledObservation law allowed m = controlledObservation law allowed m' ↔
      ∀ p ∈ allowed, law p m = law p m' := by
  constructor
  · intro h p hp
    exact congrFun (congrArg Subtype.val h) ⟨p, hp⟩
  · intro h
    apply Subtype.ext
    funext p
    exact h p p.property

end
end MindFormal.A876HistoryRepair
