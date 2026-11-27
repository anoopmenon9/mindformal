import MindFormal.Example.PageReductions.FreshPool
import MindFormal.Example.PageReductions.ZeroReturn
set_option linter.style.header false

/-! The R3 stopping rule applied to a fixed entry of the original physical
run. It is adapted even off the readiness event; no hypothetical answer is read. -/
namespace MindFormal.PageReductions.Preparation
noncomputable section
open Set MeasureTheory
open scoped NNReal
variable {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}

def scalar (E : StateExperiment Ω N 1 Unit Unit (Flat.Coord N)) (f : Fin N)
    (t : ℝ≥0) (ω : Ω) : ℝ := mindRelation ((E.supportHistory ω).state t) f f

theorem scalar_continuous (E : StateExperiment Ω N 1 Unit Unit (Flat.Coord N))
    (f : Fin N) (ω : Ω) : Continuous (fun t ↦ scalar E f t ω) := by
  unfold scalar mindRelation
  fun_prop

theorem scalar_adapted (E : StateExperiment Ω N 1 Unit Unit (Flat.Coord N)) (f : Fin N) :
    StronglyAdapted E.ground.filtration (scalar E f) := by
  intro t
  have hm := (physicalBrownian_adapted_stopping E.own.data.toPhysicalNoiseData).1 t
  have hx : Measurable[E.ground.filtration t] (fun ω ↦
      ((E.supportHistory ω).path t).val (.inl (f,f))) :=
    (measurable_pi_apply _).comp (measurable_subtype_coe.comp hm)
  convert hx.stronglyMeasurable using 1
  funext ω
  simp [scalar,PhysicalGlobalData.state,PhysicalGlobalData.realPath,mindRelation]

def preparationTime (E : StateExperiment Ω N 1 Unit Unit (Flat.Coord N))
    (f : Fin N) (a h : ℝ≥0) : Ω → ℝ≥0 := cappedZero (scalar E f) a h

theorem preparationTime_stopping (E : StateExperiment Ω N 1 Unit Unit (Flat.Coord N))
    (f : Fin N) (a h : ℝ≥0) :
    IsStoppingTime E.ground.filtration (fun ω ↦ (preparationTime E f a h ω : WithTop ℝ≥0)) :=
  cappedZero_stopping (scalar_adapted E f) (scalar_continuous E f) a h

theorem preparationTime_bounds (E : StateExperiment Ω N 1 Unit Unit (Flat.Coord N))
    (f : Fin N) (a h : ℝ≥0) (ω : Ω) :
    a ≤ preparationTime E f a h ω ∧ preparationTime E f a h ω ≤ a+h :=
  cappedZero_bounds (scalar_continuous E f ω) a h

/-- On the readiness event the native stop's zero is the whole reserved
mutual block's zero, before any novel telling breaks the input symmetry. -/
theorem preparationTime_zero (P : Flat.Parameters N)
    (E : StateExperiment Ω N 1 Unit Unit (Flat.Coord N)) (ω : Ω)
    (hd : (E.supportHistory ω).data = canonicalPresenceData (Flat.mind P).drift)
    (F : Finset (Fin N)) (f : Fin N) (hf : f ∈ F) (a h : ℝ≥0)
    (hstart : (E.supportHistory ω).state 0 = 0)
    (hsym : ∀ i ∈ F, ∀ j ∈ F, ∀ t ∈ Icc (0 : ℝ) (a + h),
      ContentPermutation.state (Equiv.swap i j) ((E.supportHistory ω).state t) =
        (E.supportHistory ω).state t)
    (hnoise : ∀ i ∈ F, ∀ j ∈ F, ∀ k ∈ F, ∀ t ∈ Icc (0 : ℝ) (a + h),
      (E.supportHistory ω).driver t.toNNReal (.inl (i, j)) =
        (E.supportHistory ω).driver t.toNNReal (.inl (i, k)))
    (hreturn : ∃ t ≤ a + h, a ≤ t ∧ scalar E f t ω = 0) :
    ∀ i ∈ F, ∀ j ∈ F,
      mindRelation ((E.supportHistory ω).state (preparationTime E f a h ω)) i j = 0 := by
  let t := preparationTime E f a h ω
  have ht := preparationTime_bounds E f a h ω
  have hh := mutual_scalar P (E.supportHistory ω) hd F f hf t.coe_nonneg hstart
    (fun i hi j hj s hs ↦ hsym i hi j hj s ⟨hs.1,hs.2.trans (by exact_mod_cast ht.2)⟩)
    (fun i hi j hj k hk s hs ↦ hnoise i hi j hj k hk s
      ⟨hs.1,hs.2.trans (by exact_mod_cast ht.2)⟩)
  intro i hi j hj
  exact (hh i hi j hj).trans (cappedZero_contact (scalar_continuous E f ω) a h hreturn)

end
end MindFormal.PageReductions.Preparation
