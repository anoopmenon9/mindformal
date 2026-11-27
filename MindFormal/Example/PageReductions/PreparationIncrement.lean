import MindFormal.Example.PageReductions.PreparationDrift
import MindFormal.Example.PageReductions.ZeroReturnProbability
import MindFormal.Example.PageReductions.FlatNoise
set_option linter.style.header false

/-! The original scalar Z's drift increment, including the first segment
used for its entering Gaussian-tail bound. -/
namespace MindFormal.PageReductions.Preparation
noncomputable section
open Set MeasureTheory
open scoped NNReal
variable {N : ℕ}

theorem fresh_increment (P : Flat.Parameters N) (hsat : P.saturated = false)
    (R : PhysicalGlobalData N 1 Unit Unit)
    (hd : R.data = canonicalPresenceData (Flat.mind P).drift)
    {a t K X d : ℝ} (ha : 0 ≤ a) (hat : a ≤ t) (f : Fin N)
    (hx : ∀ s ∈ Icc a t, ∀ i, mindActivity (R.state s) i ≤ X)
    (hW : ∀ s ∈ Icc a t, ∀ i j, |mindRelation (R.state s) i j| ≤ K)
    (hxf : ∀ s ∈ Icc a t, mindActivity (R.state s) f ≤ d)
    (hrf : ∀ s ∈ Icc a t, mindTrace (R.state s) f () ≤ d)
    (hu : ∀ s ∈ Ioc a t, R.input s f = 0) (hq : ∀ s ∈ Ioc a t, R.pulse s = 0) :
    |mindRelation (R.state t) f f-mindRelation (R.state a) f f-
      (R.driver t.toNNReal (.inl (f,f))-R.driver a.toNNReal (.inl (f,f)))| ≤
        driftPrice P d K X*(t-a) := by
  have hi := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := a) (b := t) (C := driftPrice P d K X)
    (f := fun s ↦ assembledDrift R.data (R.input s) (R.pulse s) (R.state s) (.inl (f,f)))
    (by
      intro s hs
      rw [uIoc_of_le hat] at hs
      rw [Real.norm_eq_abs,hd,hq s hs]
      exact fresh_drift P hsat (R.state s) (R.input s) (R.realPath s).property
        (hx s ⟨hs.1.le,hs.2⟩) (hW s ⟨hs.1.le,hs.2⟩) f f
        (hu s hs) (hxf s ⟨hs.1.le,hs.2⟩) (hrf s ⟨hs.1.le,hs.2⟩))
  change |R.state t (.inl (f,f))-R.state a (.inl (f,f)) - _| ≤ _
  rw [physicalGlobal_increment R (.inl (f,f)) rfl ha hat]
  simpa only [add_sub_cancel_right,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hat)] using hi

variable {Ω : Type*} [MeasurableSpace Ω]

/-- A relation coordinate with the allowed constant loading is the declared
positive scalar Brownian source on the same original experiment. -/
theorem own_relation_driver (P : Flat.Parameters N)
    (B : EquationGround Ω (Flat.Coord N)) (hB : CompletedEquationGround B)
    (H : ℝ≥0) (W : ConstructedWorld (Flat.mind P) B) (f : Fin N) :
    ∀ᵐ ω ∂B.μ, ∀ t ≤ H,
      ((Flat.experimentWorld P B hB H W).supportHistory ω).driver t (.inl (f,f)) =
        P.noise (.inl (f,f))*B.brownian (P.source (.inl (f,f))) t ω := by
  let E := Flat.experimentWorld P B hB H W
  filter_upwards [E.ownPath_constant (Flat.constantNoise P),
    physicalBrownian_good_ae E.own.data.toPhysicalNoiseData] with ω he hgood t ht
  rw [E.own_driver_eq hgood,he t ht]
  change (∑ j, Flat.matrix P (.inl (f,f)) j*B.brownian j t ω) = _
  simp [Flat.matrix,ite_mul,Finset.sum_ite_eq']

end
end MindFormal.PageReductions.Preparation
