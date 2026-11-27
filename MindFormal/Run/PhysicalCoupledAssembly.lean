import MindFormal.Run.PhysicalCoupledFlow
set_option linter.style.header false

namespace MindFormal
noncomputable section
open Set MeasureTheory

variable {H : ℝ} {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]

/-- 02.12: the actual integrated free input of a prescribed-history response. -/
def PhysicalCouplingData.freePath (D : PhysicalCouplingData H N n T Λ)
    (h : ClockHistories N) : C(HorizonTime H, MindState (Fin N) n T Λ) :=
  forcingInput D.horizon_nonneg _ (physical_response_spec D h).2.2.choose D.start.val D.driver

/-- 02.12: the actual continuous activity regulator of the response. -/
def PhysicalCouplingData.regulator (D : PhysicalCouplingData H N n T Λ)
    (h : ClockHistories N) : C(HorizonTime H, Fin N → ℝ) :=
  ⟨fun t i ↦ floorRegulator (pathCoordinate (D.freePath h) (.inr (.inl i))) t,
    continuous_pi fun _ ↦ floorRegulator_continuous _⟩

/-- 02.12: the physical given-history response is the product reflection
of its constructed free path, for every pair of valid records and all the
physical constant-amplitude data hypotheses. This exposes its actual regulator
without replacing the equation by an assumed matching-path certificate. -/
theorem physical_response_reflected (D : PhysicalCouplingData H N n T Λ)
    (h : ClockHistories N) : productReflection mindFloor (D.freePath h) = D.response h := by
  exact (physical_response_spec D h).2.2.choose_spec

/-- 02.12: each response's regulator starts at zero, is continuous and
nondecreasing, and is flat wherever its corresponding activity is strictly
positive on a closed interval. Assumptions are exactly PhysicalCouplingData
and any valid prescribed histories; its start is physical and its constant
additive driver is zero at zero. The push is constructed, never assumed. -/
theorem physical_regulator_properties (D : PhysicalCouplingData H N n T Λ)
    (h : ClockHistories N) (i : Fin N) :
    D.regulator h ⟨0,le_rfl,D.horizon_nonneg⟩ i = 0 ∧
    Continuous (fun t ↦ D.regulator h t i) ∧ Monotone (fun t ↦ D.regulator h t i) ∧
    ∀ a b : HorizonTime H, a ≤ b →
      (∀ t ∈ Icc a b, 0 < mindActivity (D.response h t) i) →
      D.regulator h a i = D.regulator h b i := by
  let f := pathCoordinate (D.freePath h) (.inr (.inl i))
  have hf0 : f ⟨0,le_rfl,D.horizon_nonneg⟩ = mindActivity D.start.val i := by
    change (D.start.val + (∫ t in (0 : ℝ)..0,
      assembledDrift D.data (D.world.input (h false).val t)
        (historyPulse (D.pause true) (h true).val t)
        ((D.response h).IccExtend D.horizon_nonneg t)) +
      D.driver ⟨0,le_rfl,D.horizon_nonneg⟩) (.inr (.inl i)) = _
    rw [intervalIntegral.integral_same, D.driver_zero]
    simp only [add_zero, mindActivity]
  have hfloor (t : HorizonTime H) : floorReflection f t = mindActivity (D.response h t) i := by
    have he := congrArg (fun x : C(HorizonTime H, MindState (Fin N) n T Λ) ↦
      x t (.inr (.inl i))) (physical_response_reflected D h)
    exact he
  refine ⟨(floorReflection_initial D.horizon_nonneg f (hf0 ▸ D.start.property.1 i)).1,
    floorRegulator_continuous f, floorRegulator_monotone f, ?_⟩
  intro a b hab hp
  exact floorRegulator_flat f a b hab (fun t ht ↦ by rw [hfloor]; exact hp t ht)

end
end MindFormal
