import MindFormal.Run.A881AcquiredRoutes.CalendarControl
import MindFormal.Run.A881AcquiredRoutes.GlobalQuery
import MindFormal.Run.A881AcquiredRoutes.QueryProbability
import MindFormal.Run.A881AcquiredRoutes.ReadMargins
import MindFormal.Run.A678NativeEncounter.Shift
set_option linter.style.header false

/-! The query starts at the actual certified endpoint on the same
original ground. The past event and future increments are separated by
the original filtration; a rare formation price is never discarded. -/
set_option backward.isDefEq.respectTransparency false
namespace MindFormal.A881AcquiredRoutes
noncomputable section
open Set MeasureTheory AccessibleOutcome CountableContinuationRepair
open scoped NNReal

variable {Ω : Type*} [MeasurableSpace Ω] {S : ℝ≥0} {N n : ℕ}
  {T : Type*} [Fintype T]

def postSeedPath (C : ConstantSetting S Ω N n T Unit) (ω : Ω) :=
  A678NativeEncounter.shiftPath (globalQueryPath (C.actual ω)) S

def futureReadNoise (C : ConstantSetting S Ω N n T Unit) (H : ℝ≥0)
    (s : Noisy N n T → ℝ) (bx bW : ℝ) : Set Ω :=
  {ω |
    (∀ i, ∀ t ≤ H, |s (.inr (.inl i)) *
      (C.ground.brownian (.inr (.inl i)) (S + t) ω -
       C.ground.brownian (.inr (.inl i)) S ω)| ≤ bx) ∧
    (∀ i j, ∀ t ≤ H, |s (.inl (i, j)) *
      (C.ground.brownian (.inl (i, j)) (S + t) ω -
       C.ground.brownian (.inl (i, j)) S ω)| ≤ bW)}

theorem seed_endpoint (C : ConstantSetting S Ω N n T Unit)
    (y : C(HorizonTime S, MindState (Fin N) n T Unit)) {ε : ℝ} {ω : Ω}
    (hω : ω ∈ seedEvent C y ε) :
    ∀ c, |(postSeedPath C ω).state 0 c - y ⟨S, S.coe_nonneg, le_rfl⟩ c| ≤ ε := by
  have he := hω.2.1 ⟨S, S.coe_nonneg, le_rfl⟩
  intro c
  have hc := (norm_le_pi_norm
    ((((C.actual ω).toFinite S).coupledPath ⟨S, S.coe_nonneg, le_rfl⟩).val -
      y ⟨S, S.coe_nonneg, le_rfl⟩) c).trans he
  change |(C.actual ω).state (0 + S) c - y ⟨S, S.coe_nonneg, le_rfl⟩ c| ≤ ε
  have hs := congrArg Subtype.val (physicalGlobal_path_eq (C.actual ω) S S le_rfl)
  have hstate : (C.actual ω).state (S : ℝ) =
      (((C.actual ω).toFinite S).coupledPath ⟨S, S.coe_nonneg, le_rfl⟩).val := by
    simpa only [PhysicalGlobalData.state, PhysicalGlobalData.realPath,
      ContinuousMap.coe_mk, Real.toNNReal_coe] using hs
  rw [zero_add, hstate]
  exact hc

theorem future_native_noise (C : ConstantSetting S Ω N n T Unit)
    (s : Noisy N n T → ℝ) (hL : ∀ v j, C.loading v j = s j * v j)
    (H : ℝ≥0) (bx bW : ℝ) :
    ∀ᵐ ω ∂C.ground.μ, ω ∈ futureReadNoise C H s bx bW →
      (∀ t ∈ Icc (0 : ℝ) H, ∀ i,
        |(postSeedPath C ω).driver t.toNNReal (.inr (.inl i))| ≤ bx) ∧
      (∀ t ∈ Icc (0 : ℝ) H, ∀ i j,
        |(postSeedPath C ω).driver t.toNNReal (.inl (i, j))| ≤ bW) := by
  filter_upwards [C.ae_fields] with ω hω hg
  have he (t : ℝ) (ht : t ∈ Icc (0 : ℝ) H) (j : Noisy N n T) :
      (postSeedPath C ω).driver t.toNNReal (noisyIndex j) =
        s j * (C.ground.brownian j (S + t.toNNReal) ω - C.ground.brownian j S ω) := by
    change ((C.actual ω).driver (t.toNNReal + S) - (C.actual ω).driver S) (noisyIndex j) = _
    rw [hω.1, hω.1]
    simp only [Pi.sub_apply]
    have hload (v : Noisy N n T → ℝ) :
        fullLoading (Λ := Unit) C.loading v (noisyIndex j) = C.loading v j :=
      congrFun (projection_inclusion (Λ := Unit) (C.loading v)) j
    rw [hload, hload]
    rw [hL, hL, add_comm t.toNNReal S, mul_sub]
  constructor
  · intro t ht i
    rw [show (postSeedPath C ω).driver t.toNNReal (.inr (.inl i)) = _ from
      he t ht (.inr (.inl i))]
    exact hg.1 i t.toNNReal (Real.toNNReal_le_iff_le_coe.mpr ht.2)
  · intro t ht i j
    rw [show (postSeedPath C ω).driver t.toNNReal (.inl (i, j)) = _ from
      he t ht (.inl (i, j))]
    exact hg.2 i j t.toNNReal (Real.toNNReal_le_iff_le_coe.mpr ht.2)

end
end MindFormal.A881AcquiredRoutes
