import MindFormal.Chapters.Ch03.Certainty.RisingPath
import MindFormal.Run.AccessibleOutcome.BoundedDerivative
set_option linter.style.header false

namespace MindFormal.Certainty
noncomputable section
open Set MeasureTheory AccessibleOutcome
open scoped NNReal Topology

variable {Ω : Type*} [MeasurableSpace Ω] {H : ℝ≥0} {N n : ℕ} {T Λ : Type*}
  [Fintype T] [Fintype Λ]

/-- 03.19 OC17: the named source accessibility geometry for the
EXPLICIT linear rising path. The fields grant strict proposed-path guard
neighborhoods and initial unqualification only; no AC, D4, energy, actual
path, innovation, native event or probability conclusion is supplied. -/
structure RisingCorridor (C : ConstantSetting H Ω N n T Λ) (j : Fin N) where
  speed : ℝ
  speed_pos : 0 < speed
  clearance : ℝ
  clearance_pos : 0 < clearance
  initial_unqualified : ∀ k, C.deterministic.guard false C.start k < 0
  focus_clearance : ∀ t : HorizonTime H, ∀ z : PhysicalState N n T Λ,
    ‖z.val - risingState C.start.val C.mind.rate j speed t‖ < clearance →
      ∀ k, C.deterministic.guard true z k < 0
  rival_clearance : ∀ t : HorizonTime H, ∀ z : PhysicalState N n T Λ,
    ‖z.val - risingState C.start.val C.mind.rate j speed t‖ < clearance →
      ∀ k, k ≠ j → C.deterministic.guard false z k < 0
  terminal_qualification : ∀ z : PhysicalState N n T Λ,
    ‖z.val - risingState C.start.val C.mind.rate j speed H‖ < clearance →
      0 < C.deterministic.guard false z j

/-- 03.19 OC17: derive the complete source corridor from the linear
reference and the source's strict geometry. Physicality, initial identity,
absolute continuity and every D4 equation are proved here. -/
def RisingCorridor.corridor {C : ConstantSetting H Ω N n T Λ} {j : Fin N}
    (P : RisingCorridor C j) : Corridor C.deterministic j where
  state := risingState C.start.val C.mind.rate j P.speed
  ac := fun c ↦ (risingState_contDiff _ _ _ _ c).contDiffOn.absolutelyContinuousOnInterval
  physical := fun t ↦ risingState_physical C.start C.mind.rate C.admission.rate_positive
    j P.speed_pos.le t.property.1
  initial := risingState_initial _ _ _ _
  d4 := by
    intro i l
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [risingState_d4 _ _ C.admission.rate_positive]
    change C.mind.rate l *
      (mindActivity (risingState C.start.val C.mind.rate j P.speed t) i -
        mindTrace (risingState C.start.val C.mind.rate j P.speed t) i l) =
      C.mind.rate l * (mindActivity _ i - mindTrace _ i l)
    let a : HorizonTime H := ⟨t, ht.1.le, ht.2⟩
    let hac : ∀ c, AbsolutelyContinuousOnInterval
        (fun s ↦ risingState C.start.val C.mind.rate j P.speed s c) 0 (H : ℝ) := fun c ↦
      ContDiffOn.absolutelyContinuousOnInterval
        (risingState_contDiff C.start.val C.mind.rate j P.speed c).contDiffOn
    let y := proposedPath (risingState C.start.val C.mind.rate j P.speed) hac
    have he : y.IccExtend H.coe_nonneg t = risingState C.start.val C.mind.rate j P.speed t :=
      Set.IccExtend_val H.coe_nonneg y a
    change _ = C.mind.rate l *
      (mindActivity (y.IccExtend H.coe_nonneg t) i - mindTrace (y.IccExtend H.coe_nonneg t) i l)
    rw [he]
  clearance := P.clearance
  clearance_pos := P.clearance_pos
  initial_unqualified := P.initial_unqualified
  focus_clearance := P.focus_clearance
  rival_clearance := P.rival_clearance
  terminal_qualification := P.terminal_qualification

/-- 03.19 OC17: finite energy of the explicit inverse-loading residual
is derived from the constructed C1 path and the complete bounded drift. -/
theorem RisingCorridor.finiteEnergy {C : ConstantSetting H Ω N n T Λ} {j : Fin N}
    (P : RisingCorridor C j) : P.corridor.FiniteEnergy C.loading :=
  P.corridor.finiteEnergy_of_contDiff C.loading (risingState_contDiff _ _ _ _)

omit [Fintype T] in
/-- 03.19 OC17: the inverse of εΣ is ε⁻¹Σ⁻¹. This identity retains the
positive noise scale in every scalar control and hence in the whole energy. -/
theorem inverse_scaled (A S : (Noisy N n T → ℝ) ≃L[ℝ] (Noisy N n T → ℝ))
    {ε : ℝ} (hε : 0 < ε) (hA : ∀ v, A v = ε • S v) (v : Noisy N n T → ℝ) :
    A.symm v = ε⁻¹ • S.symm v := by
  apply A.injective
  rw [A.apply_symm_apply, hA, map_smul, smul_smul, mul_inv_cancel₀ hε.ne', one_smul,
    S.apply_symm_apply]

end
end MindFormal.Certainty
