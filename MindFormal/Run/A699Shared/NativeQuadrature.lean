import MindFormal.Run.A699Shared.NativeReference
import MindFormal.Tools.A699Shared.LocalQuadrature
set_option linter.style.header false

namespace MindFormal.A699Shared
noncomputable section
open Set MeasureTheory Filter
open scoped NNReal Topology Nat

variable {N n : ℕ} {V Λ : Type*} [Fintype V] [Fintype Λ] {H : ℝ≥0}
  {d : MindDriftData (Fin N) n V Λ}

theorem reference_extended_drift (R : LearningReference d H)
    (t : ℝ) (ht : t ∈ Icc 0 (H : ℝ)) :
    assembledDrift (extendMindData d) (R.input t) (R.mode t) (R.path.IccExtend H.coe_nonneg t) =
      assembledDrift d (R.input t) (R.mode t) (R.path.IccExtend H.coe_nonneg t) := by
  apply extendMindData_drift_eq d _ _ _ (R.input_nonnegative t ht) (R.mode_binary t ht)
  rw [show R.path.IccExtend H.coe_nonneg t = R.path ⟨t, ht⟩ from
    Set.IccExtend_val H.coe_nonneg R.path ⟨t, ht⟩]
  exact (R.physical ⟨t, ht⟩).2

theorem reference_local_regular (R : LearningReference d H)
    (hd : PhysicalCoefficientRegularity d) {U : ℝ} (hU : 0 ≤ U)
    (hub : ∀ t ∈ Icc 0 (H : ℝ), ‖R.input t‖ ≤ U) :
    LocalDriftOn H (fun t s ↦ assembledDrift (extendMindData d) (R.input t) (R.mode t) s) := by
  apply assembledDrift_localDriftOn (extendMindData d) (extendMindData_regular d hd)
    hU R.input R.mode R.input_measurable R.mode_measurable hub
  intro t ht
  apply (pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 1)).mpr
  intro i
  rcases R.mode_binary t ht i with hi | hi
  · rw [hi]; norm_num
  · simp only [Set.mem_singleton_iff] at hi
    rw [hi]; norm_num

theorem reference_quadrature_certificate (R : LearningReference d H)
    (hd : PhysicalCoefficientRegularity d) {U : ℝ} (hU : 0 ≤ U)
    (hub : ∀ t ∈ Icc 0 (H : ℝ), ‖R.input t‖ ≤ U) :
    ∃ C : QuadratureCertificate H.coe_nonneg R.start.val R.path,
      ∀ t ∈ Icc 0 (H : ℝ), C.drift t (R.path.IccExtend H.coe_nonneg t) =
        assembledDrift d (R.input t) (R.mode t) (R.path.IccExtend H.coe_nonneg t) := by
  obtain ⟨C, hC⟩ := local_quadrature_certificate H.coe_nonneg
    (reference_local_regular R hd hU hub) R.start.val R.path (fun t ↦ by
      have he := congrArg (fun f : C(HorizonTime H, MindState (Fin N) n V Λ) ↦ f t)
        (learningReference_floor_inactive R)
      change R.path t = R.start.val +
        (∫ s in (0 : ℝ)..(t : ℝ), assembledDrift d (R.input s) (R.mode s)
          (R.path.IccExtend H.coe_nonneg s)) + 0 at he
      rw [add_zero] at he
      rw [he]
      congr 1
      apply intervalIntegral.integral_congr
      intro s hs
      rw [uIcc_of_le t.property.1] at hs
      exact (reference_extended_drift R s ⟨hs.1, hs.2.trans t.property.2⟩).symm)
  exact ⟨C, fun t ht ↦ (hC t ht).trans (reference_extended_drift R t ht)⟩

variable {A : Type*} [Fintype A] [Nonempty A]
  {Ns ns : A → ℕ} {Vs Λs : A → Type*}
  [∀ a, Fintype (Vs a)] [∀ a, Fintype (Λs a)]

/-- H3 on the constructed complete reference. Takes only primitive
physical coefficients, starting arrays, the realized causal world and its
fixed-history bounds, native IV/V reads and inherited pulses/releases.
Returns a bounded coefficient extension, its agreement with every original
writer on the constructed path, and therefore `C.error` and `C.converges`.
Presence is evaluated from this path's own D4 traces; no presence schedule
or selected-event history is supplied. -/
theorem native_reference_quadrature
    (D : ResidualGroupData A (H : ℝ) Ns ns Vs Λs) (a : A) :
    ∃ C : QuadratureCertificate H.coe_nonneg
      (D.equations.member a).start.val (nativeReference D a).path,
      ∀ t ∈ Icc 0 (H : ℝ),
        C.drift t ((nativeReference D a).path.IccExtend H.coe_nonneg t) =
          assembledDrift (D.equations.member a).data
            ((nativeReference D a).input t) ((nativeReference D a).mode t)
            ((nativeReference D a).path.IccExtend H.coe_nonneg t) := by
  obtain ⟨U, hU, hub⟩ :=
    ((referenceData D).equations.single (referenceData D).history a).world.bounded
      _ ((referenceData D).history (a, false)).property
  apply reference_quadrature_certificate (nativeReference D a)
    (D.equations.member a).regular hU
  intro t ht
  change ‖((referenceData D).equations.single (referenceData D).history a).world.input
    ((referenceData D).history (a, false)).val t‖ ≤ U
  simpa only [PhysicalWorld.input, max_eq_left ht.1] using hub t ht

end
end MindFormal.A699Shared
