import MindFormal.Run.CalibrationTransfer.Box
set_option linter.style.header false

namespace MindFormal.CalibrationTransfer
noncomputable section
open MeasureTheory ProbabilityTheory GroupsWorld GivenCompleteHistory Set Filter ItoFiltration
open scoped NNReal ENNReal BigOperators
attribute [local instance] Classical.propDecidable

/-- The actual scalar coordinate projection, not a replacement noise source. -/
def unitProjection {I : Type*} (c : I) : I → ℝ := fun d ↦ if d = c then 1 else 0

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  {E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB}
  {a : A} {H : ℝ≥0} (C : CertificateData E a H)

theorem unit_innovation (c : CoordinateIndex (Fin (N a)) (n a) (V a) (Λ a))
    (t : ℝ≥0) (ω : Ω) :
    CountableScopeRepair.CompleteProjection.innovation E a (unitProjection c) t ω =
      CountableScopeRepair.CompleteProjection.coordinateInnovation E a c t ω := by
  rcases c with ij | i | ibτ | il <;>
    simp [CountableScopeRepair.CompleteProjection.innovation, unitProjection]

theorem unit_loading (c : CoordinateIndex (Fin (N a)) (n a) (V a) (Λ a))
    (z : ℝ≥0 × Ω) (j : J) :
    CountableScopeRepair.CompleteProjection.loading E a (unitProjection c) z j =
      (E.observed.member a).amplitude
        (E.observed.path a z.1 z.2, E.observed.input z.1 z.2 a,
          E.observed.rawMode z.1 z.2 a) c j := by
  rcases c with ij | i | ibτ | il <;>
    simp [CountableScopeRepair.CompleteProjection.loading, unitProjection]

namespace CertificateData

def errorProbability : ℝ := min 1 (C.failure +
  ∑ c, CountableScopeRepair.rowPrice (C.allowance c) (C.cap c))

theorem time_le_stop {ω : Ω} {t : ℝ≥0} (ht : t ≤ H) (hs : (t : WithTop ℝ≥0) ≤ C.stop ω) :
    t ≤ stopTime (C.stop ω) H := by
  apply WithTop.coe_le_coe.mp
  rw [coe_stopTime]
  exact le_min (WithTop.coe_le_coe.mpr ht) hs

/-- All-mode primitive loading-energy bounds on the proposed stopped box
imply the original countable-source quadratic-variation caps. The box has
only been used before its actual exit; no no-exit conclusion is assumed. -/
theorem bracket_bound {ω : Ω} (hω : ω ∈ C.stream) (G : NativeGeometry E a H ω)
    (c : CoordinateIndex (Fin (N a)) (n a) (V a) (Λ a)) :
    CountableScopeRepair.CompleteProjection.stoppedBracket E a (unitProjection c) H C.stop ω ≤
      ENNReal.ofReal (C.cap c) := by
  unfold CountableScopeRepair.CompleteProjection.stoppedBracket
    CountableScopeRepair.OriginalWindows.bracket
  apply le_trans _ (C.energy_budget c)
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  by_cases hs : (t : WithTop ℝ≥0) ≤ C.stop ω
  · have he : CountableScopeRepair.CompleteProjection.stoppedLoading E a
        (unitProjection c) C.stop (t, ω) = fun j ↦ (E.observed.member a).amplitude
          (E.observed.path a t ω, E.observed.input t ω a, E.observed.rawMode t ω a) c j := by
      funext j
      rw [CountableScopeRepair.CompleteProjection.stoppedLoading,
        indicator_of_mem (show (t, ω) ∈ stopSet C.stop from hs)]
      exact unit_loading c (t, ω) j
    rw [he]
    exact C.energy_bound t ht.2 _ (G.physical t)
      (C.box_before_stop hω G (C.time_le_stop ht.2 hs)) _ (C.input_envelope ω hω t ht.2)
      (E.observed.input_nonnegative t ω a) _ (E.observed.rawMode_binary t ω a) c
  · have he : CountableScopeRepair.CompleteProjection.stoppedLoading E a
        (unitProjection c) C.stop (t, ω) = 0 := by
      funext j
      simp only [CountableScopeRepair.CompleteProjection.stoppedLoading,
        indicator_of_notMem (show (t, ω) ∉ stopSet C.stop from hs), Pi.zero_apply]
    simp only [he, Pi.zero_apply, enorm_zero, zero_pow (by norm_num : 2 ≠ 0), tsum_zero]
    exact bot_le

/-- A single measurable event is derived from the original stopped rows.
It retains the stream/initial enclosure, all native geometry and every
coordinate innovation. Correlated rows pay once each; zero caps cost zero. -/
theorem innovation_event [Countable J] :
    ∃ good : Set Ω, MeasurableSet good ∧ good ⊆ C.stream ∧
      1 - C.errorProbability ≤ μ.real good ∧
      ∀ ω ∈ good, Nonempty (NativeGeometry E a H ω) ∧
        ∀ c (t : ℝ≥0), t ≤ H →
          |CountableScopeRepair.CompleteProjection.stoppedInnovation E a
            (unitProjection c) C.stop t ω| < C.allowance c := by
  let bad := fun c ↦ {ω | (∃ t ≤ H, C.allowance c ≤
      |CountableScopeRepair.CompleteProjection.stoppedInnovation E a
        (unitProjection c) C.stop t ω|) ∧
      CountableScopeRepair.CompleteProjection.stoppedBracket E a
        (unitProjection c) H C.stop ω ≤ ENNReal.ofReal (C.cap c)}
  obtain ⟨good, hgm, hgs, hg, hmass⟩ := finite_certificate_event μ C.stream
    C.stream_measurable C.stream_mass bad
    (fun c ↦ CountableScopeRepair.rowPrice (C.allowance c) (C.cap c))
    (fun c ↦ CountableScopeRepair.CompleteProjection.stopped_tail E a (unitProjection c)
      H C.stop C.stop_stopping (C.cap_nonneg c) (C.allowance_pos c)) (native_geometry E a H)
  refine ⟨good, hgm, hgs, hmass, ?_⟩
  intro ω hω
  refine ⟨(hg ω hω).1, ?_⟩
  intro c t ht
  let G := Classical.choice (hg ω hω).1
  by_contra hn
  exact (hg ω hω).2 c ⟨⟨t, ht, le_of_not_gt hn⟩, C.bracket_bound (hgs hω) G c⟩

end CertificateData
end
end MindFormal.CalibrationTransfer
