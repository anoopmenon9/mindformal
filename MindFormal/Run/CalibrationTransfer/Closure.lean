import MindFormal.Run.CalibrationTransfer.Event
set_option linter.style.header false

namespace MindFormal.CalibrationTransfer
noncomputable section
open MeasureTheory ProbabilityTheory GroupsWorld GivenCompleteHistory Set Filter ItoFiltration
open scoped NNReal ENNReal BigOperators
attribute [local instance] Classical.propDecidable

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  {E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB}
  {a : A} {H : ℝ≥0} (C : CertificateData E a H)

namespace CertificateData

def NoiseControl (ω : Ω) : Prop := ∀ c (t : ℝ≥0), t ≤ H →
  |CountableScopeRepair.CompleteProjection.stoppedInnovation E a
    (unitProjection c) C.stop t ω| < C.allowance c

theorem noise_before_stop {ω : Ω} (G : NativeGeometry E a H ω) (hnoise : C.NoiseControl ω)
    (c : CoordinateIndex (Fin (N a)) (n a) (V a) (Λ a))
    (t : HorizonTime (H : ℝ)) (ht : (t.val.toNNReal : WithTop ℝ≥0) ≤ C.stop ω) :
    |G.noise c t| < C.allowance c := by
  have hh := hnoise c t.val.toNNReal (Real.toNNReal_le_iff_le_coe.mpr t.property.2)
  rw [CountableScopeRepair.CompleteProjection.stoppedInnovation, unit_innovation,
    stopTime_of_le ht] at hh
  rwa [G.noise_actual]

/-- Strict primitive box inequalities improve every live coordinate before
its stopped exit. No race is held silent and no writer is discarded. -/
theorem strict_before_stop {ω : Ω} (hω : ω ∈ C.stream) (G : NativeGeometry E a H ω)
    (hnoise : C.NoiseControl ω) (t : ℝ≥0) (ht : t ≤ H)
    (hs : (t : WithTop ℝ≥0) ≤ C.stop ω) : ‖C.controller t ω‖ < 1 := by
  let tH : HorizonTime (H : ℝ) := ⟨t, t.coe_nonneg, ht⟩
  have hw (c) (s : HorizonTime (H : ℝ)) (hst : s ≤ tH) : |G.noise c s| ≤ C.allowance c := by
    apply (C.noise_before_stop G hnoise c s _).le
    apply le_trans _ hs
    exact WithTop.coe_le_coe.mpr (Real.toNNReal_le_iff_le_coe.mpr hst)
  have hwriter (c : CoordinateIndex (Fin (N a)) (n a) (V a) (Λ a)) (hc : IsWriter c) :
      |E.observed.path a t ω c| < boxScale C.X C.W C.v c := by
    have hF (s : HorizonTime (H : ℝ)) (hst : s ≤ tH) :
        |writer E a ω s.val.toNNReal c| ≤ C.drift c := by
      have hsH : s.val.toNNReal ≤ H := Real.toNNReal_le_iff_le_coe.mpr s.property.2
      have hsT : s.val.toNNReal ≤ t := Real.toNNReal_le_iff_le_coe.mpr hst
      exact C.drift_bound s.val.toNNReal hsH _ (G.physical _)
        (C.box_before_stop hω G (C.time_le_stop hsH
          ((WithTop.coe_le_coe.mpr hsT).trans hs))) _ (C.input_envelope ω hω _ hsH)
        (E.observed.input_nonnegative _ ω a) _ (E.observed.rawMode_binary _ ω a) c hc
    have hd := normal_displacement H.coe_nonneg (G.dynamics c) (C.drift_nonneg c hc)
      (C.allowance_pos c).le tH hF (by simpa only [G.noise_zero, sub_zero] using hw c)
    have htF : (t : ℝ) * C.drift c + C.allowance c ≤
        (H : ℝ) * C.drift c + C.allowance c := by
      have hm := mul_le_mul_of_nonneg_right
        (show (t : ℝ) ≤ H from ht) (C.drift_nonneg c hc)
      linarith only [hm]
    have hd' : |E.observed.path a t ω c - E.observed.path a 0 ω c| ≤
        reflectionFactor ((E.normal.range a).lower c) ((E.normal.range a).upper c) *
          ((H : ℝ) * C.drift c + C.allowance c) := by
      have hd0 : |E.observed.path a t ω c - E.observed.path a 0 ω c| ≤
          reflectionFactor ((E.normal.range a).lower c) ((E.normal.range a).upper c) *
            ((t : ℝ) * C.drift c + C.allowance c) := by
        simpa only [nativeCoordinate, tH, ContinuousMap.coe_mk,
          Real.toNNReal_zero, Real.toNNReal_coe] using hd
      exact hd0.trans (mul_le_mul_of_nonneg_left htF (reflectionFactor_nonneg _ _))
    have hab : |E.observed.path a t ω c| ≤ |E.observed.path a 0 ω c| +
        |E.observed.path a t ω c - E.observed.path a 0 ω c| := by
      have hh := abs_add_le (E.observed.path a 0 ω c)
        (E.observed.path a t ω c - E.observed.path a 0 ω c)
      have he : E.observed.path a 0 ω c +
          (E.observed.path a t ω c - E.observed.path a 0 ω c) =
          E.observed.path a t ω c := by ring
      rwa [he] at hh
    linarith only [hab, hd', C.writer_close ω hω c hc]
  have hlive (c : CoordinateIndex (Fin (N a)) (n a) (V a) (Λ a)) (hc : IsLive c) :
      |E.observed.path a t ω c| < boxScale C.X C.W C.v c := by
    rcases c with ij | i | ibτ | il
    · exact hwriter _ trivial
    · have h := G.activity_upper E i (C.allowance_pos (.inr (.inl i))).le tH (hw _)
      have hp : 0 ≤ activity E.observed a t ω i := (G.physical t).1 i
      change |activity E.observed a t ω i| < C.X
      rw [abs_of_nonneg hp]
      simp only [tH, Real.toNNReal_coe] at h
      linarith [C.activity_close ω hω i, C.allowance_pos (.inr (.inl i))]
    · exact hwriter _ trivial
    · exact hc.elim
  apply (pi_norm_lt_iff (by norm_num : (0 : ℝ) < 1)).mpr
  intro c
  by_cases hc : IsLive c
  · simpa only [controller, boxController, hc, ite_true, Real.norm_eq_abs, abs_div,
      abs_of_pos (C.scale_pos c)] using (div_lt_one (C.scale_pos c)).mpr (hlive c hc)
  · simp [controller, boxController, hc]

/-- The strict estimates exclude even contact at H by continuity and first
contact with the closed unit sphere. This is the missing no-exit derivation. -/
theorem no_exit {ω : Ω} (hω : ω ∈ C.stream) (G : NativeGeometry E a H ω)
    (hnoise : C.NoiseControl ω) : (H : WithTop ℝ≥0) < C.stop ω := by
  by_contra hn
  have hτH : C.stop ω ≤ (H : WithTop ℝ≥0) := le_of_not_gt hn
  let r := stopTime (C.stop ω) H
  have hr : (r : WithTop ℝ≥0) = C.stop ω := by
    rw [coe_stopTime, min_eq_right hτH]
  obtain ⟨s, hs, hreach⟩ := (exitTime_le_iff (C.controller_continuous ω) r).mp hr.ge
  have hsτ : (s : WithTop ℝ≥0) ≤ C.stop ω := by rw [← hr]; exact_mod_cast hs
  have hsH : s ≤ H := hs.trans (stopTime_le _ _)
  exact (not_le.mpr (C.strict_before_stop hω G hnoise s hsH hsτ)) hreach

/-- One original-noise event now controls the unstopped complete mind at
every time through H. Event construction, first-exit exclusion and full-state
enclosure are derived in that order, with one failure bill. -/
theorem native_event [Countable J] :
    ∃ good : Set Ω, MeasurableSet good ∧ good ⊆ C.stream ∧
      1 - C.errorProbability ≤ μ.real good ∧
      ∀ ω ∈ good, Nonempty (NativeGeometry E a H ω) ∧
        (H : WithTop ℝ≥0) < C.stop ω ∧
        ∀ t ≤ H, InCertificateBox C.X C.W C.v C.R (E.observed.path a t ω) ∧
          ∀ c, |CountableScopeRepair.CompleteProjection.coordinateInnovation E a c t ω| <
            C.allowance c := by
  obtain ⟨good, hgm, hgs, hmass, hg⟩ := C.innovation_event
  refine ⟨good, hgm, hgs, hmass, ?_⟩
  intro ω hω
  let G := Classical.choice (hg ω hω).1
  have hn : C.NoiseControl ω := (hg ω hω).2
  have hstop := C.no_exit (hgs hω) G hn
  refine ⟨(hg ω hω).1, hstop, ?_⟩
  intro t ht
  have hτ : (t : WithTop ℝ≥0) ≤ C.stop ω := (WithTop.coe_le_coe.mpr ht).trans hstop.le
  refine ⟨C.box_before_stop (hgs hω) G (C.time_le_stop ht hτ), ?_⟩
  intro c
  have hh := hn c t ht
  rwa [CountableScopeRepair.CompleteProjection.stoppedInnovation, unit_innovation,
    stopTime_of_le hτ] at hh

end CertificateData
end
end MindFormal.CalibrationTransfer
