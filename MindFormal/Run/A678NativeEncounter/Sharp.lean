import MindFormal.Run.A674GeneralNoise.Contract
import MindFormal.Run.CountableContinuationRepair.SharpNative

set_option linter.style.header false

/-! Literal sharp paths from the installed native floor contract. A trace
face is immaterial because its actual push is zero; no extra trace-domain
hypothesis is added. All original stateful loading and native writers remain. -/
namespace MindFormal.A678NativeEncounter
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld ItoFiltration CountableScopeRepair
open CountableContinuationRepair A674GeneralNoise
open scoped NNReal ENNReal BigOperators Topology
open MathFin.ItoIntegralL2 (timeMeasure)
attribute [local instance] Classical.propDecidable

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)

set_option maxHeartbeats 1200000 in
-- Assembling the finite coordinate path contract requires many dependent coercions.
/-- The pathwise sharp corridor contract follows from the supplied complete
native equations at the literal original time and sample. No finite J,
fixed writer, changed noise or successful corridor is assumed. -/
theorem sharp_path (a : A) (hfloor : FloorOnly E) : ∀ᵐ ω ∂μ,
    ∃ P : SharpPath (N a) (n a) (V a) (Λ a),
      P.data = (E.observed.member a).drift ∧
      (∀ t, P.state t = E.observed.path a t.toNNReal ω) ∧
      (∀ t, P.input t = E.observed.input t.toNNReal ω a) ∧
      (∀ t, P.pulse t = E.observed.rawMode t.toNNReal ω a) ∧
      (∀ t c, P.driver t c = CompleteProjection.coordinateInnovation E a c t ω) := by
  filter_upwards [GivenCompleteHistory.finite_horizon_dynamics E,
    ae_all_iff.mpr (CompleteProjection.window_innovation E),
    GivenHistoryDynamics.trace_innovation_zero E, E.equations.coverage,
    E.observed.physical, E.normal.zero, E.normal.net, E.normal.lower_monotone,
    E.normal.upper_absent, E.normal.lower_absent, E.normal.lower_support,
    floor_only_push E hfloor] with
      ω hd hw htr hc hp hz hn hl hua hla hsupport hfp
  let d := (E.observed.member a).drift
  let z : C(ℝ, MindState (Fin (N a)) (n a) (V a) (Λ a)) :=
    ⟨fun t ↦ E.observed.path a t.toNNReal ω,
      (E.observed.continuous a ω).comp (by fun_prop)⟩
  let u : ℝ → Fin (N a) → ℝ := fun t ↦ E.observed.input t.toNNReal ω a
  let q : ℝ → Fin (N a) → ℝ := fun t ↦ E.observed.rawMode t.toNNReal ω a
  let W : ℝ≥0 → MindState (Fin (N a)) (n a) (V a) (Λ a) :=
    fun t c ↦ CompleteProjection.coordinateInnovation E a c t ω
  let k : C(ℝ, Fin (N a) → ℝ) :=
    ⟨fun t i ↦ E.normal.lower a t.toNNReal ω (.inr (.inl i)),
      continuous_pi fun i ↦ (continuous_apply _).comp
        ((E.normal.lower_continuous a ω).comp (by fun_prop))⟩
  have hpush (t : ℝ≥0) (c : Coord (N := N) (n := n) (V := V) (Λ := Λ) a) :
      E.observed.push a t ω c = E.normal.lower a t ω c := by
    rw [hn a t]
    simp only [Pi.sub_apply, hua a c (hfloor.upper a c) t, sub_zero]
  have hpush0 : E.observed.push a 0 ω = 0 := by
    rw [hn a 0, (hz a).1, (hz a).2, sub_self]
  have hi (c : Coord (N := N) (n := n) (V := V) (Λ := Λ) a)
      {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
      IntervalIntegrable (fun v ↦ assembledDrift d (u v) (q v) (z v) c) volume s t := by
    let T : ℝ≥0 := ⟨t, hs.trans hst⟩
    obtain ⟨_, _, hD⟩ := hd T
    have hv := GivenCompleteHistory.intervalIntegrable_of_time (hD a).1
    let L : MindState (Fin (N a)) (n a) (V a) (Λ a) →L[ℝ] ℝ := ContinuousLinearMap.proj c
    have hvc : IntervalIntegrable (fun v ↦ L (GivenCompleteHistory.writer E a ω v.toNNReal))
        volume 0 t := ⟨L.integrable_comp hv.1, L.integrable_comp hv.2⟩
    exact hvc.mono_set (by
      rw [uIcc_of_le hst, uIcc_of_le (hs.trans hst)]
      exact Icc_subset_Icc hs le_rfl)
  have heq (t : ℝ) (ht : 0 ≤ t) (c : Coord (N := N) (n := n) (V := V) (Λ := Λ) a) :
      z t c = z 0 c + (∫ s in (0 : ℝ)..t, assembledDrift d (u s) (q s) (z s) c) +
        E.observed.push a t.toNNReal ω c + W t.toNNReal c := by
    dsimp only [W, CompleteProjection.coordinateInnovation]
    rw [setIntegral_Ioc_timeMeasure, Real.coe_toNNReal _ ht]
    dsimp only [z, u, q, d, ContinuousMap.coe_mk, CompleteProjection.writer]
    simp only [Real.toNNReal_zero]
    ring
  have hinc (c : Coord (N := N) (n := n) (V := V) (Λ := Λ) a)
      {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
      z t c - z s c = (∫ v in s..t, assembledDrift d (u v) (q v) (z v) c) +
        (W t.toNNReal c - W s.toNNReal c) +
        (E.observed.push a t.toNNReal ω c - E.observed.push a s.toNNReal ω c) := by
    have he1 := heq t (hs.trans hst) c
    have he0 := heq s hs c
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (hi c le_rfl hs) (hi c hs hst)
    linarith
  refine ⟨{
    data := d
    state := z
    input := u
    pulse := q
    driver := W
    realPush := k
    physical := fun t ↦ hp a t.toNNReal
    rate_nonneg := fun l ↦ (E.admitted a).rate_positive l |>.le
    input_nonneg := fun t i ↦ E.observed.input_nonnegative t.toNNReal ω a i
    pulse_mem := fun t i ↦ E.observed.rawMode_binary t.toNNReal ω a i
    driver_zero := ?_
    driver_trace := ?_
    drift_integrable := hi
    increment := ?_
    activity_increment_raw := ?_
    reflection_field := ?_
  }, rfl, fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl, fun _ _ ↦ rfl⟩
  · funext c
    simp [W, CompleteProjection.coordinateInnovation, hpush0]
  · intro t i l
    obtain ⟨j, hj⟩ := hc t
    have hh := hw j a t (hj.trans ((E.equations.window j).time_le ω))
      (.inr (.inr (.inr (i, l))))
    rw [min_eq_left hj] at hh
    exact hh.trans (by
      simpa only [GivenCompleteHistory.innovation, Real.toNNReal_coe] using htr j a i l t)
  · intro c hcf s t hs hst
    have hh := hinc c hs hst
    have hnone (v : ℝ≥0) : E.observed.push a v ω c = 0 := by
      rcases c with c | i | c | c
      · exact (hfp a v).1 c.1 c.2
      · simp [mindFloor] at hcf
      · exact (hfp a v).2.1 c.1 c.2.1 c.2.2
      · exact (hfp a v).2.2.1 c.1 c.2
    rw [hnone, hnone] at hh
    simpa only [sub_self, add_zero] using hh
  · intro i s t hs hst
    have hh := hinc (.inr (.inl i)) hs hst
    rw [hpush, hpush] at hh
    exact hh
  · intro i
    refine ⟨?_, (continuous_apply i |>.comp k.continuous).continuousOn, ?_, ?_⟩
    · simpa only [k, ContinuousMap.coe_mk, Real.toNNReal_zero, Pi.zero_apply]
        using congrFun (hz a).1 (.inr (.inl i))
    · intro s _ t _ hst
      exact hl a (.inr (.inl i)) (Real.toNNReal_le_toNNReal hst)
    · intro s t hs hst hpos
      apply hsupport a (.inr (.inl i)) 0 (hfloor.activity a i) s.toNNReal t.toNNReal
        (Real.toNNReal_le_toNNReal hst)
      intro v hv
      have hvst : (v : ℝ) ∈ Icc s t := by
        constructor
        · simpa only [Real.coe_toNNReal s hs] using (show (s.toNNReal : ℝ) ≤ v from hv.1)
        · simpa only [Real.coe_toNNReal t (hs.trans hst)]
            using (show (v : ℝ) ≤ t.toNNReal from hv.2)
      simpa only [z, mindActivity, ContinuousMap.coe_mk, Real.toNNReal_coe] using hpos v hvst


end
end MindFormal.A678NativeEncounter
