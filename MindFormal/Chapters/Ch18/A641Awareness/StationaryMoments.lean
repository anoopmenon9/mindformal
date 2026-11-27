import MindTag
import MindFormal.Chapters.Ch12.NativeExpectationRepair.Stationary
import MindFormal.Run.A648CenteredOccupation.CoordinateHolds
import MindFormal.Run.A641Awareness.MeanRows
import MindFormal.Chapters.Ch07.CoupledRecall

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.A641Awareness
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter GroupsWorld
open CountableScopeRepair.CompleteProjection
open scoped NNReal BigOperators

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Finite J]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)

/-- The printed stationary first-state/full-drift/physical-push moments.
No innovation mean or desired writer balance is a field. The separate
original-row expectation passage below is checked before centering. -/
structure StationaryMomentHold (a : A) (H : ℝ≥0)
    (c : CoordinateIndex (Fin (N a)) (n a) (V a) (Λ a)) : Prop where
  positive : 0 < H
  initial : Integrable (fun ω ↦ E.observed.path a 0 ω c) μ
  jointDrift : Integrable (fun p : Ω × ℝ ↦
    NativeExpectationRepair.drift E a p.1 p.2.toNNReal c)
      (μ.prod (volume.restrict (Ioc 0 H)))
  push : Integrable (fun ω ↦ E.observed.push a H ω c) μ
  endpointLaw : IdentDistrib (fun ω ↦ E.observed.path a H ω c)
    (fun ω ↦ E.observed.path a 0 ω c) μ μ
  driftLaw : ∀ t ∈ Ioc (0:ℝ) H,
    IdentDistrib (fun ω ↦ NativeExpectationRepair.drift E a ω t.toNNReal c)
      (fun ω ↦ NativeExpectationRepair.drift E a ω 0 c) μ μ

omit [Finite J] in
theorem native_innovation_integrable {a : A} {H : ℝ≥0}
    {c : CoordinateIndex (Fin (N a)) (n a) (V a) (Λ a)}
    (h : StationaryMomentHold E a H c) :
    Integrable (NativeExpectationRepair.innovation E a H c) μ := by
  have hi : Integrable (fun ω ↦ ∫ t in (0:ℝ)..(H:ℝ),
      NativeExpectationRepair.drift E a ω t.toNNReal c) μ := by
    simpa only [intervalIntegral.integral_of_le H.coe_nonneg] using
      h.jointDrift.integral_prod_left
  have ha : Integrable (NativeExpectationRepair.accumulated E a H c) μ := by
    have he : NativeExpectationRepair.accumulated E a H c = fun ω ↦
        (∫ t in (0:ℝ)..(H:ℝ),NativeExpectationRepair.drift E a ω t.toNNReal c)+
          E.observed.push a H ω c := by
      funext ω
      rw [NativeExpectationRepair.accumulated,setIntegral_Ioc_timeMeasure]
    rw [he]
    exact hi.add h.push
  exact ((h.endpointLaw.integrable_iff.mpr h.initial).sub h.initial).sub ha

omit [Finite J] in
theorem native_innovation_identifies (a : A) (H : ℝ≥0)
    (c : CoordinateIndex (Fin (N a)) (n a) (V a) (Λ a)) :
    NativeExpectationRepair.innovation E a H c = fun ω ↦ coordinateInnovation E a c H ω := by
  funext ω
  dsimp [NativeExpectationRepair.innovation,NativeExpectationRepair.accumulated,
    coordinateInnovation,NativeExpectationRepair.state,NativeExpectationRepair.drift,writer]
  ring

omit [Finite J] in
theorem regime_with_mean {a : A} {H : ℝ≥0}
    {c : CoordinateIndex (Fin (N a)) (n a) (V a) (Λ a)}
    (h : StationaryMomentHold E a H c)
    (mean : (∫ ω,coordinateInnovation E a c H ω ∂μ)=0) :
    NativeExpectationRepair.DriftRegime E a H c where
  positive := h.positive
  initial := h.initial
  jointDrift := h.jointDrift
  push := h.push
  meanOwn := ⟨native_innovation_integrable E h,by rw [native_innovation_identifies]; exact mean⟩
  stationary := h.endpointLaw
  stationaryDrift := h.driftLaw

omit [Finite J] in
theorem centered_native_regime {a : A} {H : ℝ≥0}
    {c : CoordinateIndex (Fin (N a)) (n a) (V a) (Λ a)}
    (h : StationaryMomentHold E a H c)
    (passage : A648CenteredOccupation.FirstMomentUnstopping E (fun _ ↦ H) a c) :
    NativeExpectationRepair.DriftRegime E a H c :=
  regime_with_mean E h (A648CenteredOccupation.innovation_mean_zero E (fun _ ↦ H) a c passage)

omit [Finite J] in
/-- MC1's printed centered II and every nonlinear III product balance.
P: the existing complete stationary pair on its original finite sources.
H: its displayed state/drift/reflection moments and the actual original
stopped-expectation passage at each required coordinate. The checked
stopped original rows are true martingales with zero means; their printed
passage is taken only afterwards. No state second moment, blanket L1
unstopping premise or desired balance is substituted for that step.
C: full gain-weighted II and separate-kind III products have zero mean. -/
@[clause "21.11" 9]
theorem result_21_11_9_L645 (H : ℝ≥0) :
    (∀ a (i j : Fin (N a)),
      StationaryMomentHold E a H (.inl (i,j)) →
      A648CenteredOccupation.FirstMomentUnstopping E (fun _ ↦ H) a (.inl (i,j)) →
      (E.normal.range a).lower (.inl (i,j))=none →
      (E.normal.range a).upper (.inl (i,j))=none →
      (∫ ω,currentGain (E.observed.member a).drift (E.observed.input 0 ω a)
        (E.observed.path a 0 ω)*structuralBracket (E.observed.member a).drift
          (E.observed.input 0 ω a) (E.observed.rawMode 0 ω a) (E.observed.path a 0 ω) i j ∂μ)=0) ∧
    (∀ a (i : Fin (N a)) (b : Fin (n a)) (v : V a),
      StationaryMomentHold E a H (.inr (.inr (.inl (i,b,v)))) →
      A648CenteredOccupation.FirstMomentUnstopping E (fun _ ↦ H) a
        (.inr (.inr (.inl (i,b,v)))) →
      (E.normal.range a).lower (.inr (.inr (.inl (i,b,v))))=none →
      (E.normal.range a).upper (.inr (.inr (.inl (i,b,v))))=none →
      (∫ ω,(E.observed.member a).presence (mindTrace (E.observed.path a 0 ω) i)*
        (E.observed.member a).response
          (assembledResidual (E.observed.member a).drift (E.observed.input 0 ω a)
            (E.observed.path a 0 ω) v) b ∂μ)=0) := by
  constructor
  · intro a i j h passage hl hu
    have hb := NativeExpectationRepair.drift_balance E a H (.inl (i,j))
      (centered_native_regime E h passage)
    have hp := A617Market.push_absent E a (.inl (i,j)) hl hu
    have hp0 : (∫ ω,E.observed.push a H ω (.inl (i,j)) ∂μ)=0 := by
      rw [integral_congr_ae (hp.mono fun ω hω ↦ hω H)]
      exact integral_zero _ _
    simpa only [NativeExpectationRepair.drift,NativeExpectationRepair.member,
      NativeExpectationRepair.input,NativeExpectationRepair.mode,NativeExpectationRepair.state,
      relation_drift_eq,hp0,zero_div,add_zero] using hb
  · intro a i b v h passage hl hu
    have hb := NativeExpectationRepair.drift_balance E a H _ (centered_native_regime E h passage)
    have hp := A617Market.push_absent E a (.inr (.inr (.inl (i,b,v)))) hl hu
    have hp0 : (∫ ω,E.observed.push a H ω (.inr (.inr (.inl (i,b,v)))) ∂μ)=0 := by
      rw [integral_congr_ae (hp.mono fun ω hω ↦ hω H)]
      exact integral_zero _ _
    rw [hp0,zero_div,add_zero] at hb
    have he : (fun ω ↦ NativeExpectationRepair.drift E a ω 0
        (.inr (.inr (.inl (i,b,v))))) = fun ω ↦ (E.observed.member a).η b*
        ((E.observed.member a).presence (mindTrace (E.observed.path a 0 ω) i)*
          (E.observed.member a).response (assembledResidual (E.observed.member a).drift
            (E.observed.input 0 ω a) (E.observed.path a 0 ω) v) b) := by
      funext ω
      simp only [NativeExpectationRepair.drift,NativeExpectationRepair.member,
        NativeExpectationRepair.state,NativeExpectationRepair.input,
        assembledDrift,Sum.elim_inr,Sum.elim_inl,EquationInstance.drift]
      ring
    rw [he,integral_const_mul] at hb
    exact (mul_eq_zero.mp hb).resolve_left ((E.admitted a).learning_positive b).ne'

/-- MC1's stationary D4/activity conclusion. D4's original loading is
zero by admission, proved internally. The activity conclusion retains
its original zero-floor push divided by the physical horizon H. -/
@[clause "21.11" 10]
theorem result_21_11_10_L645 (a : A) (H : ℝ≥0) (i : Fin (N a)) (l : Λ a)
    (hr : StationaryMomentHold E a H (.inr (.inr (.inr (i,l)))))
    (hx : StationaryMomentHold E a H (.inr (.inl i)))
    (passage : A648CenteredOccupation.FirstMomentUnstopping E (fun _ ↦ H) a (.inr (.inl i)))
    (htarget : Integrable (fun ω ↦ NativeExpectationRepair.target E a ω 0 i) μ)
    (upper : (E.normal.range a).upper (.inr (.inl i))=none) :
    (∫ ω,mindTrace (E.observed.path a 0 ω) i l ∂μ)=
      (∫ ω,mindActivity (E.observed.path a 0 ω) i ∂μ) ∧
    (E.observed.member a).activity.ν*
      ((∫ ω,NativeExpectationRepair.target E a ω 0 i ∂μ)-
        (∫ ω,mindActivity (E.observed.path a 0 ω) i ∂μ))+
        (∫ ω,E.observed.push a H ω (.inr (.inl i)) ∂μ)/H=0 ∧
    0 ≤ (∫ ω,E.observed.push a H ω (.inr (.inl i)) ∂μ)/H := by
  have hmean : (∫ ω,coordinateInnovation E a (.inr (.inr (.inr (i,l)))) H ω ∂μ)=0 := by
    rw [integral_congr_ae ((A617Market.trace_innovation_zero E a i l).mono
      fun ω hω ↦ hω H)]
    exact integral_zero _ _
  have hb := NativeExpectationRepair.drift_balance E a H _ (regime_with_mean E hr hmean)
  have hp0 : (∫ ω,E.observed.push a H ω (.inr (.inr (.inr (i,l)))) ∂μ)=0 := by
    rw [integral_congr_ae (E.normal.trace_zero.mono fun ω hω ↦ hω a H i l)]
    exact integral_zero _ _
  rw [hp0,zero_div,add_zero] at hb
  change (∫ ω,(E.observed.member a).rate l*
    (mindActivity (E.observed.path a 0 ω) i-mindTrace (E.observed.path a 0 ω) i l) ∂μ)=0 at hb
  rw [integral_const_mul] at hb
  have hxi : Integrable (fun ω ↦ mindActivity (E.observed.path a 0 ω) i) μ := hx.initial
  have hri : Integrable (fun ω ↦ mindTrace (E.observed.path a 0 ω) i l) μ := hr.initial
  rw [integral_sub hxi hri] at hb
  have htrace := (sub_eq_zero.mp ((mul_eq_zero.mp hb).resolve_left
    ((E.admitted a).rate_positive l).ne')).symm
  refine ⟨htrace,NativeExpectationRepair.activity_balance E a H i
    (centered_native_regime E hx passage) htarget,?_⟩
  apply div_nonneg _ H.coe_nonneg
  apply integral_nonneg_of_ae
  filter_upwards [E.normal.net,E.normal.lower_monotone,E.normal.zero,E.normal.upper_absent]
    with ω hn hm hz hu
  rw [hn a H,Pi.sub_apply,hu a _ upper H,sub_zero]
  have hh := hm a (.inr (.inl i)) (show (0:ℝ≥0) ≤ H from bot_le)
  simpa only [(hz a).1,Pi.zero_apply] using hh

def distributionCov (f g : Ω → ℝ) : ℝ :=
  (∫ ω,f ω*g ω ∂μ)-(∫ ω,f ω ∂μ)*(∫ ω,g ω ∂μ)

omit [Finite J] in
/-- 19.30 (2.4), centered at its printed invariant-occupation hold.
The mean-zero original innovation integrals are an explicit source hold
here. Endpoint laws and integrable full drifts imply their cancellation;
products and all gain dependence remain in the two exact covariances. -/
@[clause "19.30" 3]
theorem result_19_30_3_L645 (a : A) (H : ℝ≥0) (i j : Fin (N a))
    (h : StationaryMomentHold E a H (.inl (i,j)))
    (hmean : (∫ ω,coordinateInnovation E a (.inl (i,j)) H ω ∂μ)=0)
    (lower : (E.normal.range a).lower (.inl (i,j))=none)
    (upper : (E.normal.range a).upper (.inl (i,j))=none)
    (hFC : Integrable (fun ω ↦ meanForce E a ω i 0*meanPresence E a ω j 0) μ)
    (hγW : Integrable (fun ω ↦ GivenCompleteHistory.loss E a ω i 0*meanWeight E a ω i j 0) μ)
    (hγ : 0 < (∫ ω,GivenCompleteHistory.loss E a ω i 0 ∂μ)) :
    (∫ ω,meanWeight E a ω i j 0 ∂μ)=
      (∫ ω,meanForce E a ω i 0 ∂μ)/(∫ ω,GivenCompleteHistory.loss E a ω i 0 ∂μ)*
        (∫ ω,meanPresence E a ω j 0 ∂μ)+
      (distributionCov (μ:=μ) (fun ω ↦ meanForce E a ω i 0) (fun ω ↦ meanPresence E a ω j 0)-
        distributionCov (μ:=μ) (fun ω ↦ GivenCompleteHistory.loss E a ω i 0)
          (fun ω ↦ meanWeight E a ω i j 0))/(∫ ω,GivenCompleteHistory.loss E a ω i 0 ∂μ) := by
  have hb := NativeExpectationRepair.drift_balance E a H _ (regime_with_mean E h hmean)
  have hp := A617Market.push_absent E a (.inl (i,j)) lower upper
  have hp0 : (∫ ω,E.observed.push a H ω (.inl (i,j)) ∂μ)=0 := by
    rw [integral_congr_ae (hp.mono fun ω hω ↦ hω H)]
    exact integral_zero _ _
  rw [hp0,zero_div,add_zero] at hb
  have he : (fun ω ↦ NativeExpectationRepair.drift E a ω 0 (.inl (i,j))) =
      fun ω ↦ meanForce E a ω i 0*meanPresence E a ω j 0-
        GivenCompleteHistory.loss E a ω i 0*meanWeight E a ω i j 0 := by
    funext ω
    simpa only [NativeExpectationRepair.drift,NativeExpectationRepair.member,
      NativeExpectationRepair.input,NativeExpectationRepair.mode,NativeExpectationRepair.state,
      GivenCompleteHistory.writer,Real.toNNReal_zero] using mean_writer E a ω i j 0
  rw [he,integral_sub hFC hγW] at hb
  unfold distributionCov
  field_simp [hγ.ne']
  nlinarith only [hb]

end
end MindFormal.A641Awareness
