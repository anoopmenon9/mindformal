import MindTag
import MindFormal.Run.A672Repairs.OriginalL2
import MindFormal.Chapters.Ch18.A641Awareness.StationaryMoments

set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false

namespace MindFormal.A672Repairs
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter GroupsWorld A641Awareness
open CountableScopeRepair.CompleteProjection
open scoped NNReal BigOperators
variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Finite J]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a,Fintype (V a)] [∀ a,Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A:=A) (N:=N) (n:=n) (V:=V) (Λ:=Λ) hB)

theorem l2_native_regime {a : A} {H : ℝ≥0}
    {c : CoordinateIndex (Fin (N a)) (n a) (V a) (Λ a)}
    (h : StationaryMomentHold E a H c)
    (noise : OriginalL2 (ℱ:=ℱ) (μ:=μ) H (coordinateLoading E a c)) :
    NativeExpectationRepair.DriftRegime E a H c :=
  regime_with_mean E h (coordinate_originalL2 E a H c noise).2.2.2

/-- MC1 stationary full II and every III kind/horizon on the supplied native
augmented pair/stream regime. The printed L2 original rows are matched to
all installed stopped equations before their genuine L2 integral is centered.
Only first state moments and integrable full writers/pushes are required.
Both II terms and the gain remain inside the expectation; each actual
positive III learning rate cancels. No state L2, UI or unstopping hold. -/
@[clause "21.11" 9]
theorem result_21_11_9_L673 (H : ℝ≥0) :
    (∀ a (i j : Fin (N a)),
      StationaryMomentHold E a H (.inl (i,j)) →
      OriginalL2 (ℱ:=ℱ) (μ:=μ) H (coordinateLoading E a (.inl (i,j))) →
      (E.normal.range a).lower (.inl (i,j))=none →
      (E.normal.range a).upper (.inl (i,j))=none →
      (∫ ω,currentGain (E.observed.member a).drift (E.observed.input 0 ω a)
        (E.observed.path a 0 ω)*structuralBracket (E.observed.member a).drift
          (E.observed.input 0 ω a) (E.observed.rawMode 0 ω a) (E.observed.path a 0 ω) i j ∂μ)=0) ∧
    (∀ a (i : Fin (N a)) (b : Fin (n a)) (v : V a),
      StationaryMomentHold E a H (.inr (.inr (.inl (i,b,v)))) →
      OriginalL2 (ℱ:=ℱ) (μ:=μ) H (coordinateLoading E a
        (.inr (.inr (.inl (i,b,v))))) →
      (E.normal.range a).lower (.inr (.inr (.inl (i,b,v))))=none →
      (E.normal.range a).upper (.inr (.inr (.inl (i,b,v))))=none →
      (∫ ω,(E.observed.member a).presence (mindTrace (E.observed.path a 0 ω) i)*
        (E.observed.member a).response
          (assembledResidual (E.observed.member a).drift (E.observed.input 0 ω a)
            (E.observed.path a 0 ω) v) b ∂μ)=0) := by
  constructor
  · intro a i j h passage hl hu
    have hb := NativeExpectationRepair.drift_balance E a H (.inl (i,j))
      (l2_native_regime E h passage)
    have hp := A617Market.push_absent E a (.inl (i,j)) hl hu
    have hp0 : (∫ ω,E.observed.push a H ω (.inl (i,j)) ∂μ)=0 := by
      rw [integral_congr_ae (hp.mono fun ω hω ↦ hω H)]
      exact integral_zero _ _
    simpa only [NativeExpectationRepair.drift,NativeExpectationRepair.member,
      NativeExpectationRepair.input,NativeExpectationRepair.mode,NativeExpectationRepair.state,
      relation_drift_eq,hp0,zero_div,add_zero] using hb
  · intro a i b v h passage hl hu
    have hb := NativeExpectationRepair.drift_balance E a H _ (l2_native_regime E h passage)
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
its original zero-floor push divided by the physical horizon H, and
derives that its regulator is constant on intervals strictly above zero. -/
@[clause "21.11" 10]
theorem result_21_11_10_L673 (a : A) (H : ℝ≥0) (i : Fin (N a)) (l : Λ a)
    (hr : StationaryMomentHold E a H (.inr (.inr (.inr (i,l)))))
    (hx : StationaryMomentHold E a H (.inr (.inl i)))
    (passage : OriginalL2 (ℱ:=ℱ) (μ:=μ) H (coordinateLoading E a (.inr (.inl i))))
    (htarget : Integrable (fun ω ↦ NativeExpectationRepair.target E a ω 0 i) μ)
    (floor : (E.normal.range a).lower (.inr (.inl i))=some 0)
    (upper : (E.normal.range a).upper (.inr (.inl i))=none) :
    (∫ ω,mindTrace (E.observed.path a 0 ω) i l ∂μ)=
      (∫ ω,mindActivity (E.observed.path a 0 ω) i ∂μ) ∧
    (E.observed.member a).activity.ν*
      ((∫ ω,NativeExpectationRepair.target E a ω 0 i ∂μ)-
        (∫ ω,mindActivity (E.observed.path a 0 ω) i ∂μ))+
        (∫ ω,E.observed.push a H ω (.inr (.inl i)) ∂μ)/H=0 ∧
    0 ≤ (∫ ω,E.observed.push a H ω (.inr (.inl i)) ∂μ)/H ∧
    (∀ᵐ ω ∂μ,∀ s t : ℝ≥0,s ≤ t →
      (∀ v ∈ Icc s t,0 < mindActivity (E.observed.path a v ω) i) →
      E.normal.lower a s ω (.inr (.inl i))=E.normal.lower a t ω (.inr (.inl i))) := by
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
    (l2_native_regime E hx passage) htarget,?_,?_⟩
  · apply div_nonneg _ H.coe_nonneg
    apply integral_nonneg_of_ae
    filter_upwards [E.normal.net,E.normal.lower_monotone,E.normal.zero,E.normal.upper_absent]
      with ω hn hm hz hu
    rw [hn a H,Pi.sub_apply,hu a _ upper H,sub_zero]
    have hh := hm a (.inr (.inl i)) (show (0:ℝ≥0) ≤ H from bot_le)
    simpa only [(hz a).1,Pi.zero_apply] using hh
  · filter_upwards [E.normal.lower_support] with ω hs s t hst hp
    exact hs a (.inr (.inl i)) 0 floor s t hst hp

end
end MindFormal.A672Repairs
