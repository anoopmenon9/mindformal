import MindFormal.Run.CountableContinuationRepair.Native
import MindFormal.Run.CountableContinuationRepair.SharpNative
import MindFormal.Run.LearningReference

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A640SharedReports
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld CountableContinuationRepair
open scoped NNReal
attribute [local instance] Classical.propDecidable

variable {Ω A J:Type*} [mΩ:MeasurableSpace Ω] [Fintype A] [Countable J]
  {N n:A→ℕ} {V Λ:A→Type*} [∀ a,Fintype (V a)] [∀ a,Fintype (Λ a)]
  {μ:Measure Ω} [IsProbabilityMeasure μ] {ℱ:Filtration ℝ≥0 mΩ}
  {B:J→ℝ≥0→Ω→ℝ} {hB:BrownianFiltration μ ℱ B}
  (E:CompleteExperiment (A:=A) (N:=N) (n:=n) (V:=V) (Λ:=Λ) hB)

/-- On the ordinary activity floor, a verified learning reference has a
zero normal correction. The floor stays in the native comparison. -/
def referenceNormal (a:A) (hfloor:OrdinaryFloor E a) {H:ℝ≥0}
    {d:MindDriftData (Fin (N a)) (n a) (V a) (Λ a)} (R:LearningReference d H):
    NormalPath H.coe_nonneg (E.normal.range a).lower (E.normal.range a).upper R.path where
  lower:=0
  upper:=0
  lower_mono _:=monotone_const
  upper_mono _:=monotone_const
  lower_zero:=rfl
  upper_zero:=rfl
  lower_range:=by
    intro c b hb t
    cases hc:mindFloor c
    · rw [hfloor.other c hc] at hb
      contradiction
    · rcases c with ij | (i | (iba | il))
      · simp [mindFloor] at hc
      · rw [hfloor.activity] at hb
        cases hb
        exact (R.physical t).1 i
      · simp [mindFloor] at hc
      · simp [mindFloor] at hc
  upper_range:=by intro c b hb;rw [hfloor.upper] at hb;contradiction
  lower_absent:=by intros;rfl
  upper_absent:=by intros;rfl
  lower_support:=by intros;rfl
  upper_support:=by intros;rfl

omit [Countable J] in
/-- Full native comparison on a conull set. Its inputs, pulses, all II/III
rows, traces and original normal pushes are extracted from the complete
experiment. Only a local coefficient inequality and original-driver bound
are used; the path enclosure follows by first contact. -/
theorem native_comparison (a:A) (hfloor:OrdinaryFloor E a) (H:ℝ≥0):
    ∀ᵐ ω ∂μ,∀ {d:MindDriftData (Fin (N a)) (n a) (V a) (Λ a)}
      (R:LearningReference d H) {L K epsilon b C:ℝ},
      0≤L → 0≤K → 0≤epsilon → 0≤b → 0<C →
      E.observed.path a 0 ω=R.start.val →
      (∀ t:HorizonTime (H:ℝ),∀ c,
        |CountableScopeRepair.CompleteProjection.coordinateInnovation E a c ⟨t,t.property.1⟩ ω|≤b) →
      (∀ t:HorizonTime (H:ℝ),∀ z,PhysicalMindState z → ‖z-R.path t‖≤C →
        ‖assembledDrift (E.observed.member a).drift (E.observed.input ⟨t,t.property.1⟩ ω a)
          (E.observed.rawMode ⟨t,t.property.1⟩ ω a) z-
          assembledDrift d (R.input t) (R.mode t) (R.path t)‖≤L*‖z-R.path t‖+K*epsilon) →
      2*(b+K*epsilon*H)*Real.exp (2*L*H)<C →
      ∀ t:HorizonTime (H:ℝ),‖E.observed.path a ⟨t,t.property.1⟩ ω-R.path t‖≤
        2*(b+K*epsilon*H)*Real.exp (2*L*H):=by
  filter_upwards [native_representation E a H,E.observed.physical] with ω hn hp
  intro d R L K epsilon b C hL hK he hb hC hstart hw hlocal hclose
  obtain ⟨hf,w,p,hwa,hx⟩:=hn
  let q:=referenceNormal E a hfloor R
  have hy:∀ t,R.path t=forcingInput H.coe_nonneg
      (learningForcing d H.coe_nonneg R.input R.mode R.path) R.integrable R.start.val 0 t+q.correction t:=by
    intro t
    have hh:=congrArg (fun z:C(HorizonTime (H:ℝ),MindState (Fin (N a)) (n a) (V a) (Λ a)) ↦ z t)
      (learningReference_floor_inactive R)
    simpa only [LearningReference.free,q,referenceNormal,NormalPath.correction,
      ContinuousMap.sub_apply,ContinuousMap.zero_apply,sub_self,add_zero] using hh
  have hc:=normal_corridor_closed H.coe_nonneg (E.normal.range a).lower (E.normal.range a).upper
    (nativeWriter E a ω) (learningForcing d H.coe_nonneg R.input R.mode R.path) hf R.integrable
    (E.observed.path a 0 ω) R.start.val w 0 (onHorizon (nativePath E a ω)) R.path p q hx hy
    (d0:=0) (dw:=b) (L:=L) (Δ:=K*epsilon*H) (R:=C)
    le_rfl hb hL (by positivity) (by rw [hstart,sub_self,norm_zero])
    (fun _ _ t _ ↦ by
      simp only [ContinuousMap.zero_apply,sub_zero]
      apply (pi_norm_le_iff_of_nonneg hb).mpr
      intro c
      rw [Real.norm_eq_abs,hwa]
      exact hw t c)
    (fun _ ↦ K*epsilon) intervalIntegrable_const
    (fun t ↦ by simp only [intervalIntegral.integral_const,sub_zero,smul_eq_mul];
                 nlinarith [mul_nonneg hK he,t.property.2])
    (fun t ht ↦ by
      dsimp only [nativeWriter,CountableScopeRepair.CompleteProjection.writer,learningForcing]
      rw [ContinuousMap.coe_IccExtend,Set.IccExtend_val]
      have htt:(t:ℝ).toNNReal=(⟨t,t.property.1⟩:ℝ≥0):=by ext;exact Real.coe_toNNReal _ t.property.1
      rw [htt]
      exact hlocal t _ (hp a _) ht)
    (by change ‖E.observed.path a 0 ω-R.path ⟨0,le_rfl,H.coe_nonneg⟩‖<C
        rw [learningReference_initial, hstart,sub_self,norm_zero];exact hC)
    (by simpa only [zero_add] using hclose)
  exact fun t ↦ by simpa only [zero_add,onHorizon,nativePath,ContinuousMap.coe_mk] using (hc t).1

end
end MindFormal.A640SharedReports
