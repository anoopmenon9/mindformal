import MindFormal.Example.A640SharedReports.NativeEnclosure
import MindFormal.Run.GroupsWorld.NativeMargins

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A640SharedReports.Source
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

theorem mind_action_score {A:Type} [Fintype A] (a:A) (floor flip fanout:Bool)
    (epsilon noise:ℝ) (z:PhysicalState 3 2 Unit Unit) (i:Fin 3):
    (mind a floor flip fanout epsilon noise).reads.scores false z i=
      mindActivity z.val i+epsilon*(mindValue z.val i 0 ()-mindValue z.val i 1 ()):=rfl

theorem mind_action_guard {A:Type} [Fintype A] (a:A) (floor flip fanout:Bool)
    (epsilon noise:ℝ) (z:PhysicalState 3 2 Unit Unit) (i:Fin 3):
    (mind a floor flip fanout epsilon noise).reads.guards false z i=
      if i≠2 then mindActivity z.val i+epsilon*(mindValue z.val i 0 ()-mindValue z.val i 1 ())-
        (if fanout then 1/20 else 9/50) else -1:=by
  cases fanout <;> simp [mind,withFunctions,RationalMind.toInstance,groupData,data,PhysicalNativeReads.guards,
    physicalReadState,output]

/-- Value-sensitive native action reads inherit the full-state corridor.
The score's reward and cost terms remain present. -/
theorem action_output_error {epsilon:ℝ} (he:0≤epsilon) (he1:epsilon≤1/1000000000000)
    (z y:State) (hy:∀ i b,mindValue y i b ()=0) (hd:‖z-y‖≤1/200000000) (i:Fin 3):
    |mindActivity z i+epsilon*(mindValue z i 0 ()-mindValue z i 1 ())-mindActivity y i|
      ≤6/1000000000:=by
  have hcoord (c:Coord):|z c-y c|≤1/200000000:=by
    simpa only [Real.norm_eq_abs,Pi.sub_apply] using (norm_le_pi_norm (z-y) c).trans hd
  have hx:|mindActivity z i-mindActivity y i|≤1/200000000:=hcoord (.inr (.inl i))
  have hv (b:Fin 2):|mindValue z i b ()|≤1/200000000:=by
    have hh:=hcoord (.inr (.inr (.inl (i,b,()))))
    change |mindValue z i b ()-mindValue y i b ()|≤_ at hh
    simpa only [hy,sub_zero] using hh
  have hdv:=abs_sub (mindValue z i 0 ()) (mindValue z i 1 ())
  have hh:=abs_add_le (mindActivity z i-mindActivity y i)
    (epsilon*(mindValue z i 0 ()-mindValue z i 1 ()))
  rw [abs_mul,abs_of_nonneg he] at hh
  have hm:=mul_le_mul_of_nonneg_left hdv he
  have hm':=mul_le_mul_of_nonneg_right he1 (show (0:ℝ)≤1/100000000 by norm_num)
  have heq:mindActivity z i+epsilon*(mindValue z i 0 ()-mindValue z i 1 ())-mindActivity y i=
      (mindActivity z i-mindActivity y i)+epsilon*(mindValue z i 0 ()-mindValue z i 1 ()):=by ring
  rw [heq]
  nlinarith [hv 0,hv 1]

variable {Ω:Type*} {A:Type} [mΩ:MeasurableSpace Ω] [Fintype A]
  {μ:Measure Ω} [IsProbabilityMeasure μ] {ℱ:Filtration ℝ≥0 mΩ}
  {B:(A×Sources)→ℝ≥0→Ω→ℝ} {hB:BrownianFiltration μ ℱ B}
  (E:CompleteExperiment (A:=A) (N:=fun _ ↦ 3) (n:=fun _ ↦ 2)
    (V:=fun _ ↦ Unit) (Λ:=fun _ ↦ Unit) hB)

theorem native_action_guard (a:A) (floor flip fanout:Bool) (epsilon noise:ℝ)
    (hm:E.observed.member a=mind a floor flip fanout epsilon noise)
    (H:ℝ≥0) (ω:Ω) {t:ℝ} (ht:t∈Icc (0:ℝ) H)
    (hp:PhysicalMindState (E.observed.path a t.toNNReal ω)) (i:Fin 3):
    E.observed.nativeGuard H ω a false t i=
      if i≠2 then mindActivity (E.observed.path a t.toNNReal ω) i+
        epsilon*(mindValue (E.observed.path a t.toNNReal ω) i 0 ()-
          mindValue (E.observed.path a t.toNNReal ω) i 1 ())-
        (if fanout then 1/20 else 9/50) else -1:=by
  unfold ObservedContinuation.nativeGuard
  rw [ContinuousMap.coe_IccExtend,Set.IccExtend_of_mem _ _ ht,hm,mind_action_guard]
  simp only [retractPath,processPath,ContinuousMap.coe_mk,physicalRetract_of_physical hp]

end
end MindFormal.A640SharedReports.Source
