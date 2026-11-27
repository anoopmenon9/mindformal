import MindFormal.Run.A695LearningValue.TargetGate
import MindFormal.Run.A695LearningValue.ActivityLabelRead
import MindFormal.Example.A641Awareness.ScalarSupport
import MindFormal.Equations.NativeRaceCertificate

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695LearningValue.TargetGate
noncomputable section
open Set MeasureTheory A641Awareness.ZeroTargets
open scoped NNReal
attribute [local instance] Classical.decEq Classical.propDecidable

def parameters (noise : ℝ) (hn : 0 < noise) : Parameters where
  noise := noise
  rate := 1
  horizon := 1
  trace := 1
  noise_pos := hn
  rate_pos := by norm_num
  horizon_pos := by norm_num
  trace_pos := by norm_num
  awareness := 1

def valueBank (b : Fin 2) : ℝ := if b=0 then 1 else 0

variable {Ω : Type*} [MeasurableSpace Ω]

def witness {noise : ℝ} (hn : 0 < noise) (G : EquationGround Ω Coord)
    (hG : CompletedEquationGround G) (ω : Ω) := global (parameters noise hn) G hG 0 valueBank ω

theorem witness_start {noise : ℝ} (hn : 0 < noise) (G : EquationGround Ω Coord)
    (hG : CompletedEquationGround G) (ω : Ω) :
    mindActivity ((witness hn G hG ω).state 0) 0=0 ∧
      (witness hn G hG ω).reads.guards true ((witness hn G hG ω).realPath 0) 0<0 ∧
      0 < (witness hn G hG ω).reads.guards false ((witness hn G hG ω).realPath 0) 0 := by
  have hz := global_start (parameters noise hn) G hG 0 valueBank ω
  refine ⟨?_,?_,?_⟩
  · change mindActivity ((global (parameters noise hn) G hG 0 valueBank ω).state 0) 0=0
    rw [hz]
    rfl
  · change min (mindActivity ((witness hn G hG ω).state 0) 0-1) _<0
    apply (min_le_left _ _).trans_lt
    change mindActivity ((global (parameters noise hn) G hG 0 valueBank ω).state 0) 0-1<0
    rw [hz]
    norm_num [start,mindActivity]
  · change 0 < UnconfinedLearning.contrast
      ((global (parameters noise hn) G hG 0 valueBank ω).state 0)-0
    rw [hz]
    norm_num [start,valueBank,UnconfinedLearning.contrast,mindValue]

/-- Value supplies a strictly qualifying native action at zero activity,
even while awareness and the deterministic activity target are absent. -/
theorem witness_action {noise : ℝ} (hn : 0 < noise) (G : EquationGround Ω Coord)
    (hG : CompletedEquationGround G) (ω : Ω) (H : ℝ≥0) :
    ((((witness hn G hG ω).native H false).search 0).event)=some (0,0) := by
  let R := witness hn G hG ω
  obtain ⟨t,ht,he⟩ := native_first_certificate ((R.native H false).search 0) 0
    (L := 0) (U := 0) (by rw [(R.native H false).initial_release]) H.coe_nonneg
    (fun s hs _ _ ↦ by rw [(R.native H false).initial_release] at hs; linarith)
    (witness_start hn G hG ω).2.2.le
    (by intro s hs j hj; exact False.elim (hj (Subsingleton.elim _ _)))
  have ht0 : t=0 := le_antisymm ht.2 ht.1
  subst t
  exact he

def gateSearch (Z : PhysicalGlobalData 1 2 Unit Unit) (H : ℝ≥0) (bar : ℝ) :=
  compactNativeSearch H.coe_nonneg (0, activityGuard Z 0 H bar (fun i : Fin 1 ↦ i))
    (fun _ _ ↦ 0)

/-- A positive finite passage of a genuinely noisy native activity with
zero deterministic target. The support event is derived from the original
Brownian source; it is not supplied as an acquisition or crossing premise. -/
theorem positive_gate {noise : ℝ} (hn : 0 < noise) (G : EquationGround Ω Coord)
    (hG : CompletedEquationGround G) (H : ℝ≥0) (hH : 0 < H) {bar : ℝ} (hb : 0 < bar) :
    0 < G.μ {ω | ∃ t ∈ Ioc (0:ℝ) H,
      (gateSearch (witness hn G hG ω) H bar).event=some (t,0)} := by
  have hp := (endpoint_both_positive (parameters noise hn) G hG 0 valueBank H hH hb).1
  apply hp.trans_le (measure_mono ?_)
  intro ω hω
  let Z := witness hn G hG ω
  let S := gateSearch Z H bar
  have hguard (t : ℝ) (ht : t ∈ Icc 0 (H:ℝ)) :
      (activityGuard Z 0 H bar (fun i : Fin 1 ↦ i)).IccExtend H.coe_nonneg t 0=
        mindActivity (Z.state t) 0-bar := by
    rw [show (activityGuard Z 0 H bar (fun i : Fin 1 ↦ i)).IccExtend H.coe_nonneg t=
        (activityGuard Z 0 H bar (fun i : Fin 1 ↦ i)) ⟨t,ht⟩ from
      Set.IccExtend_val H.coe_nonneg (activityGuard Z 0 H bar (fun i : Fin 1 ↦ i)) ⟨t,ht⟩]
    change mindActivity (Z.state (0+t)) 0-bar=mindActivity (Z.state t) 0-bar
    rw [zero_add]
  obtain ⟨t,j,he,_⟩ := native_qualified_by S (t := (H:ℝ)) ⟨H.coe_nonneg,le_rfl⟩ 0 (by
    change 0 ≤ (activityGuard Z 0 H bar (fun i : Fin 1 ↦ i)).IccExtend H.coe_nonneg H 0
    rw [hguard H ⟨H.coe_nonneg,le_rfl⟩]
    exact sub_nonneg.mpr hω)
  have hj : j=0 := Subsingleton.elim _ _
  subst j
  have ha := S.attained t 0 he
  refine ⟨t,⟨?_,ha.2.1⟩,he⟩
  by_contra ht
  have ht0 : t=0 := le_antisymm (not_lt.mp ht) ha.1
  subst t
  have hq := ha.2.2
  change 0 ≤ (activityGuard Z 0 H bar (fun i : Fin 1 ↦ i)).IccExtend H.coe_nonneg 0 0 at hq
  rw [hguard 0 ⟨le_rfl,H.coe_nonneg⟩,(witness_start hn G hG ω).1] at hq
  linarith

theorem noise_cannot_be_deleted {noise : ℝ} (hn : 0 < noise) (G : EquationGround Ω Coord)
    (hG : CompletedEquationGround G) (H : ℝ≥0) (hH : 0 < H) :
    0 < G.μ {ω | ¬ ∀ t ∈ Icc (0:ℝ) H, mindActivity ((witness hn G hG ω).state t) 0 ≤ 0} := by
  have hp := (endpoint_both_positive (parameters noise hn) G hG 0 valueBank H hH
    (by norm_num : (0:ℝ)<1)).1
  apply hp.trans_le (measure_mono ?_)
  intro ω hω hz
  change 1 ≤ mindActivity ((witness hn G hG ω).state H) 0 at hω
  have hh := hz H ⟨H.coe_nonneg,le_rfl⟩
  linarith

theorem witness_target_zero {noise : ℝ} (hn : 0 < noise) (G : EquationGround Ω Coord)
    (hG : CompletedEquationGround G) (ω : Ω) (t : ℝ) :
    (witness hn G hG ω).target 0 t=0 :=
  actual_target_zero (parameters noise hn) G hG 0 valueBank ω t 0

theorem witness_original_noise {noise : ℝ} (hn : 0 < noise) (G : EquationGround Ω Coord)
    (hG : CompletedEquationGround G) :
    ∀ᵐ ω ∂G.μ, ∀ t : ℝ≥0,
      (witness hn G hG ω).driver t (.inr (.inl 0))=
        noise*G.brownian (.inr (.inl 0)) t ω := by
  filter_upwards [ae_fields (parameters noise hn) G hG 0 valueBank] with ω hh t
  change (global (parameters noise hn) G hG 0 valueBank ω).driver t (.inr (.inl 0))=_
  rw [hh.1,driver_activity]
  rfl

end
end MindFormal.A695LearningValue.TargetGate
