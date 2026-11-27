import MindFormal.Example.A640SharedReports.TrainingTarget
import MindFormal.Tools.A640SharedReports.TrainingEstimate
import MindFormal.Run.WritingVariation

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A640SharedReports.Source
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

variable {floor:Bool} {H:ℝ≥0} (R:LearningReference (comparisonData floor) H)

def refState (t:ℝ):State:=R.path.IccExtend H.coe_nonneg t
def refX (t:ℝ):Fin 3→ℝ:=mindActivity (refState R t)
def refR (t:ℝ):Fin 3→ℝ:=fun i ↦ mindTrace (refState R t) i ()
def refW (t:ℝ):Fin 3→Fin 3→ℝ:=mindRelation (refState R t)

theorem refState_at {t:ℝ} (ht:t∈Icc (0:ℝ) H):
    refState R t=R.path ⟨t,ht⟩:=by
  exact IccExtend_of_mem H.coe_nonneg R.path ht

theorem refX_continuous:Continuous (refX R):=by
  apply continuous_pi
  intro i
  change Continuous (fun t:ℝ ↦ (R.path.IccExtend H.coe_nonneg t) (.inr (.inl i)))
  exact (continuous_apply (.inr (.inl i):Coord)).comp (R.path.IccExtend H.coe_nonneg).continuous
theorem refR_continuous:Continuous (refR R):=by
  apply continuous_pi
  intro i
  change Continuous (fun t:ℝ ↦ (R.path.IccExtend H.coe_nonneg t) (.inr (.inr (.inr (i,())))))
  exact (continuous_apply (.inr (.inr (.inr (i,()))):Coord)).comp (R.path.IccExtend H.coe_nonneg).continuous
theorem refW_continuous:Continuous (refW R):=by
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  change Continuous (fun t:ℝ ↦ (R.path.IccExtend H.coe_nonneg t) (.inl (i,j)))
  exact (continuous_apply (.inl (i,j):Coord)).comp (R.path.IccExtend H.coe_nonneg).continuous

theorem ref_signed (hstart:R.start.val=0) {t:ℝ} (ht:t∈Icc (0:ℝ) H)
    (c:Coord) (hc:mindFloor c=false):
    refState R t c=∫ s in 0..t,assembledDrift (comparisonData floor)
      (R.input s) (R.mode s) (refState R s) c:=by
  rw [refState_at R ht]
  have hh:=learningReference_coordinate R ⟨t,ht⟩ c
  simpa only [hstart,Pi.zero_apply,hc,Bool.false_eq_true,ite_false,
    add_zero,zero_add,learningForcing,refState] using hh

/-- D4 is derived from the same full reference equation; its entering
trace is zero because the physical preparation is zero. -/
theorem ref_trace (hstart:R.start.val=0) (i:Fin 3) {t:ℝ} (ht:t∈Icc (0:ℝ) H):
    refR R t i=expConv 1000000 0 (fun s ↦ refX R s i) t:=by
  have hw:∀ s∈Icc 0 t,refR R s i=(0:ℝ)+
      (∫ u in 0..s,1000000*refX R u i-1000000*refR R u i)+(fun _ ↦ (0:ℝ)) s:=by
    intro s hs
    have hh:=ref_signed R hstart ⟨hs.1,hs.2.trans ht.2⟩ (.inr (.inr (.inr (i,())))) rfl
    change refR R s i=_ at hh
    rw [hh]
    simp only [zero_add,add_zero]
    apply intervalIntegral.integral_congr
    intro u _
    dsimp only
    rw [comparison_trace]
    change 1000000*(refX R u i-refR R u i)=_
    ring
  have hx:Continuous (fun s ↦ refX R s i):=(continuous_apply i).comp (refX_continuous R)
  have hr:Continuous (fun s ↦ refR R s i):=(continuous_apply i).comp (refR_continuous R)
  have hh:=linear_variation ht.1 (fun s ↦ refR R s i) (fun _ ↦ 0)
    (fun _ ↦ 1000000) (fun s ↦ 1000000*refX R s i) intervalIntegrable_const
    ((hx.const_mul _).intervalIntegrable _ _) hr continuous_const hw
  simp only [mul_zero,sub_zero,intervalIntegral.integral_zero,add_zero,
    intervalIntegral.integral_const,smul_eq_mul,sub_zero,zero_add] at hh
  have hi:(∫ s in 0..t,Real.exp (s*1000000)*(1000000*refX R s i))=
      1000000*∫ s in 0..t,Real.exp (1000000*s)*refX R s i:=by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro s _
    dsimp only
    ring_nf
  rw [hi] at hh
  simpa only [expConv,zero_add,mul_comm t (1000000:ℝ),neg_mul] using hh

/-- The all-three-port training target is obtained from the actual input
on the open training interval, so a switch exactly at its endpoint is kept. -/
theorem ref_training_activity (hstart:R.start.val=0) (hH:1≤(H:ℝ))
    (hu:∀ s∈Ioo (0:ℝ) 1,R.input s=fun _ ↦ teachingInput)
    (i:Fin 3) {t:ℝ} (ht:t∈Icc 0 1):
    refX R t i=expConv 1000000 0
      (fun s ↦ trainingTarget (if floor then 12 else 1) (refX R s) (refW R s) i) t:=by
  have htH:t∈Icc (0:ℝ) H:=⟨ht.1,ht.2.trans hH⟩
  change refState R t (.inr (.inl i))=_
  rw [refState_at R htH,learningReference_activity_convolution R i ⟨t,htH⟩,hstart]
  simp only [Pi.zero_apply,mul_zero,zero_add]
  rw [expConv_eq]
  simp only [mul_zero,zero_add]
  change 1000000*(∫ s in 0..t,Real.exp (-1000000*(t-s))*R.target i s)=_
  congr 1
  apply intervalIntegral.integral_congr_Ioo_of_le ht.1
  intro s hs
  dsimp only
  congr 1
  unfold LearningReference.target
  rw [show R.input s=(fun _ ↦ teachingInput) from hu s ⟨hs.1,hs.2.trans_le ht.2⟩]
  unfold trainingTarget
  rw [comparison_sigma,comparison_g]
  congr 1
  funext j
  rw [comparison_inputs]
  rfl

theorem ref_training_relation (hstart:R.start.val=0) (hH:1≤(H:ℝ))
    (hu:∀ s∈Ioo (0:ℝ) 1,R.input s=fun _ ↦ teachingInput)
    (i j:Fin 3) {t:ℝ} (ht:t∈Icc 0 1):
    refW R t i j=teachingGain*∫ s in 0..t,
      trainingBracket (refX R s) (refR R s) (refW R s) i j:=by
  change refState R t (.inl (i,j))=_
  rw [ref_signed R hstart ⟨ht.1,ht.2.trans hH⟩ _ rfl,← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr_Ioo_of_le ht.1
  intro s hs
  dsimp only
  rw [comparison_relation,hu s ⟨hs.1,hs.2.trans_le ht.2⟩]
  rfl

end
end MindFormal.A640SharedReports.Source
