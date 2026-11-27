import MindFormal.Example.A640SharedReports.TrainingBounds

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A640SharedReports.Source
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

variable {H:ℝ≥0} (R:LearningReference (comparisonData false) H)
  (hstart:R.start.val=0) (hH:1≤(H:ℝ))
  (hu:∀ s∈Ioo (0:ℝ) 1,R.input s=fun _ ↦ teachingInput)

include hstart hH hu

theorem stopped_acquisition_error {t:ℝ} (ht:t∈Icc 0 1)
    (hstop:∀ s∈Icc 0 t,∀ i j,|refW R s i j|≤1/50000):
    ∀ i j,|refW R t i j-trainingLink t|≤46/10000000000:=by
  let e:ℝ→(Fin 3×Fin 3→ℝ):=fun s p ↦ refW R s p.1 p.2-trainingLink s
  let f:ℝ→(Fin 3×Fin 3→ℝ):=fun s p ↦
    trainingBracket (refX R s) (refR R s) (refW R s) p.1 p.2-
      (13/200)*(teachingLimit-trainingLink s)
  have hl:Continuous trainingLink:=by unfold trainingLink;fun_prop
  have hx:Continuous (refX R):=refX_continuous R
  have hr:Continuous (refR R):=refR_continuous R
  have hw:Continuous (refW R):=refW_continuous R
  have he:Continuous e:=by
    apply continuous_pi
    intro p
    change Continuous (fun s:ℝ ↦ refW R s p.1 p.2-trainingLink s)
    exact (((continuous_apply p.2).comp ((continuous_apply p.1).comp (refW_continuous R))).sub hl)
  have hf:Continuous f:=by
    apply continuous_pi
    intro p
    dsimp [f]
    unfold trainingBracket
    fun_prop
  have hi:∀ u∈Icc 0 t,e u=teachingGain • ∫ s in 0..u,f s:=by
    intro u hut
    ext p
    have hc:((∫ s in 0..u,f s) p)=(∫ s in 0..u,f s p):=by
      let pr:(Fin 3×Fin 3→ℝ)→L[ℝ]ℝ:=ContinuousLinearMap.proj p
      exact (pr.intervalIntegral_comp_comm (hf.intervalIntegrable 0 u)).symm
    change refW R u p.1 p.2-trainingLink u=teachingGain*((∫ s in 0..u,f s) p)
    rw [hc]
    have h1:IntervalIntegrable (fun s ↦ trainingBracket (refX R s) (refR R s)
        (refW R s) p.1 p.2) volume 0 u:=by
      have hh:Continuous (fun s ↦ trainingBracket (refX R s) (refR R s) (refW R s) p.1 p.2):=by
        unfold trainingBracket;fun_prop
      exact hh.intervalIntegrable _ _
    have h2:IntervalIntegrable (fun s ↦ (13/200)*(teachingLimit-trainingLink s)) volume 0 u:=
      ((continuous_const.sub hl).const_mul _).intervalIntegrable _ _
    rw [ref_training_relation R hstart hH hu p.1 p.2 ⟨hut.1,hut.2.trans ht.2⟩,
      trainingLink_integral]
    dsimp [f]
    rw [intervalIntegral.integral_sub h1 h2]
    ring
  have bs:=stopped_training_bounds R hstart hH hu ht hstop
  have hb:∀ s∈Icc 0 t,‖f s‖≤
      (601/10000)*((1/10)*Real.exp (-1000000*s)+288/10000000)+
      (263/2000)*((1/10)*(1+1000000*s)*Real.exp (-1000000*s)+288/10000000)+
      (51/625)*‖e s‖:=by
    intro s hs
    apply (pi_norm_le_iff_of_nonneg (by
      have hs0:=hs.1
      positivity)).mpr
    intro p
    rw [Real.norm_eq_abs]
    exact training_bracket_distance (refX R s) (refR R s) (refW R s) (trainingLink s)
      _ _ ‖e s‖ (by positivity) (by have hs0:=hs.1;positivity) (norm_nonneg _)
      (fun j ↦ (bs.1 s hs j).2) (hstop s hs) (bs.2.1 s hs) (bs.2.2 s hs)
      (fun i j ↦ norm_le_pi_norm (e s) (i,j)) p.1 p.2
  have hh:=training_integral_error ht e f he hf hi hb t ⟨ht.1,le_rfl⟩
  intro i j
  exact (norm_le_pi_norm (e t) (i,j)).trans hh

/-- The complete physical trajectory itself acquires the small rank-one
bank. The nine-link stopping box is removed by strict first-exit closure. -/
theorem acquisition_training:
    (∀ t∈Icc (0:ℝ) 1,∀ i j,|refW R t i j|<1/50000) ∧
    (∀ t∈Icc (0:ℝ) 1,∀ i j,|refW R t i j-trainingLink t|≤46/10000000000) ∧
    (∀ i j,|refW R 1 i j-1/100000|≤46/10000000000):=by
  let x:ℝ→(Fin 3×Fin 3→ℝ):=fun t p ↦ refW R t p.1 p.2
  let v:ℝ→(Fin 3×Fin 3→ℝ):=fun t _ ↦ trainingLink t
  have hx:Continuous x:=by
    apply continuous_pi
    intro p
    exact (continuous_apply p.2).comp ((continuous_apply p.1).comp (refW_continuous R))
  have hz:x 0=0:=by
    ext p
    change refState R 0 (.inl (p.1,p.2))=0
    rw [ref_zero R hstart]
    rfl
  have hc:=A617Judgment.SupportLearning.coordinate_cap_close (T:=1)
    (δ:=46/10000000000) (by norm_num) (by norm_num) (fun _:Fin 3×Fin 3 ↦ 1/50000)
    (fun _ ↦ 1/100000) (fun _ ↦ by norm_num) (fun _ ↦ by norm_num)
    (fun _ ↦ by norm_num) x v hx hz
    (fun t ht _ ↦ by
      dsimp [v]
      rw [abs_of_nonneg (trainingLink_bounds ht).1]
      exact (trainingLink_bounds ht).2)
    (fun t ht hs p ↦ stopped_acquisition_error R hstart hH hu ht
      (fun s hs' i j ↦ hs s hs' (i,j)) p.1 p.2)
  refine ⟨fun t ht i j ↦ hc.1 t ht (i,j),fun t ht i j ↦ hc.2 t ht (i,j),?_⟩
  intro i j
  have hh:=hc.2 1 ⟨by norm_num,le_rfl⟩ (i,j)
  have he:trainingLink 1=1/100000:=by
    simpa only [trainingLink,mul_one,neg_mul] using teachingGain_endpoint
  simpa only [x,v,he] using hh

end
end MindFormal.A640SharedReports.Source
