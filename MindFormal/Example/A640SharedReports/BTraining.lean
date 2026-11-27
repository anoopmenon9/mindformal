import MindFormal.Example.A640SharedReports.TrainingBounds
import MindFormal.Tools.A617Judgment.SupportQueryWriterBounds

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A640SharedReports.Source
noncomputable section
open Set MeasureTheory A595Carried A617Judgment.SupportLearning
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

theorem training_bracket_b_bound (x r:Fin 3→ℝ) (W:Fin 3→Fin 3→ℝ)
    (hx:∀ i,|x i|≤3/250) (hr:∀ i,|r i|≤3/250)
    (hW:∀ i j,|W i j|≤1/50000) (i j:Fin 3):
    |trainingBracket x r W i j|≤931/1000000:=by
  have he:trainingBracket x r W i j=relationWriter (1/2) 1 (fun _ ↦ teachingInput) x r W i j:=by
    rw [relationWriter_expanded]
    unfold trainingBracket
    ring
  rw [he]
  have hh:=query_relation_bound (β:=1/2) (m:=1) (X:=3/250) (K:=1/50000) (E:=143/1000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun _:Fin 3 ↦ teachingInput) x r W (fun _ ↦ by
      rw [abs_of_pos teachingInput_bounds.1];exact teachingInput_bounds.2.le) hx hr hW i j
  exact hh.trans (by norm_num)

variable {H:ℝ≥0} (R:LearningReference (comparisonData true) H)
  (hstart:R.start.val=0) (hH:1≤(H:ℝ))
  (hu:∀ s∈Ioo (0:ℝ) 1,R.input s=fun _ ↦ teachingInput)
include hstart hH hu

theorem stopped_b_training {t:ℝ} (ht:t∈Icc 0 1)
    (hstop:∀ s∈Icc 0 t,∀ i j,|refW R s i j|≤1/50000):
    ∀ s∈Icc 0 t,∀ i,|refX R s i|≤3/250 ∧ |refR R s i|≤3/250:=by
  have hsub {s:ℝ} (hs:s∈Icc 0 t):s∈Icc 0 1:=⟨hs.1,hs.2.trans ht.2⟩
  have htc (i:Fin 3):Continuous (fun s ↦ trainingTarget 12 (refX R s) (refW R s) i):=
    training_target_continuous (by norm_num) _ _ (refX_continuous R) (refW_continuous R) i
  have hxc:∀ s∈Icc 0 t,∀ i,|refX R s i|≤3/250:=by
    intro s hs i
    rw [ref_training_activity R hstart hH hu i (hsub hs)]
    simp only [ite_true]
    have hb:=expConv_bounds (by norm_num : (0:ℝ)<1000000) hs.1 (le_rfl : (0:ℝ)≤0)
      ((htc i).intervalIntegrable 0 s) (fun u _ ↦ le_max_right _ _) (M:=3/250)
      (fun u hu' ↦ by
        have hu0:u∈Icc 0 t:=⟨hu'.1,hu'.2.trans hs.2⟩
        have hd:=training_target_distance (by norm_num : (1:ℝ)≤12) (by norm_num : (0:ℝ)≤1/50000)
          (refX R u) (refW R u)
          (fun k ↦ ref_activity_unit R hstart ⟨hu'.1,(hsub hu0).2.trans hH⟩ k)
          (hstop u hu0) i
        have hc:normalizedTarget 12 (1/10000000) (fun _:Fin 3 ↦ teachingInput) i+
            12*(1/50000)*1≤3/250:=by norm_num [normalizedTarget,pool,teachingInput]
        linarith [(abs_le.mp hd).2])
    rw [abs_of_nonneg hb.1]
    simpa only [max_eq_right (by norm_num : (0:ℝ)≤3/250)] using hb.2
  intro s hs i
  refine ⟨hxc s hs i,?_⟩
  rw [ref_trace R hstart i ⟨hs.1,(hsub hs).2.trans hH⟩]
  have hh:=expConv_bounds (by norm_num : (0:ℝ)<1000000) hs.1 (le_rfl : (0:ℝ)≤0)
    (((continuous_apply i).comp (refX_continuous R)).intervalIntegrable 0 s)
    (fun u _ ↦ ref_activity_nonnegative R u i)
    (fun u hu' ↦ (le_abs_self _).trans (hxc u ⟨hu'.1,hu'.2.trans hs.2⟩ i))
  simp only [Function.comp_def] at hh
  rw [abs_of_nonneg hh.1]
  simpa only [max_eq_right (by norm_num : (0:ℝ)≤3/250)] using hh.2

theorem stopped_b_bank {t:ℝ} (ht:t∈Icc 0 1)
    (hstop:∀ s∈Icc 0 t,∀ i j,|refW R s i j|≤1/50000) (i j:Fin 3):
    |refW R t i j|≤8/10000000:=by
  have bs:=stopped_b_training R hstart hH hu ht hstop
  have hx:=refX_continuous R
  have hr:=refR_continuous R
  have hw:=refW_continuous R
  have hc:Continuous (fun s ↦ trainingBracket (refX R s) (refR R s) (refW R s) i j):=by
    unfold trainingBracket;fun_prop
  rw [ref_training_relation R hstart hH hu i j ht,abs_mul,abs_of_pos teachingGain_positive]
  have hi:|∫ s in 0..t,trainingBracket (refX R s) (refR R s) (refW R s) i j|≤t*(931/1000000):=by
    apply (intervalIntegral.abs_integral_le_integral_abs ht.1).trans
    calc
      _ ≤ ∫ _s in 0..t,(931/1000000:ℝ):=
        intervalIntegral.integral_mono_on ht.1 (hc.abs.intervalIntegrable _ _) intervalIntegrable_const
          (fun s hs ↦ training_bracket_b_bound _ _ _ (fun k ↦ (bs s hs k).1)
            (fun k ↦ (bs s hs k).2) (hstop s hs) i j)
      _ = _:=by simp; ring
  have hm:=mul_le_mul_of_nonneg_left hi teachingGain_positive.le
  nlinarith [ht.2,teachingGain_upper,teachingGain_positive]

/-- The higher-floor comparison also acquires its own bank from zero;
the bound is derived with the entire prediction and binding writer. -/
theorem b_training_bank:
    (∀ t∈Icc (0:ℝ) 1,∀ i j,|refW R t i j|<1/50000) ∧
    (∀ t∈Icc (0:ℝ) 1,∀ i j,|refW R t i j|≤8/10000000):=by
  let x:ℝ→(Fin 3×Fin 3→ℝ):=fun t p ↦ refW R t p.1 p.2
  have hx:Continuous x:=by
    apply continuous_pi
    intro p
    exact (continuous_apply p.2).comp ((continuous_apply p.1).comp (refW_continuous R))
  have hz:x 0=0:=by
    ext p
    change refState R 0 (.inl (p.1,p.2))=0
    rw [ref_zero R hstart]
    rfl
  have hc:=coordinate_cap_close (T:=1) (δ:=8/10000000) (by norm_num) (by norm_num)
    (fun _:Fin 3×Fin 3 ↦ 1/50000) (fun _ ↦ 0) (fun _ ↦ by norm_num) (fun _ ↦ le_rfl)
    (fun _ ↦ by norm_num) x (fun _ ↦ 0) hx hz (fun _ _ _ ↦ by simp)
    (fun t ht hs p ↦ by
      simpa only [Pi.zero_apply,sub_zero] using stopped_b_bank R hstart hH hu ht
        (fun s hs' i j ↦ hs s hs' (i,j)) p.1 p.2)
  exact ⟨fun t ht i j ↦ hc.1 t ht (i,j),fun t ht i j ↦ by
    simpa only [Pi.zero_apply,sub_zero] using hc.2 t ht (i,j)⟩

end
end MindFormal.A640SharedReports.Source
