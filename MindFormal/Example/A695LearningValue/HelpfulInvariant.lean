import MindFormal.Example.A695LearningValue.HelpfulFaces

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695LearningValue.Helpful
noncomputable section
open Set MeasureTheory
open scoped BigOperators NNReal
attribute [local instance] Classical.decEq Classical.propDecidable

def boundaryCode (eps : ℝ) (k : Fin 4) (i : Fin 2) (t : ℝ) : ℝ :=
  max (if k=0 then 3-10*x eps i t else
    if k=1 then 2-10*r eps i t else
    if k=2 then 7-w eps i 0 t else (w eps i 0 t-9)/2) 0

theorem boundaryCode_nonnegative (eps : ℝ) (k : Fin 4) (i : Fin 2) (t : ℝ) :
    0 ≤ boundaryCode eps k i t := le_max_right _ _

theorem boundaryCode_continuous (eps : ℝ) (k : Fin 4) (i : Fin 2) :
    Continuous (boundaryCode eps k i) := by
  fin_cases k
  · change Continuous (fun t ↦ max (3-10*x eps i t) 0)
    exact
      (continuous_const.sub (continuous_const.mul (x_continuous eps i))).max continuous_const
  · change Continuous (fun t ↦ max (2-10*r eps i t) 0)
    exact
      (continuous_const.sub (continuous_const.mul (r_continuous eps i))).max continuous_const
  · change Continuous (fun t ↦ max (7-w eps i 0 t) 0)
    exact
      (continuous_const.sub (w_continuous eps i 0)).max continuous_const
  · change Continuous (fun t ↦ max ((w eps i 0 t-9)/2) 0)
    exact
      (((w_continuous eps i 0).sub continuous_const).div_const 2).max continuous_const

theorem safe_of_boundaryCode (eps t : ℝ)
    (h : ∀ k i, boundaryCode eps k i t ≤ 1) : Safe eps t := by
  intro i
  have h0 := h 0 i
  have h1 := h 1 i
  have h2 := h 2 i
  have h3 := h 3 i
  norm_num [boundaryCode,max_le_iff] at h0 h1 h2 h3
  exact ⟨by linarith,by linarith,by linarith,by linarith⟩

theorem boundaryCode_strong (eps t : ℝ) (i : Fin 2)
    (h : 11 / 50 ≤ x eps i t ∧ 1 / 5 ≤ r eps i t ∧
      61 / 10 ≤ w eps i 0 t ∧ w eps i 0 t ≤ 10) (k : Fin 4) :
    boundaryCode eps k i t ≤ 9/10 := by
  fin_cases k <;> norm_num [boundaryCode,max_le_iff] <;>
    linarith [h.1,h.2.1,h.2.2.1,h.2.2.2]

/-- The first-contact argument closes every activity, trace and relation
face from the zero-link acquisition. No desired invariant is supplied. -/
theorem safe_global (eps : ℝ) {t : ℝ} (ht : 1 / 10 ≤ t) : Safe eps t := by
  have hH : 0 ≤ t-1/10 := by linarith
  let C : C(HorizonTime (t-1/10),(Fin 4 × Fin 2) → ℝ) :=
    ⟨fun s ki ↦ boundaryCode eps ki.1 ki.2 (1/10+s),by
      apply continuous_pi
      intro ki
      exact (boundaryCode_continuous eps ki.1 ki.2).comp
        (continuous_const.add continuous_subtype_val)⟩
  have heq (s : HorizonTime (t-1/10)) (ki : Fin 4 × Fin 2) :
      C s ki=boundaryCode eps ki.1 ki.2 (1/10+s) := rfl
  have hstart (i : Fin 2) : 11/50 ≤ x eps i (1/10) ∧ 1/5 ≤ r eps i (1/10) ∧
      61/10 ≤ w eps i 0 (1/10) ∧ w eps i 0 (1/10) ≤ 10 := by
    have hlow := early_lower eps i (by norm_num : (0:ℝ) ≤ 1/10) le_rfl
    exact ⟨by linarith,by linarith,
      lowerW_at_stop.le.trans (early_w_lower eps (by norm_num) le_rfl i 0),
      early_w_upper eps (by norm_num) le_rfl i 0⟩
  have hzero : ‖C ⟨0,le_rfl,hH⟩‖ < 1 := by
    have hh : ‖C ⟨0,le_rfl,hH⟩‖ ≤ (9/10:ℝ) := by
      apply (pi_norm_le_iff_of_nonneg (by norm_num)).mpr
      intro ki
      rw [Real.norm_eq_abs,heq]
      simp only [add_zero,abs_of_nonneg (boundaryCode_nonnegative _ _ _ _)]
      exact boundaryCode_strong eps _ ki.2 (hstart ki.2) ki.1
    linarith
  by_contra hbad
  have hex : ∃ s, 1 ≤ ‖C s‖ := by
    let e : HorizonTime (t-1/10) := ⟨t-1/10,hH,le_rfl⟩
    refine ⟨e,le_of_not_gt (fun hh ↦ hbad ?_)⟩
    apply safe_of_boundaryCode eps t
    intro k i
    have hc := (le_abs_self (C e (k,i))).trans
      ((norm_le_pi_norm (C e) (k,i)).trans hh.le)
    simpa only [heq,e,Subtype.coe_mk,show (1/10:ℝ)+(t-1/10)=t by ring] using hc
  obtain ⟨T,_,hTeq,hprefix⟩ := continuousPath_first_exit hH C hzero hex
  have hS : ∀ s ∈ Icc (1 / 10) ((1/10:ℝ)+(T:ℝ)), Safe eps s := by
    intro s hs
    let ss : HorizonTime (t-1/10) := ⟨s-1/10,by linarith [hs.1],by linarith [hs.2,T.property.2]⟩
    have hp := hprefix ss (by change s-1/10 ≤ (T:ℝ); linarith [hs.2])
    apply safe_of_boundaryCode eps s
    intro k i
    have hc := (le_abs_self (C ss (k,i))).trans
      ((norm_le_pi_norm (C ss) (k,i)).trans hp)
    simpa only [heq,ss,Subtype.coe_mk,show (1/10:ℝ)+(s-1/10)=s by ring] using hc
  have hstrict : ‖C T‖ < 1 := by
    have hh : ‖C T‖ ≤ (9/10:ℝ) := by
      apply (pi_norm_le_iff_of_nonneg (by norm_num)).mpr
      intro ki
      rw [Real.norm_eq_abs,heq,abs_of_nonneg (boundaryCode_nonnegative _ _ _ _)]
      exact boundaryCode_strong eps _ ki.2
        (strict_faces eps (by linarith [T.property.1]) hS ki.2) ki.1
    linarith
  exact (ne_of_lt hstrict) hTeq

theorem plateau_global (eps : ℝ) (i : Fin 2) {t : ℝ} (ht : 0 ≤ t) :
    actualPresence (R eps) i t = 10 := by
  by_cases h : t ≤ 1/10
  · exact early_plateau eps i ht h
  · exact plateau_of_safe eps (fun s hs ↦ safe_global eps hs.1) t ⟨ht,le_rfl⟩ i

theorem x_survives (eps : ℝ) (i : Fin 2) {t : ℝ} (ht : 0 ≤ t) :
    11/50 ≤ x eps i t := by
  by_cases h : t ≤ 1/10
  · linarith [(early_lower eps i ht h).1]
  · exact (strict_faces eps (le_of_not_ge h) (fun s hs ↦ safe_global eps hs.1) i).1

theorem w_acquired (eps : ℝ) (i j : Fin 2) {t : ℝ} (ht : 1 / 10 ≤ t) :
    61/10 ≤ w eps i j t ∧ w eps i j t ≤ 10 := by
  rw [columns_equal eps (by linarith) (fun s hs k ↦ plateau_global eps k hs.1) i j 0]
  exact (strict_faces eps ht (fun s hs ↦ safe_global eps hs.1) i).2.2

end
end MindFormal.A695LearningValue.Helpful
