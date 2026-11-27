import MindFormal.Example.ReceptionExtension.Remainder
import MindFormal.Example.ReceptionExtension.Bounds
import MindFormal.Example.ReceptionExtension.OldField

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.ReceptionExtension
noncomputable section
open Set MeasureTheory
open scoped NNReal
attribute [local instance] Classical.propDecidable

theorem initial_integrable (γ ε h : ℝ) :
    IntervalIntegrable (fun t ↦ assembledDrift (mind γ ε h).drift
      (calendar h t) firstFocus start.val) volume 0 (2*h) := by
  have he : (fun t ↦ assembledDrift (mind γ ε h).drift
      (calendar h t) firstFocus start.val)=(fun t ↦ if t<h then
        assembledDrift (mind γ ε h).drift inputBefore firstFocus start.val else
        assembledDrift (mind γ ε h).drift inputAfter firstFocus start.val) := by
    funext t
    unfold calendar
    split_ifs <;> rfl
  rw [he]
  constructor <;> exact Integrable.piecewise
    (measurableSet_lt measurable_id measurable_const)
    (integrable_const _).integrableOn (integrable_const _).integrableOn

def prediction (extended : Bool) (ε h : ℝ) : MindState (Fin 2) 2 Unit Unit :=
  start.val+h •
    assembledDrift (mind (strength extended) ε h).drift inputBefore firstFocus start.val+
    h • assembledDrift (mind (strength extended) ε h).drift inputAfter firstFocus start.val

theorem prediction_contrast (extended : Bool) (ε h : ℝ) :
    contrast (prediction extended ε h)=
      if extended then marginExtended*h else -marginBase*h := by
  have he : contrast (prediction extended ε h)=contrast start.val+
      h*contrast (assembledDrift (mind (strength extended) ε h).drift
        inputBefore firstFocus start.val)+
      h*contrast (assembledDrift (mind (strength extended) ε h).drift
        inputAfter firstFocus start.val) := by
    dsimp [prediction,contrast,score,mindActivity,mindValue]
    ring
  rw [he]
  have hz : contrast start.val=0 := by norm_num [contrast,score,mindActivity,mindValue,start,data]
  have hb : assembledDrift (mind 20 ε h).drift inputBefore firstFocus start.val=
      assembledDrift (mind 0 ε h).drift inputBefore firstFocus start.val :=
    drift_old 20 ε h inputBefore firstFocus start.val (by intro i; norm_num [inputBefore])
  cases extended <;> simp only [strength,Bool.false_eq_true,ite_false,ite_true,hb,hz,
    (initial_slopes ε h).1,(initial_slopes ε h).2.1,(initial_slopes ε h).2.2,
    marginBase,marginExtended] <;> ring

/-- RV1.7's reference remains strictly inside half the verified ball,
with all twelve coordinates and both unequal-rate writers evolving. -/
theorem reference_half (extended : Bool) (ε h r : ℝ) (hε : 0<ε) (hh : 0<h)
    (hr : 0<r) (hr24 : r<1/24) (hsmall : h<r/(4*commonB)) :
    let R := reference (strength extended) ε h (strength_nonnegative extended) hε hh
    ∀ t, ‖R.path t-start.val‖ ≤ commonB*(t:ℝ) ∧ ‖R.path t-start.val‖<r/2 := by
  have hb : 0<commonB := lt_of_lt_of_le (by norm_num) common_bounds.2.1
  have hh' := (lt_div_iff₀ (show 0<4*commonB by positivity)).mp hsmall
  have hd := reference_displacement
    (reference (strength extended) ε h (strength_nonnegative extended) hε hh)
    hr hb.le (by change commonB*(2*h)<r; nlinarith)
    (fun t s hp hs ↦ complete_field_bound extended ε h t hr24.le s hp hs)
  intro R t
  have ht := mul_le_mul_of_nonneg_left t.property.2 hb.le
  exact ⟨hd t,by
    have hd' := hd t
    change ‖R.path t-start.val‖≤commonB*(t:ℝ) at hd'
    change commonB*(t:ℝ)≤commonB*(2*h) at ht
    nlinarith⟩

/-- The source's complete second-order Taylor error is derived from
the integrated full vector field, with constant 2 L b h². -/
theorem reference_taylor (extended : Bool) (ε h r : ℝ) (hε : 0<ε) (hh : 0<h)
    (hr : 0<r) (hr24 : r<1/24) (hsmall : h<r/(4*commonB)) :
    let R := reference (strength extended) ε h (strength_nonnegative extended) hε hh
    ‖R.path ⟨2*h,(mul_pos (by norm_num) hh).le,le_rfl⟩-prediction extended ε h‖ ≤
      2*commonL*commonB*h^2 := by
  let R := reference (strength extended) ε h (strength_nonnegative extended) hε hh
  have hb : 0<commonB := lt_of_lt_of_le (by norm_num) common_bounds.2.1
  have hh' := (lt_div_iff₀ (show 0<4*commonB by positivity)).mp hsmall
  have he := reference_remainder R hr hb.le commonL.coe_nonneg
    (by change commonB*(2*h)<r; nlinarith)
    (fun t s hp hs ↦ complete_field_bound extended ε h t hr24.le s hp hs)
    (fun t s hp hs ↦ complete_field_lipschitz extended ε h t hr24.le s start.val
      hp start.property hs (by simp [hr.le]))
    (initial_integrable (strength extended) ε h) ⟨2*h,(mul_pos (by norm_num) hh).le,le_rfl⟩
  change ‖R.path _-start.val-(∫ s in (0:ℝ)..2*h,
    assembledDrift (mind (strength extended) ε h).drift
      (calendar h s) firstFocus start.val)‖ ≤ _ at he
  rw [calendar_initial_integral _ _ _ hh] at he
  have hid :
      R.path ⟨2*h,(mul_pos (by norm_num) hh).le,le_rfl⟩-
      prediction extended ε h=
      R.path ⟨2*h,(mul_pos (by norm_num) hh).le,le_rfl⟩-start.val-
      (h • assembledDrift (mind (strength extended) ε h).drift inputBefore firstFocus start.val+
        h • assembledDrift (mind (strength extended) ε h).drift
          inputAfter firstFocus start.val) := by
    unfold prediction
    abel
  change ‖R.path ⟨2*h,(mul_pos (by norm_num) hh).le,le_rfl⟩-
    prediction extended ε h‖≤2*commonL*commonB*h^2
  rw [hid]
  convert he using 1
  ring

/-- RV1.7: qualification survives and the two complete reference
scores have the opposite strict gaps at the next native release. -/
theorem reference_margins (extended : Bool) (ε h r : ℝ) (hε : 0<ε) (hh : 0<h)
    (hr : 0<r) (hr24 : r<1/24) (hsmall : h<r/(4*commonB))
    (hgap : h < margin/(24*commonL*commonB)) :
    let R := reference (strength extended) ε h (strength_nonnegative extended) hε hh
    let t : HorizonTime (2*h) := ⟨2*h,(mul_pos (by norm_num) hh).le,le_rfl⟩
    (∀ i, 1/2<score (R.path t) i) ∧
      (if extended then margin*h/2<contrast (R.path t)
        else contrast (R.path t)< -margin*h/2) := by
  intro R t
  have ht := reference_taylor extended ε h r hε hh hr hr24 hsmall
  have hd := (reference_half extended ε h r hε hh hr hr24 hsmall t).2
  have hp := prediction_contrast extended ε h
  have hc := abs_le.mp ((contrast_error (R.path t) (prediction extended ε h)).trans
    (mul_le_mul_of_nonneg_left ht (by norm_num)))
  have hL : 0<(commonL:ℝ) := lt_of_lt_of_le (by norm_num) common_bounds.1
  have hB : 0<commonB := lt_of_lt_of_le (by norm_num) common_bounds.2.1
  have hh' := (lt_div_iff₀ (show 0<24*commonL*commonB by positivity)).mp hgap
  have hprod := mul_lt_mul_of_pos_right hh' hh
  constructor
  · intro i
    have hs := (abs_le.mp (score_error (R.path t) start.val i)).1
    have hz : score start.val i=3/4 := by
      norm_num [score,start,data,mindActivity,mindValue]
    rw [hz] at hs
    change ‖R.path t-start.val‖<r/2 at hd
    linarith
  · have hm0 : margin≤ marginBase := min_le_left _ _
    have hm1 : margin≤ marginExtended := min_le_right _ _
    have h0 := mul_le_mul_of_nonneg_right hm0 hh.le
    have h1 := mul_le_mul_of_nonneg_right hm1 hh.le
    cases extended <;> simp only [Bool.false_eq_true,ite_false,ite_true] at hp ⊢ <;>
      rw [hp] at hc <;> nlinarith [hc.1,hc.2]

end
end MindFormal.ReceptionExtension
