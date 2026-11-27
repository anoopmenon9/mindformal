import MindFormal.Example.ReceptionExtension.NativeInterior

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.ReceptionExtension
noncomputable section
open Set MeasureTheory
open scoped NNReal
attribute [local instance] Classical.propDecidable

theorem qualifying_guard (γ ε h : ℝ) (s : PhysicalState 2 2 Unit Unit)
    (c : Bool) (i : Fin 2) (hq : 1/2 ≤ score s.val i) :
    0 ≤ (mind γ ε h).reads.guards c s i := by
  have hs := scores γ ε h s c i
  change (mind γ ε h).reads.scores c s i=score s.val i at hs
  cases c with
  | false =>
    change 0 ≤ (if true then (mind γ ε h).reads.scores false s i-(1/2:ℚ) else -1)
    norm_num only [ite_true,Rat.cast_div,Rat.cast_ofNat]
    rw [hs]
    exact sub_nonneg.mpr hq
  | true =>
    change 0 ≤ (if true then min (mindActivity s.val i-(0:ℚ))
      ((mind γ ε h).reads.scores true s i-(1/2:ℚ)) else -1)
    norm_num only [ite_true,Rat.cast_zero,sub_zero,Rat.cast_div,Rat.cast_ofNat]
    rw [hs]
    exact le_min (s.property.1 i) (sub_nonneg.mpr hq)

def winner (extended : Bool) : Fin 2 := if extended then 1 else 0

/-- At the second native release a strictly larger qualifying score
determines the actual next event, including its exact endpoint time. -/
theorem next_event (D : PhysicalGlobalData 2 2 Unit Unit) (γ ε h : ℝ)
    (hh : 0< h) (hs : D.start=start) (hr : D.reads=(mind γ ε h).reads)
    (hp : D.pause=fun _ ↦ 2*h) (c : Bool) (i : Fin 2)
    (qual : 1/2≤ score (D.state (2*h)) i)
    (best : ∀ j, j≠i → score (D.state (2*h)) j< score (D.state (2*h)) i) :
    ((D.native (2*h) c).search 1).event=some (2*h,i) := by
  have hi := initial_event D γ ε h (2*h) (by positivity) hs hr c
  have hr1 : (D.native (2*h) c).release 1=2*h := by
    simpa [hp] using (D.native (2*h) c).next_release 0 0 0 hi
  have hscores (j) : D.reads.scores c (D.realPath (2*h)) j=score (D.state (2*h)) j := by
    rw [hr,scores]
    rfl
  have hguard : 0≤ D.reads.guards c (D.realPath (2*h)) i := by
    rw [hr]
    exact qualifying_guard γ ε h (D.realPath (2*h)) c i qual
  have hn := (native_release_iff ((D.native (2*h) c).search 1)
    (by rw [hr1]) i).mpr ⟨by simpa only [hr1] using hguard,?_,?_⟩
  · simpa only [hr1] using hn
  · intro j _
    rw [hr1,hscores,hscores]
    by_cases hj : j=i
    · rw [hj]
    · exact (best j hj).le
  · intro j _ heq
    rw [hr1,hscores,hscores] at heq
    by_cases hj : j=i
    · exact hj.ge
    · exact False.elim ((ne_of_lt (best j hj)) heq)

/-- The full finite score margins on the actual reflected run, with all
ten innovations charged and every native endpoint retained. -/
theorem actual_outcome (D : PhysicalGlobalData 2 2 Unit Unit)
    (extended : Bool) (ε h r e : ℝ) (hε : 0< ε) (hh : 0< h)
    (hr : 0< r) (hr24 : r< 1/24) (he : 0≤ e)
    (hsmall : h< r/(4*commonB)) (hgap : h < margin/(24*commonL*commonB))
    (hclose : e*Real.exp (2*commonL*h)< r/4)
    (hnoise : e*Real.exp (2*commonL*h) < margin*h/24)
    (hs : D.start=start) (hrd : D.reads=(mind (strength extended) ε h).reads)
    (hp : D.pause=fun _ ↦ 2*h) (hw : D.read=fun t hist ↦ returnedInput h t hist)
    (hdata : D.data=(mind (strength extended) ε h).drift)
    (hd : ∀ t : ℝ≥0, (t:ℝ)≤ 2*h → ‖D.driver t‖≤ e) :
    let R := reference (strength extended) ε h (strength_nonnegative extended) hε hh
    (∀ t : HorizonTime (2*h), ‖D.state t-R.path t‖≤ e*Real.exp (2*commonL*h)) ∧
    (∀ i, 1/2< score (D.state (2*h)) i) ∧
    (if extended then margin*h/4< contrast (D.state (2*h))
      else contrast (D.state (2*h))< -margin*h/4) ∧
    (∀ c, ((D.native (2*h) c).search 1).event=some (2*h,winner extended)) := by
  intro R
  let t : HorizonTime (2*h) := ⟨2*h,(mul_pos (by norm_num) hh).le,le_rfl⟩
  have hbound := native_tube D extended ε h r e hε hh hr hr24 he hsmall
    hclose hs hrd hp hw hdata hd
  have hrf := reference_margins extended ε h r hε hh hr hr24 hsmall hgap
  have hy := (reference_half extended ε h r hε hh hr hr24 hsmall t).2
  have hscore (i) : 1/2< score (D.state (2*h)) i := by
    have hb := norm_add_le (D.state (2*h)-R.path t) (R.path t-start.val)
    rw [sub_add_sub_cancel] at hb
    have hnorm := (hbound t).1
    change ‖D.state (2*h)-R.path t‖≤ e*Real.exp (2*commonL*h) at hnorm
    change ‖R.path t-start.val‖< r/2 at hy
    have hsc := (abs_le.mp (score_error (D.state (2*h)) start.val i)).1
    have hz : score start.val i=3/4 := by norm_num [score,mindActivity,mindValue,start,data]
    rw [hz] at hsc
    linarith
  have hcontrast : if extended then margin*h/4< contrast (D.state (2*h))
      else contrast (D.state (2*h))< -margin*h/4 := by
    have hc := abs_le.mp ((contrast_error (D.state (2*h)) (R.path t)).trans
      (mul_le_mul_of_nonneg_left (hbound t).1 (by norm_num)))
    have hc' := hrf.2
    change (if extended then margin*h/2< contrast (R.path t)
      else contrast (R.path t)< -margin*h/2) at hc'
    cases extended <;> simp only [Bool.false_eq_true,ite_false,ite_true] at hc' ⊢ <;>
      linarith [hc.1,hc.2]
  refine ⟨fun t ↦ (hbound t).1,hscore,hcontrast,?_⟩
  intro c
  apply next_event D (strength extended) ε h hh hs hrd hp c (winner extended)
    (hscore _).le
  intro j hj
  have hm : 0 < margin*h/4 := by
    have hmarg := margin_positive
    positivity
  cases extended with
  | false =>
    have hj1 : j=1 := by fin_cases j <;> simp_all [winner]
    subst j
    change score (D.state (2*h)) 1<score (D.state (2*h)) 0
    change contrast (D.state (2*h))< -margin*h/4 at hcontrast
    unfold contrast at hcontrast
    linarith
  | true =>
    have hj0 : j=0 := by fin_cases j <;> simp_all [winner]
    subst j
    change score (D.state (2*h)) 0<score (D.state (2*h)) 1
    change margin*h/4<contrast (D.state (2*h)) at hcontrast
    unfold contrast at hcontrast
    linarith

end
end MindFormal.ReceptionExtension
