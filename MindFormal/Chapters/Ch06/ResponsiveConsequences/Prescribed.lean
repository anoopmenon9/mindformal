import MindFormal.Run.FullReferenceEvent
import MindFormal.Chapters.Ch06.ResponsiveConsequences.NativeEvents
set_option linter.style.header false
set_option linter.style.whitespace false
namespace MindFormal.ResponsiveConsequences
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators
variable {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]

/-- The counterfactual used before the next event is the existing physical
response to the completed record prefix. All I–III/D4 terms and the original
additive innovation are retained. Local coefficient tests and strict inclusion
prove its enclosure; no actual path estimate is an input. -/
theorem prescribed_bound (H : ℝ≥0) (D : PhysicalCouplingData (H : ℝ) N n T Λ)
    (h : ClockHistories N) (R : LearningReference D.data H)
    (d0 b L Δ r : ℝ) (hd0 : 0 ≤ d0) (hb : 0 ≤ b) (hL : 0 ≤ L) (hΔ : 0 ≤ Δ)
    (start : ‖D.start.val-R.start.val‖ ≤ d0)
    (driver : ∀ t, ‖D.driver t‖ ≤ b)
    (m : ℝ → ℝ) (hm : IntervalIntegrable m volume 0 H)
    (budget : ∀ t : HorizonTime (H : ℝ), (∫ z in (0:ℝ)..(t : ℝ), m z) ≤ Δ)
    (coeff : ∀ t : HorizonTime (H : ℝ), ∀ s, PhysicalMindState s → ‖s-R.path t‖ ≤ r →
      ‖assembledDrift D.data (D.world.input (h false).val t)
        (historyPulse (D.pause true) (h true).val t) s-
        learningForcing D.data H.coe_nonneg R.input R.mode R.path t‖ ≤
          L*‖s-R.path t‖+m t)
    (close : 2*(d0+b+Δ)*Real.exp (2*L*H) < r) :
    ∀ t, ‖D.response h t-R.path t‖ ≤ 2*(d0+b+Δ)*Real.exp (2*L*H) ∧
      ‖D.response h t-R.path t‖ < r := by
  let f := fun z ↦ assembledDrift D.data (D.world.input (h false).val z)
    (historyPulse (D.pause true) (h true).val z) ((D.response h).IccExtend H.coe_nonneg z)
  let g := learningForcing D.data H.coe_nonneg R.input R.mode R.path
  obtain ⟨hx0,hphys,hf,hxeq⟩ := physical_response_spec D h
  have hz : ‖D.response h ⟨0,le_rfl,H.coe_nonneg⟩-R.path ⟨0,le_rfl,H.coe_nonneg⟩‖ < r := by
    rw [hx0,learningReference_initial]
    have he : 1 ≤ Real.exp (2*L*H) := Real.one_le_exp (by positivity)
    have hh := mul_le_mul_of_nonneg_left he (show 0 ≤ 2*(d0+b+Δ) by positivity)
    exact start.trans_lt (by nlinarith)
  exact reflectedForcing_corridor_closed H.coe_nonneg mindFloor f g hf R.integrable
    D.start.val R.start.val D.driver 0 (D.response h) R.path hxeq R.equation
    hd0 hb hL hΔ start (fun _ _ t _ ↦ by
      change ‖D.driver t-(0 : MindState (Fin N) n T Λ)‖ ≤ b
      simpa using driver t)
    m hm budget (fun t ht ↦ by
      dsimp only [f,g]
      rw [show (D.response h).IccExtend H.coe_nonneg t = D.response h t from
        Set.IccExtend_val H.coe_nonneg (D.response h) t]
      exact coeff t _ (hphys t) ht) hz close

set_option maxHeartbeats 1200000 in
-- Full finite-coordinate dynamics require this elaboration budget.
-- The full physical-read comparison unfolds both native read maps.
/-- Protected transverse selection on a verified prefix response. Reference
qualification and rival/score gaps are tested on complete physical reads.
The state and read errors, actual qualification and actual winner are derived. -/
theorem protected_transverse (H : ℝ≥0)
    (D : PhysicalCouplingData (H : ℝ) N n T Λ) (h : ClockHistories N)
    (R : LearningReference D.data H)
    (d0 b L Δ r : ℝ) (hd0 : 0 ≤ d0) (hb : 0 ≤ b) (hL : 0 ≤ L) (hΔ : 0 ≤ Δ)
    (start : ‖D.start.val-R.start.val‖ ≤ d0) (driver : ∀ t, ‖D.driver t‖ ≤ b)
    (mismatch : ℝ → ℝ) (hmismatch : IntervalIntegrable mismatch volume 0 H)
    (budget : ∀ t : HorizonTime (H : ℝ), (∫ z in (0:ℝ)..(t : ℝ), mismatch z) ≤ Δ)
    (coeff : ∀ t : HorizonTime (H : ℝ), ∀ s, PhysicalMindState s → ‖s-R.path t‖ ≤ r →
      ‖assembledDrift D.data (D.world.input (h false).val t)
        (historyPulse (D.pause true) (h true).val t) s-
        learningForcing D.data H.coe_nonneg R.input R.mode R.path t‖ ≤
          L*‖s-R.path t‖+mismatch t)
    (close : 2*(d0+b+Δ)*Real.exp (2*L*H) < r)
    (c : Bool) (k : ℕ) (w : Fin N) (τ slope Lguard Lscore : ℝ)
    (hslope : 0 < slope) (hguard : 0 ≤ Lguard) (hscore : 0 ≤ Lscore)
    (guardLip : ∀ t : HorizonTime (H : ℝ), ∀ s : PhysicalState N n T Λ,
      ‖s.val-R.path t‖ ≤ r → ∀ i,
      |D.guard c s i-D.guard c ⟨R.path t,R.physical t⟩ i| ≤ Lguard*‖s.val-R.path t‖)
    (scoreLip : ∀ t : HorizonTime (H : ℝ), ∀ s : PhysicalState N n T Λ,
      ‖s.val-R.path t‖ ≤ r → ∀ i,
      |D.score c s i-D.score c ⟨R.path t,R.physical t⟩ i| ≤ Lscore*‖s.val-R.path t‖) :
    let err := 2*(d0+b+Δ)*Real.exp (2*L*H)
    let radius := 2*(Lguard*err)/slope
    let S := (D.observe (D.physicalPath h) c).search k
    let release := (D.observe (D.physicalPath h) c).release k
    (0 ≤ release → release ≤ τ-radius → τ+radius ≤ H →
    (∀ t ∈ Ico release τ, D.guard c (R.realPath t) w ≤ -slope*(τ-t)) →
    (∀ t ∈ Icc τ (τ+radius), slope*(t-τ) ≤ D.guard c (R.realPath t) w) →
    (∀ t ∈ Ico release (τ-radius), ∀ j, j ≠ w →
      D.guard c (R.realPath t) j+Lguard*err < 0) →
    (∀ t ∈ Icc (τ-radius) (τ+radius), ∀ j, j ≠ w →
      0 ≤ D.guard c (R.realPath t) j+Lguard*err →
      Lguard*err ≤ D.guard c (R.realPath t) w ∧
      D.score c (R.realPath t) j+Lscore*err < D.score c (R.realPath t) w-Lscore*err) →
    ∃ t ∈ Icc (τ-radius) (τ+radius), S.event=some (t,w) ∧ |t-τ| ≤ radius) := by
  intro err radius S release hrelease hfit hH before after earlier dominance
  have bounds := prescribed_bound H D h R d0 b L Δ r hd0 hb hL hΔ start driver
    mismatch hmismatch budget coeff close
  have error (t : ℝ) (ht : t ∈ Icc release H) (j : Fin N) :
      |D.guard c ((D.physicalPath h).IccExtend H.coe_nonneg t) j-
        D.guard c (R.realPath t) j| ≤ Lguard*err ∧
      |D.score c ((D.physicalPath h).IccExtend H.coe_nonneg t) j-
        D.score c (R.realPath t) j| ≤ Lscore*err := by
    let tH : HorizonTime (H : ℝ) := ⟨t,hrelease.trans ht.1,ht.2⟩
    have he := bounds tH
    rw [show (D.physicalPath h).IccExtend H.coe_nonneg t = D.physicalPath h tH from
      Set.IccExtend_val H.coe_nonneg (D.physicalPath h) tH]
    have hr : R.realPath t = ⟨R.path tH,R.physical tH⟩ := by
      apply Subtype.ext
      exact Set.IccExtend_val H.coe_nonneg R.path tH
    rw [hr]
    exact ⟨(guardLip tH _ he.2.le j).trans (mul_le_mul_of_nonneg_left he.1 hguard),
      (scoreLip tH _ he.2.le j).trans (mul_le_mul_of_nonneg_left he.1 hscore)⟩
  have herr : 0 ≤ err := by dsimp [err]; positivity
  have hrad : 0 ≤ radius := div_nonneg (mul_nonneg (by norm_num) (mul_nonneg hguard herr))
    hslope.le
  apply transverse_native S w hslope (mul_nonneg hguard herr)
    ⟨by change release ≤ τ+radius; linarith,hH⟩ (fun t ht j ↦ (error t ht j).1) before after
      earlier
  intro t ht j hj hq
  have hrt : release ≤ t := hfit.trans ht.1
  have he := error t ⟨hrt,ht.2.trans hH⟩ j
  have hw := error t ⟨hrt,ht.2.trans hH⟩ w
  have hd := dominance t ht j hj (by linarith [(abs_le.mp he.1).2])
  exact ⟨by linarith [(abs_le.mp hw.1).1],by
    linarith [(abs_le.mp he.2).2,(abs_le.mp hw.2).1]⟩

set_option maxHeartbeats 1600000 in
-- Full finite-coordinate dynamics require this elaboration budget.
-- Unfolding the two complete native read maps uses the physical subtype.
/-- Complete physical read maps transfer a proved state enclosure. -/
theorem physical_read_errors (H : ℝ≥0)
    (D : PhysicalCouplingData (H : ℝ) N n T Λ) (h : ClockHistories N)
    (R : LearningReference D.data H) {r err Lg Ls : ℝ}
    (hg : 0 ≤ Lg) (hs : 0 ≤ Ls)
    (bounds : ∀ t, ‖D.response h t-R.path t‖ ≤ err ∧ ‖D.response h t-R.path t‖ < r)
    (guardLip : ∀ c (t : HorizonTime (H : ℝ)) (s : PhysicalState N n T Λ),
      ‖s.val-R.path t‖ ≤ r → ∀ i,
      |D.guard c s i-D.guard c ⟨R.path t,R.physical t⟩ i| ≤ Lg*‖s.val-R.path t‖)
    (scoreLip : ∀ c (t : HorizonTime (H : ℝ)) (s : PhysicalState N n T Λ),
      ‖s.val-R.path t‖ ≤ r → ∀ i,
      |D.score c s i-D.score c ⟨R.path t,R.physical t⟩ i| ≤ Ls*‖s.val-R.path t‖) :
    ∀ c t, t ∈ Icc (0:ℝ) H → ∀ i,
      |D.guard c ((D.physicalPath h).IccExtend H.coe_nonneg t) i-D.guard c (R.realPath t) i| ≤
        Lg*err ∧
      |D.score c ((D.physicalPath h).IccExtend H.coe_nonneg t) i-D.score c (R.realPath t) i| ≤
        Ls*err := by
  intro c t ht i
  let tH : HorizonTime (H : ℝ) := ⟨t,ht⟩
  have hr : R.realPath t=⟨R.path tH,R.physical tH⟩ := by
    apply Subtype.ext
    exact Set.IccExtend_val H.coe_nonneg R.path tH
  rw [show (D.physicalPath h).IccExtend H.coe_nonneg t=D.physicalPath h tH from
    Set.IccExtend_val H.coe_nonneg (D.physicalPath h) tH,hr]
  exact ⟨(guardLip c tH _ (bounds tH).2.le i).trans
      (mul_le_mul_of_nonneg_left (bounds tH).1 hg),
    (scoreLip c tH _ (bounds tH).2.le i).trans
      (mul_le_mul_of_nonneg_left (bounds tH).1 hs)⟩

end
end MindFormal.ResponsiveConsequences
