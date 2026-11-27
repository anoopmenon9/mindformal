import MindFormal.Chapters.Ch10.L82.NGPrefix

set_option linter.style.header false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

/-! Finite acquisition of the tested inhibitory link on a complete
moving reference. The entering lexical and predictor links are explicit
initial experience. The tested word link itself starts at zero. -/
namespace MindFormal.Logic.L82.NG1
noncomputable section
open Set MeasureTheory
open scoped NNReal Topology BigOperators

abbrev omissionReference (ε : ℝ) (hε : 0 < ε) (duration : ℝ) :=
  coupledReference ε hε 0 1 duration

theorem reference_start_fields (ε : ℝ) (hε : 0 < ε) (duration : ℝ) :
    let P := omissionReference ε hε duration
    P.p 0 negativeWord=1/4 ∧ P.x 0 thought=1/4 ∧
      otherPrediction (P.state 0) thought negativeWord=3 ∧
        P.W 0 thought negativeWord=0 := by
  dsimp only
  simp only [PhysicalGlobalData.p,PhysicalGlobalData.r,PhysicalGlobalData.x,
    PhysicalGlobalData.W,physicalGlobal_state_zero]
  change (1/4:ℝ)=1/4 ∧ startActivity thought=1/4 ∧
    otherPrediction start.val thought negativeWord=3 ∧
      mindRelation start.val thought negativeWord=0
  exact ⟨rfl,by norm_num [startActivity,thought,checkPort],
    other_prediction_at_start,tested_link_zero⟩

theorem reference_other_continuous (ε : ℝ) (hε : 0 < ε) (duration : ℝ) :
    Continuous (fun t ↦ otherPrediction
      ((omissionReference ε hε duration).state t) thought negativeWord) := by
  unfold otherPrediction mindRelation mindActivity
  fun_prop

/-- The interval is obtained from continuity of the constructed full
solution, rather than an assumed persistent overprediction condition. -/
theorem exists_omission_interval (ε : ℝ) (hε : 0 < ε) (duration : ℝ) :
    ∃ H : ℝ, 0 < H ∧ H < 1/5 ∧ ∀ t ∈ Icc 0 H,
      let P := omissionReference ε hε duration
      1/8 < P.p t negativeWord ∧ P.x t thought < 1/2 ∧
        2 < otherPrediction (P.state t) thought negativeWord := by
  let P := omissionReference ε hε duration
  have hc : Continuous (fun t ↦ P.p t negativeWord) := by
    change Continuous (fun t ↦ mindTrace (P.state t) negativeWord ())
    unfold mindTrace
    fun_prop
  have hx : Continuous (fun t ↦ P.x t thought) := by
    unfold PhysicalGlobalData.x mindActivity
    fun_prop
  have h0 := reference_start_fields ε hε duration
  have hec : ∀ᶠ t in nhds 0, (1/8:ℝ)<P.p t negativeWord :=
    continuousAt_const.eventually_lt hc.continuousAt (by rw [h0.1]; norm_num)
  have hex : ∀ᶠ t in nhds 0, P.x t thought<(1/2:ℝ) :=
    hx.continuousAt.eventually_lt continuousAt_const (by rw [h0.2.1]; norm_num)
  have hep : ∀ᶠ t in nhds 0, (2:ℝ)<otherPrediction (P.state t) thought negativeWord :=
    continuousAt_const.eventually_lt
      (reference_other_continuous ε hε duration).continuousAt (by rw [h0.2.2.1]; norm_num)
  obtain ⟨δ,hδ,he⟩ := Metric.mem_nhds_iff.mp (hec.and (hex.and hep))
  let H : ℝ := min (δ/2) (1/10)
  have hH : 0 < H := lt_min (by positivity) (by norm_num)
  refine ⟨H,hH,by dsimp [H]; linarith [min_le_right (δ/2) (1/10:ℝ)],?_⟩
  intro t ht
  apply he
  rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_nonneg ht.1]
  exact ht.2.trans_lt (by dsimp [H]; linarith [min_le_left (δ/2) (1/10:ℝ)])

theorem reference_gain_positive (ε : ℝ) (hε : 0 < ε) (duration t : ℝ) :
    0 < (omissionReference ε hε duration).gain t := by
  apply currentGain_pos (admission ε hε)

theorem reference_forcing_negative (ε : ℝ) (hε : 0 < ε) (duration t : ℝ)
    (ht : t ∈ Ico 0 (1/5:ℝ))
    (hC : 1/8 < (omissionReference ε hε duration).p t negativeWord)
    (hx : (omissionReference ε hε duration).x t thought < 1/2)
    (hp : 2 < otherPrediction
      ((omissionReference ε hε duration).state t) thought negativeWord) :
    nativeWriterForcing (omissionReference ε hε duration) thought negativeWord t < 0 := by
  let P := omissionReference ε hε duration
  have he : P.data.drive (P.input t thought) (P.pulse t thought)
      (mindValue (P.state t) thought)=0 := by
    rw [reference_no_thought_input ε hε duration t ht,
      reference_no_thought_focus ε hε duration t ht]
    exact PageFamily.drive_zero_input ε 0 _ |>.trans (mul_zero ε)
  change P.gain t*P.p t negativeWord*
    ((1-(1/2:ℝ))*(P.data.drive (P.input t thought) (P.pulse t thought)
      (mindValue (P.state t) thought)-otherPrediction (P.state t) thought negativeWord)+
        (1/2:ℝ)*P.x t thought)<0
  rw [he]
  apply mul_neg_of_pos_of_neg
  · exact mul_pos (reference_gain_positive ε hε duration t) (by linarith)
  · nlinarith

theorem reference_loss_nonnegative (ε : ℝ) (hε : 0 < ε) (duration t : ℝ) :
    0 ≤ nativeWriterLoss (omissionReference ε hε duration) thought negativeWord t := by
  let P := omissionReference ε hε duration
  change 0 ≤ P.gain t*((1-(1/2:ℝ))*P.p t negativeWord*P.x t negativeWord+
    (1/2:ℝ)*P.x t thought)
  have hp : 0 ≤ P.p t negativeWord := (P.realPath t).property.2 negativeWord ()
  have hi : 0 ≤ P.x t thought := (P.realPath t).property.1 thought
  have hj : 0 ≤ P.x t negativeWord := (P.realPath t).property.1 negativeWord
  have hg := (reference_gain_positive ε hε duration t).le
  positivity

/-- The complete stable kernel is positive even while both writers,
gain, values, presences and all competing relations continue moving. -/
theorem negative_reference_link (ε : ℝ) (hε : 0 < ε) (duration H : ℝ)
    (hH : H<1/5)
    (hfields : ∀ s ∈ Icc 0 H,
      let P := omissionReference ε hε duration
      1/8<P.p s negativeWord ∧ P.x s thought<1/2 ∧
        2<otherPrediction (P.state s) thought negativeWord)
    (t : ℝ) (ht : t ∈ Ioc 0 H) :
    (omissionReference ε hε duration).W t thought negativeWord<0 := by
  let P := omissionReference ε hε duration
  let K := nativeWriterLoss P thought negativeWord
  let F := nativeWriterForcing P thought negativeWord
  have hK : IntervalIntegrable K volume 0 t := nativeWriterLoss_integrable P _ _ ht.1.le
  have hF : IntervalIntegrable F volume 0 t := nativeWriterForcing_integrable P _ _ ht.1.le
  have hprod : IntervalIntegrable (fun s ↦ doseKernel K t s*F s) volume 0 t :=
    hF.continuousOn_mul (doseKernel_continuousOn hK)
  have hpos : 0<∫ s in (0:ℝ)..t,-(doseKernel K t s*F s) := by
    apply intervalIntegral.intervalIntegral_pos_of_pos_on hprod.neg _ ht.1
    intro s hs
    have hsf := hfields s ⟨hs.1.le,hs.2.le.trans ht.2⟩
    have hfn := reference_forcing_negative ε hε duration s
      ⟨hs.1.le,(hs.2.le.trans ht.2).trans_lt hH⟩ hsf.1 hsf.2.1 hsf.2.2
    exact neg_pos.mpr (mul_neg_of_pos_of_neg (doseKernel_pos K t s) hfn)
  have hw := nativeWriter_kernel P thought negativeWord ht.1.le
  have hz : P.W 0 thought negativeWord=0 := (reference_start_fields ε hε duration).2.2.2
  have hdriver (s : ℝ) : P.driver s.toNNReal (.inl (thought,negativeWord))=0 := rfl
  simp only [hdriver,mul_zero,intervalIntegral.integral_zero,sub_self,add_zero,hz,
    zero_add] at hw
  rw [intervalIntegral.integral_neg] at hpos
  rw [hw]
  linarith

/-- A nonempty finite inhibitory-acquisition interval is constructed.
This is reference acquisition, not an actual-noise sign assertion or an
infinite retention claim. The stochastic transfer needs its own budget. -/
theorem exists_negative_reference_link (ε : ℝ) (hε : 0 < ε) (duration : ℝ) :
    ∃ H : ℝ,0<H ∧ H<1/5 ∧ ∀ t ∈ Ioc 0 H,
      (omissionReference ε hε duration).W t thought negativeWord<0 := by
  obtain ⟨H,hH,hρ,hfields⟩ := exists_omission_interval ε hε duration
  exact ⟨H,hH,hρ,negative_reference_link ε hε duration H hρ hfields⟩

end
end MindFormal.Logic.L82.NG1
