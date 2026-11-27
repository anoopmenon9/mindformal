import MindFormal.Chapters.Ch05.ClauseProofs
import MindFormal.Chapters.Ch05.ReportLaws
import MindFormal.Chapters.Ch04.LearningWindows
import MindFormal.Tools.DampedVector
import MindFormal.Run.FullReferenceEvent

set_option linter.style.header false
set_option linter.style.whitespace false

/-! 04.18 (D1)–(D3): the omitted receiver's full writer on the original
StateExperiment's own noise. Neither writer nor the other row inputs are deleted. -/
namespace MindFormal.OmissionTests
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators

/-- D1's loss bound from gain, presence and cue-activity lower bounds.
The receiver's binding loss is nonnegative and is retained. -/
theorem omission_loss_lower {β m p x y mlo plo a : ℝ}
    (hβ : β ∈ Icc (0 : ℝ) 1) (hm : 0 ≤ mlo) (hp : 0 ≤ plo) (ha : 0 ≤ a)
    (hml : mlo ≤ m) (hpl : plo ≤ p) (hxl : a ≤ x) (hy : 0 ≤ y) :
    mlo * (1-β) * plo * a ≤ writerLoss β m p x y := by
  have hb := sub_nonneg.mpr hβ.2
  have hpx := mul_le_mul hpl hxl ha (hp.trans hpl)
  have hbase : (1-β)*plo*a ≤ (1-β)*p*x+β*y := by
    have := mul_le_mul_of_nonneg_left hpx hb
    nlinarith [mul_nonneg hβ.1 hy]
  have := mul_le_mul hml hbase (by positivity) (hm.trans hml)
  simpa only [writerLoss, mul_assoc] using this

/-- D1's full forcing bound for an unreturned answer. `other` includes
every column except the selected cue, and may have either sign. -/
theorem omission_forcing_upper {β m p e other y mhi phi z adverse : ℝ}
    (hβ : β ∈ Icc (0 : ℝ) 1) (hm : 0 ≤ m) (hp : 0 ≤ p)
    (hml : m ≤ mhi) (hpl : p ≤ phi) (he : e = 0)
    (ho : -adverse ≤ other) (hy : y ≤ z) (hz : 0 ≤ z) (ha : 0 ≤ adverse) :
    writerForcing β m p e other y ≤ mhi*phi*((1-β)*adverse+β*z) := by
  have hb := sub_nonneg.mpr hβ.2
  have hbase : (1-β)*(e-other)+β*y ≤ (1-β)*adverse+β*z := by
    rw [he]
    nlinarith [mul_le_mul_of_nonneg_left ho hb, mul_le_mul_of_nonneg_left hy hβ.1]
  exact (mul_le_mul_of_nonneg_left hbase (mul_nonneg hm hp)).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul hml hpl hp (hm.trans hml))
      (add_nonneg (mul_nonneg hb ha) (mul_nonneg hβ.1 hz)))

variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]

/-- The by-parts innovation of the existing full-writer identity is
bounded by twice the raw innovation allowance, even for path-dependent loss. -/
theorem omission_link_innovation_bound (E : StateExperiment Ω N n T Λ J)
    (ω : Ω) (r c : Fin N) {h b : ℝ} (hh : 0 ≤ h)
    (hloss : ∀ s ∈ Icc 0 h, 0 ≤ actualLoss (E.supportHistory ω) r c s)
    (hnoise : ∀ s ∈ Icc 0 h,
      |(E.supportHistory ω).driver s.toNNReal (.inl (r,c))| ≤ b) :
    |linkInnovation (E.supportHistory ω) r c h| ≤ 2*b := by
  let G := E.supportHistory ω
  let μ := actualLoss G r c
  let ξ : ℝ → ℝ := fun s ↦ G.driver s.toNNReal (.inl (r,c))
  have hμ : IntervalIntegrable μ volume 0 h := (actual_writer_integrable E.own ω r c hh).1
  have hξ : Continuous ξ :=
    (continuous_apply _).comp (G.driver.continuous.comp continuous_real_toNNReal)
  have hn := damped_noise_bound hh hμ hloss hξ.continuousOn
    (fun s hs ↦ by simpa only [Real.norm_eq_abs] using hnoise s hs)
  have heq : linkInnovation G r c h =
      ξ h - ∫ s in (0:ℝ)..h, (doseKernel μ h s * μ s) • ξ s := by
    unfold linkInnovation
    change Real.exp (-∫ u in (0:ℝ)..h, μ u) *
      (Real.exp (∫ u in (0:ℝ)..h, μ u) * ξ h -
        ∫ s in (0:ℝ)..h, Real.exp (∫ u in (0:ℝ)..s, μ u)*μ s*ξ s) = _
    rw [mul_sub, ← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul,
      ← intervalIntegral.integral_const_mul]
    congr 1
    apply intervalIntegral.integral_congr
    intro s _
    simp only [doseKernel, Real.exp_add, smul_eq_mul]
    ring
  rw [heq]
  have hb : 0 ≤ b := (abs_nonneg _).trans (hnoise 0 ⟨le_rfl,hh⟩)
  have hr : 0 ≤ doseRetention μ h := (Real.exp_pos _).le
  rw [Real.norm_eq_abs] at hn
  nlinarith [mul_nonneg hr hb]

/-- D2 on the actual own-noise run, from the complete coefficient
enclosures. Integrability and the variation identity are derived from the run. -/
theorem omission_weakening (E : StateExperiment Ω N n T Λ J)
    (ω : Ω) (r c : Fin N) {h a f b : ℝ} (hh : 0 ≤ h) (ha : 0 < a) (hf : 0 ≤ f)
    (hstart : 0 ≤ mindRelation ((E.supportHistory ω).state 0) r c)
    (hloss : ∀ s ∈ Icc 0 h, a ≤ actualLoss (E.supportHistory ω) r c s)
    (hforce : ∀ s ∈ Icc 0 h, actualForcing (E.supportHistory ω) r c s ≤ f)
    (hnoise : ∀ s ∈ Icc 0 h,
      |(E.supportHistory ω).driver s.toNNReal (.inl (r,c))| ≤ b) :
    mindRelation ((E.supportHistory ω).state h) r c ≤
      mindRelation ((E.supportHistory ω).state 0) r c * Real.exp (-a*h) +
        f/a*(1-Real.exp (-a*h))+2*b := by
  let G := E.supportHistory ω
  obtain ⟨hμ,hF⟩ := actual_writer_integrable E.own ω r c hh
  have hv := (variation_bounds (w0 := mindRelation (G.state 0) r c)
    hh ha (actualLoss G r c) (actualForcing G r c) hμ hF).2
    hloss hforce hf
  rw [max_eq_left hstart] at hv
  have hn := omission_link_innovation_bound E ω r c hh
    (fun s hs ↦ ha.le.trans (hloss s hs)) hnoise
  have he := result_05_26_clause_2_hw2_actual_general E.own ω r c hh
  change mindRelation (G.state h) r c = _ at he
  have heq : mindRelation (G.state h) r c =
      Real.exp (-∫ u in (0:ℝ)..h, actualLoss G r c u) *
        (mindRelation (G.state 0) r c +
          ∫ s in (0:ℝ)..h, Real.exp (∫ u in (0:ℝ)..s, actualLoss G r c u)*
            actualForcing G r c s) + linkInnovation G r c h := by
    rw [he]
    unfold linkInnovation actualLoss actualForcing
    ring
  linarith [abs_le.mp hn |>.2]

/-- D3's carried write budget for any relation, including the unused
alternative. The complete II drift and the innovation increment are charged. -/
theorem omission_relation_movement (E : StateExperiment Ω N n T Λ J)
    (ω : Ω) (r c : Fin N) {s t B b : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    (hbound : ∀ u ∈ Icc s t,
      |assembledDrift (E.supportHistory ω).data ((E.supportHistory ω).input u)
        ((E.supportHistory ω).pulse u) ((E.supportHistory ω).state u) (.inl (r,c))| ≤ B)
    (hnoise : |(E.supportHistory ω).driver t.toNNReal (.inl (r,c)) -
      (E.supportHistory ω).driver s.toNNReal (.inl (r,c))| ≤ b) :
    |mindRelation ((E.supportHistory ω).state t) r c -
      mindRelation ((E.supportHistory ω).state s) r c| ≤ (t-s)*B+b := by
  let G := E.supportHistory ω
  have he := physicalGlobal_increment G (.inl (r,c)) rfl hs hst
  change |G.state t (.inl (r,c))-G.state s (.inl (r,c))| ≤ _
  rw [he]
  have hi := physicalGlobal_drift_coordinate_integrable G (.inl (r,c)) hs hst
  have hb : |∫ u in s..t, assembledDrift G.data (G.input u) (G.pulse u) (G.state u)
      (.inl (r,c))| ≤ (t-s)*B := by
    calc
      _ ≤ ∫ u in s..t, |assembledDrift G.data (G.input u) (G.pulse u) (G.state u)
          (.inl (r,c))| := by simpa only [Real.norm_eq_abs] using
            (intervalIntegral.norm_integral_le_integral_norm (f := fun u ↦
              assembledDrift G.data (G.input u) (G.pulse u) (G.state u) (.inl (r,c))) hst)
      _ ≤ ∫ _ in s..t, B := intervalIntegral.integral_mono_on hst hi.abs
        intervalIntegrable_const hbound
      _ = _ := by simp only [intervalIntegral.integral_const, smul_eq_mul]
  exact (abs_add_le _ _).trans (add_le_add hb hnoise)

/-- D3's finite write bill is an integral, so a fast transition is
charged for its duration. This bound retains the complete II drift and the
actual innovation increment, including the unused alternative's movement. -/
theorem omission_relation_integrated_movement (E : StateExperiment Ω N n T Λ J)
    (ω : Ω) (r c : Fin N) {s t b : ℝ} (B : ℝ → ℝ)
    (hs : 0 ≤ s) (hst : s ≤ t) (hB : IntervalIntegrable B volume s t)
    (hbound : ∀ u ∈ Icc s t,
      |assembledDrift (E.supportHistory ω).data ((E.supportHistory ω).input u)
        ((E.supportHistory ω).pulse u) ((E.supportHistory ω).state u) (.inl (r,c))| ≤ B u)
    (hnoise : |(E.supportHistory ω).driver t.toNNReal (.inl (r,c)) -
      (E.supportHistory ω).driver s.toNNReal (.inl (r,c))| ≤ b) :
    |(E.supportHistory ω).W t r c-(E.supportHistory ω).W s r c| ≤
      (∫ u in s..t, B u)+b := by
  let G := E.supportHistory ω
  have he := physicalGlobal_increment G (.inl (r,c)) rfl hs hst
  change |G.state t (.inl (r,c))-G.state s (.inl (r,c))| ≤ _
  rw [he]
  have hi := physicalGlobal_drift_coordinate_integrable G (.inl (r,c)) hs hst
  have hb : |∫ u in s..t, assembledDrift G.data (G.input u) (G.pulse u) (G.state u)
      (.inl (r,c))| ≤ ∫ u in s..t, B u := by
    calc
      _ ≤ ∫ u in s..t, |assembledDrift G.data (G.input u) (G.pulse u) (G.state u)
          (.inl (r,c))| := by simpa only [Real.norm_eq_abs] using
            (intervalIntegral.norm_integral_le_integral_norm (f := fun u ↦
              assembledDrift G.data (G.input u) (G.pulse u) (G.state u) (.inl (r,c))) hst)
      _ ≤ _ := intervalIntegral.integral_mono_on hst hi.abs hB hbound
  exact (abs_add_le _ _).trans (add_le_add hb hnoise)

/-- A nonnegative finite coefficient bill on a shorter prefix does not
exceed its full-horizon bill. Both integrability obligations are explicit. -/
theorem omission_integral_prefix {B : ℝ → ℝ} {s t U : ℝ}
    (hst : s ≤ t) (htU : t ≤ U) (hB : IntervalIntegrable B volume s U)
    (hpos : ∀ u ∈ Icc s U, 0 ≤ B u) :
    (∫ u in s..t, B u) ≤ ∫ u in s..U, B u := by
  have hsU := hst.trans htU
  have hstB := hB.mono_set (by
    rw [uIcc_of_le hst,uIcc_of_le hsU]; exact Icc_subset_Icc le_rfl htU)
  have htUB := hB.mono_set (by
    rw [uIcc_of_le htU,uIcc_of_le hsU]; exact Icc_subset_Icc hst le_rfl)
  have hp : 0 ≤ ∫ u in t..U, B u :=
    intervalIntegral.integral_nonneg (a := t) (b := U) htU
      (fun u hu ↦ hpos u ⟨hst.trans hu.1,hu.2⟩)
  rw [← intervalIntegral.integral_add_adjacent_intervals hstB htUB]
  linarith

/-- The printed extra-duration cutoff, with its positive denominator.
The numerator is positive as a consequence, not an omitted log-domain premise. -/
theorem omission_duration_cutoff {w0 a f b B wtest h : ℝ}
    (ha : 0 < a) (hden : 0 < wtest-f/a-2*b-B)
    (hstrict : wtest-f/a-2*b-B < w0-f/a)
    (hh : Real.log ((w0-f/a)/(wtest-f/a-2*b-B))/a < h) :
    w0*Real.exp (-a*h)+f/a*(1-Real.exp (-a*h))+2*b+B < wtest := by
  have hnum : 0 < w0-f/a := hden.trans hstrict
  have hlog : Real.log ((w0-f/a)/(wtest-f/a-2*b-B)) < a*h := by
    have := (div_lt_iff₀ ha).mp hh
    simpa only [mul_comm] using this
  have hratio : (w0-f/a)/(wtest-f/a-2*b-B) < Real.exp (a*h) := by
    rw [← Real.exp_log (div_pos hnum hden)]
    exact Real.exp_lt_exp.mpr hlog
  have hmul : w0-f/a < Real.exp (a*h)*(wtest-f/a-2*b-B) :=
    (div_lt_iff₀ hden).mp hratio
  have hprod : (w0-f/a)*Real.exp (-a*h) < wtest-f/a-2*b-B := by
    have he := mul_lt_mul_of_pos_right hmul (Real.exp_pos (-a*h))
    have hcancel : Real.exp (a*h)*Real.exp (-a*h) = 1 := by
      rw [← Real.exp_add]
      rw [show a*h+-a*h = 0 by ring, Real.exp_zero]
    nlinarith [hcancel]
  nlinarith

/-- The cutoff is genuinely positive when its denominator is below its
numerator. It cannot silently authorize a negative examination duration. -/
theorem omission_cutoff_positive {w0 a f b B wtest : ℝ}
    (ha : 0 < a) (hden : 0 < wtest-f/a-2*b-B)
    (hstrict : wtest-f/a-2*b-B < w0-f/a) :
    0 < Real.log ((w0-f/a)/(wtest-f/a-2*b-B))/a := by
  apply div_pos _ ha
  apply Real.log_pos
  exact (one_lt_div hden).mpr hstrict

/-- D3 for two protocols with the same pretrial relation. Stop and
continuation use their own complete writers through their respective rests. -/
theorem omission_retained_separation (S C : StateExperiment Ω N n T Λ J)
    (ω : Ω) (r c : Fin N) {h ts tc a f bs bc Ds Dc : ℝ}
    (hh : 0 ≤ h) (hts : 0 ≤ ts) (htc : h ≤ tc) (ha : 0 < a) (hf : 0 ≤ f)
    (hsame : mindRelation ((S.supportHistory ω).state 0) r c =
      mindRelation ((C.supportHistory ω).state 0) r c)
    (hstart : 0 ≤ mindRelation ((C.supportHistory ω).state 0) r c)
    (hloss : ∀ u ∈ Icc 0 h, a ≤ actualLoss (C.supportHistory ω) r c u)
    (hforce : ∀ u ∈ Icc 0 h, actualForcing (C.supportHistory ω) r c u ≤ f)
    (hnoise : ∀ u ∈ Icc 0 h,
      |(C.supportHistory ω).driver u.toNNReal (.inl (r,c))| ≤ bc)
    (hstop : ∀ u ∈ Icc 0 ts, |assembledDrift (S.supportHistory ω).data
      ((S.supportHistory ω).input u) ((S.supportHistory ω).pulse u)
        ((S.supportHistory ω).state u) (.inl (r,c))| ≤ Ds)
    (hcont : ∀ u ∈ Icc h tc, |assembledDrift (C.supportHistory ω).data
      ((C.supportHistory ω).input u) ((C.supportHistory ω).pulse u)
        ((C.supportHistory ω).state u) (.inl (r,c))| ≤ Dc)
    (hstopNoise : |(S.supportHistory ω).driver ts.toNNReal (.inl (r,c))-
      (S.supportHistory ω).driver 0 (.inl (r,c))| ≤ bs)
    (hcontNoise : |(C.supportHistory ω).driver tc.toNNReal (.inl (r,c))-
      (C.supportHistory ω).driver h.toNNReal (.inl (r,c))| ≤ bc) :
    mindRelation ((C.supportHistory ω).state 0) r c-(ts*Ds+bs) ≤
        mindRelation ((S.supportHistory ω).state ts) r c ∧
      mindRelation ((C.supportHistory ω).state tc) r c ≤
        mindRelation ((C.supportHistory ω).state 0) r c*Real.exp (-a*h)+
          f/a*(1-Real.exp (-a*h))+2*bc+((tc-h)*Dc+bc) := by
  have hs := omission_relation_movement S ω r c (s := 0) le_rfl hts hstop
    (by simpa only [Real.toNNReal_zero] using hstopNoise)
  have hc := omission_relation_movement C ω r c hh htc hcont hcontNoise
  have hw := omission_weakening C ω r c hh ha hf hstart hloss hforce hnoise
  rw [sub_zero,hsame] at hs
  exact ⟨by linarith [(abs_le.mp hs).1], by linarith [(abs_le.mp hc).2]⟩

/-- 04.18 (D1)–(D3), with the boundary's strict cutoff, on a closed
full-state event for the original state-dependent experiment. The hypotheses
are uniform coefficient/read enclosures around a verified full reference;
the unknown actual path, written separation and noise event are conclusions. -/
theorem omission_weakening_event (E : StateExperiment Ω N n T Λ J)
    (H : ℝ≥0) (hH : H ≤ E.horizon) {refData : MindDriftData (Fin N) n T Λ}
    (R : Ω → LearningReference refData H) (stream : Set Ω)
    (allowance loading : CoordinateIndex (Fin N) n T Λ → ℝ)
    (mismatch : Ω → ℝ → ℝ) {d0 L delta clearance failure : ℝ}
    (hallow : ∀ j, 0 < allowance j) (hstream : MeasurableSet stream)
    (hmass : 1-failure ≤ E.ground.μ.real stream)
    (hstart : ∀ ω ∈ stream, ‖(E.start.state ω).val-(R ω).start.val‖ ≤ d0)
    (hd0 : 0 ≤ d0) (hL : 0 ≤ L) (hdelta : 0 ≤ delta)
    (hmismatch : ∀ ω ∈ stream, IntervalIntegrable (mismatch ω) volume 0 H)
    (hbudget : ∀ ω ∈ stream, ∀ t : HorizonTime (H:ℝ),
      (∫ z in (0:ℝ)..(t:ℝ), mismatch ω z) ≤ delta)
    (hdrift : ∀ ω ∈ stream, ∀ t : HorizonTime (H:ℝ),
      ∀ s : MindState (Fin N) n T Λ, PhysicalMindState s →
      ‖s-(R ω).path t‖ ≤ clearance →
      ‖assembledDrift E.mind.drift ((E.supportHistory ω).input t)
          ((E.supportHistory ω).pulse t) s -
        learningForcing refData H.coe_nonneg (R ω).input (R ω).mode (R ω).path t‖ ≤
        L*‖s-(R ω).path t‖+mismatch ω t)
    (hloading : ∀ ω ∈ stream, ∀ t : HorizonTime (H:ℝ),
      ∀ s : MindState (Fin N) n T Λ, PhysicalMindState s →
      ‖s-(R ω).path t‖ ≤ clearance → ∀ j,
      ∑ k, (E.mind.amplitude (s,(E.supportHistory ω).input t,
        (E.supportHistory ω).pulse t) j k)^2 ≤ loading j^2)
    (hclearance : 2*(d0+‖allowance‖+delta)*Real.exp (2*L*H) < clearance)
    (r c : Fin N) {h tread a f w0 wtest B : ℝ}
    (ha : 0 < a) (hf : 0 ≤ f) (hw0 : 0 ≤ w0)
    (hinit : ∀ ω ∈ stream, mindRelation (E.start.state ω).val r c = w0)
    (hread : h ≤ tread) (hreadH : tread ≤ H) (htest : wtest < w0)
    (hden : 0 < wtest-f/a-2*allowance (.inl (r,c))-
      ((tread-h)*B+2*allowance (.inl (r,c))))
    (hdenlt : wtest-f/a-2*allowance (.inl (r,c))-
      ((tread-h)*B+2*allowance (.inl (r,c))) < w0-f/a)
    (hcut : Real.log ((w0-f/a)/(wtest-f/a-2*allowance (.inl (r,c))-
      ((tread-h)*B+2*allowance (.inl (r,c)))))/a < h)
    (hcoeff : ∀ ω ∈ stream, ∀ t : HorizonTime (H:ℝ), (t:ℝ) ≤ h →
      ∀ s : MindState (Fin N) n T Λ, PhysicalMindState s →
      ‖s-(R ω).path t‖ ≤ clearance →
      let gain := E.mind.gain (fun k b ↦ |assembledResidual E.mind.drift
        ((E.supportHistory ω).input t) s k b|)
      let p := E.mind.presence (mindTrace s c)
      let e := E.mind.drive ((E.supportHistory ω).input t r)
        ((E.supportHistory ω).pulse t r) (mindValue s r)
      e = 0 ∧ a ≤ writerLoss E.mind.β gain p (mindActivity s c) (mindActivity s r) ∧
        writerForcing E.mind.β gain p e
          (∑ j ∈ Finset.univ.erase c, mindRelation s r j*mindActivity s j)
          (mindActivity s r) ≤ f)
    (hrest : ∀ ω ∈ stream, ∀ t : HorizonTime (H:ℝ), h ≤ (t:ℝ) → (t:ℝ) ≤ tread →
      ∀ s : MindState (Fin N) n T Λ, PhysicalMindState s →
      ‖s-(R ω).path t‖ ≤ clearance →
      |assembledDrift E.mind.drift ((E.supportHistory ω).input t)
        ((E.supportHistory ω).pulse t) s (.inl (r,c))| ≤ B) :
    ∃ good : Set Ω, MeasurableSet good ∧ good ⊆ stream ∧
      1-min 1 (failure+∑ j ∈ Finset.univ.filter (fun j ↦ loading j ≠ 0),
        2*Real.exp (-(allowance j^2/(2*loading j^2*H)))) ≤ E.ground.μ.real good ∧
      ∀ ω ∈ good,
        (∀ u ∈ Icc 0 h, (E.supportHistory ω).e u r = 0) ∧
        (E.supportHistory ω).W h r c ≤ w0*Real.exp (-a*h)+
          f/a*(1-Real.exp (-a*h))+2*allowance (.inl (r,c)) ∧
        (E.supportHistory ω).W tread r c < wtest ∧
        (E.supportHistory ω).W tread r c < (E.supportHistory ω).W 0 r c ∧
        (∀ t : ℝ≥0, t ≤ H → ∀ j, |(E.supportHistory ω).driver t j| < allowance j) := by
  classical
  have hh : 0 ≤ h := (omission_cutoff_positive ha hden hdenlt).le.trans hcut.le
  obtain ⟨good,hgm,hgs,hgp,hpath⟩ := E.full_reference_event H hH R stream allowance loading
    mismatch hallow hstream hmass hstart hd0 hL hdelta hmismatch hbudget hdrift hloading hclearance
  refine ⟨good,hgm,hgs,hgp,fun ω hω ↦ ?_⟩
  have hp := hpath ω hω
  have hξ (u : ℝ) (hu : u ∈ Icc (0:ℝ) H) (j) :
      |(E.supportHistory ω).driver u.toNNReal j| ≤ allowance j :=
    (hp.2.2 u.toNNReal (Real.toNNReal_le_iff_le_coe.mpr hu.2) j).le
  have hw : (E.supportHistory ω).W 0 r c = w0 := by
    change mindRelation ((E.supportHistory ω).state 0) r c = w0
    rw [physicalGlobal_state_zero]
    exact hinit ω (hgs hω)
  have hc (u : ℝ) (hu : u ∈ Icc 0 h) :
      (E.supportHistory ω).e u r = 0 ∧
      a ≤ actualLoss (E.supportHistory ω) r c u ∧
      actualForcing (E.supportHistory ω) r c u ≤ f := by
    let uH : HorizonTime (H:ℝ) := ⟨u,hu.1,hu.2.trans (hread.trans hreadH)⟩
    exact hcoeff ω (hgs hω) uH hu.2 _
      ((E.supportHistory ω).realPath u).property (hp.2.1 uH).2.le
  have hex := omission_weakening E ω r c hh ha hf
    (by change 0 ≤ (E.supportHistory ω).W 0 r c; rwa [hw])
    (fun u hu ↦ (hc u hu).2.1) (fun u hu ↦ (hc u hu).2.2)
    (fun u hu ↦ hξ u ⟨hu.1,hu.2.trans (hread.trans hreadH)⟩ _)
  change (E.supportHistory ω).W h r c ≤ _ at hex
  change _ ≤ (E.supportHistory ω).W 0 r c * _ + _ + _ at hex
  rw [hw] at hex
  have hmove := omission_relation_movement E ω r c hh hread
    (fun u hu ↦ hrest ω (hgs hω) ⟨u,hh.trans hu.1,hu.2.trans hreadH⟩ hu.1 hu.2 _
      ((E.supportHistory ω).realPath u).property
      (hp.2.1 ⟨u,hh.trans hu.1,hu.2.trans hreadH⟩).2.le)
    (b := 2*allowance (.inl (r,c))) (by
      have hx1 := hξ tread ⟨hh.trans hread,hreadH⟩ (.inl (r,c))
      have hx0 := hξ h ⟨hh,hread.trans hreadH⟩ (.inl (r,c))
      exact (abs_sub _ _).trans (by linarith))
  have hstrict := omission_duration_cutoff ha hden hdenlt hcut
  have htestActual : (E.supportHistory ω).W tread r c < wtest := by
    change |(E.supportHistory ω).W tread r c-(E.supportHistory ω).W h r c| ≤ _ at hmove
    linarith [(abs_le.mp hmove).2]
  refine ⟨fun u hu ↦ (hc u hu).1,hex,htestActual,?_,hp.2.2⟩
  rw [hw]
  exact htestActual.trans htest

end
end MindFormal.OmissionTests
