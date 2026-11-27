import MindFormal.Chapters.Ch20.OmissionTests.Weakening
import MindFormal.Run.SupportRecords
import MindFormal.Equations.FirstCrossing

set_option linter.style.header false
set_option linter.style.whitespace false

/-! 04.18 (C4)–(C6), (D4): carried activity, complete-pool targets and
the native response clock after omission. -/
namespace MindFormal.OmissionTests
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators

variable {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]

/-- Splitting the actual target convolution at the common read start
retains its entire pre-read history. -/
theorem omission_targetConv_shift (G : PhysicalGlobalData N n T Λ) (i : Fin N)
    {p t : ℝ} (hp : 0 ≤ p) (hpt : p ≤ t) :
    G.targetConv i t = Real.exp (-G.data.activity.ν*(t-p))*G.targetConv i p+
      G.data.activity.ν*∫ s in p..t, Real.exp (-G.data.activity.ν*(t-s))*G.target i s := by
  let ν := G.data.activity.ν
  have hT := G.target_integrable i (hp.trans hpt)
  have hc : Continuous (fun s ↦ Real.exp (-ν*(t-s))) := by fun_prop
  have hf := hT.continuousOn_mul hc.continuousOn
  have hf0 : IntervalIntegrable (fun s ↦ Real.exp (-ν*(t-s))*G.target i s) volume 0 p :=
    hf.mono_set (by rw [uIcc_of_le hp,uIcc_of_le (hp.trans hpt)]; exact Icc_subset_Icc le_rfl hpt)
  have hfp : IntervalIntegrable (fun s ↦ Real.exp (-ν*(t-s))*G.target i s) volume p t :=
    hf.mono_set (by rw [uIcc_of_le hpt,uIcc_of_le (hp.trans hpt)]; exact Icc_subset_Icc hp le_rfl)
  have hi := intervalIntegral.integral_add_adjacent_intervals hf0 hfp
  have he : (∫ s in (0:ℝ)..p, Real.exp (-ν*(t-s))*G.target i s) =
      Real.exp (-ν*(t-p))*∫ s in (0:ℝ)..p, Real.exp (-ν*(p-s))*G.target i s := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro s _
    dsimp only
    rw [← mul_assoc,← Real.exp_add]
    congr 2
    ring
  have hstart : Real.exp (-ν*(t-p))*Real.exp (-ν*p) = Real.exp (-ν*t) := by
    rw [← Real.exp_add]
    congr 1
    ring
  simp only [PhysicalGlobalData.targetConv,expConv_eq]
  change Real.exp (-ν*t)*_+ν*_ = Real.exp (-ν*(t-p))*(Real.exp (-ν*p)*_+ν*_)+ν*_
  rw [← hi,he]
  rw [← hstart]
  ring

/-- C4's 4b allowance after an arbitrary read start. The start is the
actual carried activity; every moving target and the reflection remain. -/
theorem omission_activity_read_bounds (G : PhysicalGlobalData N n T Λ) (i : Fin N)
    {p t b lo hi : ℝ} (hp : 0 ≤ p) (hpt : p ≤ t)
    (hnoise : ∀ s ∈ Icc 0 t, |G.driver s.toNNReal (.inr (.inl i))| ≤ b)
    (htarget : ∀ s ∈ Icc p t, lo ≤ G.target i s ∧ G.target i s ≤ hi) :
    referenceActivity G.data.activity.ν lo (G.x p i) (t-p)-4*b ≤ G.x t i ∧
      G.x t i ≤ referenceActivity G.data.activity.ν hi (G.x p i) (t-p)+4*b := by
  let ν := G.data.activity.ν
  have hν : 0 < ν := G.data.activity.ν_pos
  have hT := (G.target_integrable i (hp.trans hpt)).mono_set (by
    rw [uIcc_of_le hpt,uIcc_of_le (hp.trans hpt)]; exact Icc_subset_Icc hp le_rfl)
  have hc : Continuous (fun s ↦ Real.exp (-ν*(t-s))) := by fun_prop
  have hI (c : ℝ) : ν*(∫ s in p..t, Real.exp (-ν*(t-s))*c) =
      c*(1-Real.exp (-ν*(t-p))) := by
    rw [intervalIntegral.integral_mul_const]
    linear_combination c*exp_decay_integral ν p t
  have hlo : (∫ s in p..t, Real.exp (-ν*(t-s))*lo) ≤
      ∫ s in p..t, Real.exp (-ν*(t-s))*G.target i s :=
    intervalIntegral.integral_mono_on hpt ((hc.mul continuous_const).intervalIntegrable _ _)
      (hT.continuousOn_mul hc.continuousOn)
      (fun s hs ↦ mul_le_mul_of_nonneg_left (htarget s hs).1 (Real.exp_pos _).le)
  have hhi : (∫ s in p..t, Real.exp (-ν*(t-s))*G.target i s) ≤
      ∫ s in p..t, Real.exp (-ν*(t-s))*hi :=
    intervalIntegral.integral_mono_on hpt (hT.continuousOn_mul hc.continuousOn)
      ((hc.mul continuous_const).intervalIntegrable _ _)
      (fun s hs ↦ mul_le_mul_of_nonneg_left (htarget s hs).2 (Real.exp_pos _).le)
  have hn0 := abs_le.mp (G.activity_near_targetConv i hnoise p ⟨hp,hpt⟩)
  have hnt := abs_le.mp (G.activity_near_targetConv i hnoise t ⟨hp.trans hpt,le_rfl⟩)
  have hs := omission_targetConv_shift G i hp hpt
  have hb : 0 ≤ b := (abs_nonneg _).trans (hnoise 0 ⟨le_rfl,hp.trans hpt⟩)
  have he : 0 < Real.exp (-ν*(t-p)) := Real.exp_pos _
  have he1 : Real.exp (-ν*(t-p)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have hnp := mul_le_mul_of_nonneg_right hn0.1 he.le
  have hnp' := mul_le_mul_of_nonneg_right hn0.2 he.le
  have hnb := mul_le_mul_of_nonneg_right he1 (show 0 ≤ 2*b by positivity)
  have hl := mul_le_mul_of_nonneg_left hlo hν.le
  have hu := mul_le_mul_of_nonneg_left hhi hν.le
  rw [hI lo] at hl
  rw [hI hi] at hu
  change _-4*b ≤ mindActivity (G.state t) i ∧ mindActivity (G.state t) i ≤ _+4*b
  simp only [referenceActivity,PhysicalGlobalData.x]
  constructor <;> nlinarith

/-- The neutral interval carries its entering activity and the full raw
innovation allowance. No reset, projection or held state is introduced. -/
theorem omission_neutral_rest (G : PhysicalGlobalData N n T Λ) (i : Fin N)
    {s t b X residual : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    (hnoise : ∀ z ∈ Icc 0 t, |G.driver z.toNNReal (.inr (.inl i))| ≤ b)
    (hstart : G.x s i ≤ X) (hquiet : ∀ z ∈ Icc s t, G.target i z = 0)
    (htail : referenceActivity G.data.activity.ν 0 X (t-s)+4*b ≤ residual) :
    0 ≤ G.x t i ∧ G.x t i ≤ residual := by
  have h := (omission_activity_read_bounds G i hs hst hnoise
    (fun z hz ↦ by rw [hquiet z hz]; exact ⟨le_rfl,le_rfl⟩)).2
  have hm := referenceActivity_start_mono (ν := G.data.activity.ν) (c := 0)
    (t := t-s) hstart
  exact ⟨(G.realPath t).property.1 i,by linarith⟩

/-- The neutral interval may have a nonzero complete target cap. Its
entering state and innovations are carried into the exponential bound. -/
theorem omission_rest_from_target (G : PhysicalGlobalData N n T Λ) (i : Fin N)
    {s t b X cap residual : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    (hnoise : ∀ z ∈ Icc 0 t, |G.driver z.toNNReal (.inr (.inl i))| ≤ b)
    (hstart : G.x s i ≤ X) (hcap : ∀ z ∈ Icc s t, G.target i z ≤ cap)
    (htail : referenceActivity G.data.activity.ν cap X (t-s)+4*b ≤ residual) :
    G.x t i ≤ residual := by
  have h := (omission_activity_read_bounds G i hs hst hnoise
    (fun z hz ↦ ⟨(G.target_bounds i z).1,hcap z hz⟩)).2
  have hm := referenceActivity_start_mono (ν := G.data.activity.ν) (c := cap)
    (t := t-s) hstart
  linarith

/-- Once the two complete neutral bounds have been proved, their immediate
activity difference is small even though their learned relations may differ. -/
theorem omission_rest_difference (S C : PhysicalGlobalData N n T Λ) (i : Fin N)
    {t residual : ℝ} (hS : S.x t i ≤ residual) (hC : C.x t i ≤ residual) :
    |S.x t i-C.x t i| ≤ residual := by
  have hs : 0 ≤ S.x t i := (S.realPath t).property.1 i
  have hc : 0 ≤ C.x t i := (C.realPath t).property.1 i
  exact abs_le.mpr ⟨by linarith,by linarith⟩

variable {Ω J : Type*} [MeasurableSpace Ω] [Fintype J]

/-- D4's threshold and competitor tests imply the actual native label.
This pathwise adapter is used only after the closed event supplies its
target, value and innovation bounds; it never substitutes an assigned label. -/
theorem omission_native_read (E : StateExperiment Ω N n T Λ J) (ω : Ω)
    (H : ℝ≥0) (k : ℕ) (winner : Fin N) {p U lower start : ℝ}
    (upper startUpper b valueBill : Fin N → ℝ)
    (hp : 0 ≤ p) (hpU : p ≤ U) (hUH : U ≤ H)
    (hrelease : 0 ≤ ((E.supportHistory ω).native H false).release k ∧
      ((E.supportHistory ω).native H false).release k ≤ U)
    (hearly : ∀ t ∈ Icc 0 p, t < p → ∀ i, E.mind.reads.outputs i = true →
      (E.supportHistory ω).reads.scores false ((E.supportHistory ω).realPath t) i <
        E.mind.reads.actionBar)
    (hout : E.mind.reads.outputs winner = true)
    (hnoise : ∀ s ∈ Icc 0 U, ∀ i,
      |(E.supportHistory ω).driver s.toNNReal (.inr (.inl i))| ≤ b i)
    (hvalue : ∀ t ∈ Icc p U, ∀ i,
      |(E.supportHistory ω).reads.scores false ((E.supportHistory ω).realPath t) i-
        (E.supportHistory ω).x t i| ≤ valueBill i)
    (hstart : start ≤ (E.supportHistory ω).x p winner)
    (hstartUpper : ∀ i, i ≠ winner → E.mind.reads.outputs i = true →
      (E.supportHistory ω).x p i ≤ startUpper i)
    (htarget : ∀ t ∈ Icc p U, lower ≤ (E.supportHistory ω).target winner t)
    (hrivals : ∀ t ∈ Icc p U, ∀ i, i ≠ winner → E.mind.reads.outputs i = true →
      (E.supportHistory ω).target i t ≤ upper i)
    (hstartBelow : start < E.mind.reads.actionBar+valueBill winner+4*b winner)
    (hgap : E.mind.reads.actionBar+valueBill winner+4*b winner < lower)
    (hdeadline : passageTime E.mind.activity.ν lower start
      (E.mind.reads.actionBar+valueBill winner+4*b winner) ≤ U-p)
    (hexclude : ∀ i, i ≠ winner → E.mind.reads.outputs i = true →
      max (startUpper i) (upper i)+4*b i+valueBill i < E.mind.reads.actionBar) :
    ∃ t ∈ Icc p U, E.supportRecord H false k ω = (t,Sum.inl winner) := by
  let G := E.supportHistory ω
  have hqual : E.mind.reads.actionBar ≤ G.reads.scores false (G.realPath U) winner := by
    have hb := (omission_activity_read_bounds G winner hp hpU
      (fun s hs ↦ hnoise s hs winner)
      (fun s hs ↦ ⟨htarget s hs,(G.target_bounds winner s).2.le⟩)).1
    have hc := (qualification_iff E.mind.activity.ν_pos hstartBelow hgap).mpr hdeadline
    have hm := referenceActivity_start_mono (ν := E.mind.activity.ν) (c := lower)
      (t := U-p) hstart
    have hv := (abs_le.mp (hvalue U ⟨hpU,le_rfl⟩ winner)).1
    change referenceActivity E.mind.activity.ν lower ((E.supportHistory ω).x p winner)
      (U-p)-4*b winner ≤ (E.supportHistory ω).x U winner at hb
    change E.mind.reads.actionBar ≤
      (E.supportHistory ω).reads.scores false ((E.supportHistory ω).realPath U) winner
    linarith
  have hexcl (t : ℝ) (ht : t ∈ Icc p U) (i : Fin N)
      (hi : i ≠ winner) (ho : E.mind.reads.outputs i = true) :
      G.reads.scores false (G.realPath t) i < E.mind.reads.actionBar := by
    have hb := (omission_activity_read_bounds G i hp ht.1
      (fun s hs ↦ hnoise s ⟨hs.1,hs.2.trans ht.2⟩ i)
      (fun s hs ↦ ⟨(G.target_bounds i s).1,hrivals s ⟨hs.1,hs.2.trans ht.2⟩ i hi ho⟩)).2
    have hm := referenceActivity_start_mono (ν := E.mind.activity.ν) (c := upper i)
      (t := t-p) (hstartUpper i hi ho)
    have hu := referenceActivity_le_max (ν := E.mind.activity.ν) (c := upper i)
      (z := startUpper i) E.mind.activity.ν_pos.le (sub_nonneg.mpr ht.1)
    have hv := (abs_le.mp (hvalue t ht i)).2
    have he := hexclude i hi ho
    change (E.supportHistory ω).x t i ≤ referenceActivity E.mind.activity.ν (upper i)
      ((E.supportHistory ω).x p i) (t-p)+4*b i at hb
    change (E.supportHistory ω).reads.scores false ((E.supportHistory ω).realPath t) i < _
    linarith
  have guard (t : ℝ) (i : Fin N) : G.reads.guards false (G.realPath t) i =
      if E.mind.reads.outputs i then G.reads.scores false (G.realPath t) i-
        E.mind.reads.actionBar else -1 := rfl
  obtain ⟨t,ht,hev⟩ := native_first_certificate ((G.native H false).search k) winner (L := p)
    hrelease.2 hUH (fun t hrt htp i ↦ by
      rw [guard]
      split_ifs with ho
      · linarith [hearly t ⟨hrelease.1.trans hrt,htp.le⟩ htp i ho]
      · norm_num)
    (by rw [guard,ite_eq_left hout]; linarith)
    (fun t ht i hi hqi ↦ by
      rw [guard] at hqi
      split_ifs at hqi with ho
      · exact False.elim (by linarith [hexcl t ht i hi ho])
      · norm_num at hqi)
  exact ⟨t,ht,by rw [E.support_record_eq H false k ω,hev]; rfl⟩

end
end MindFormal.OmissionTests
