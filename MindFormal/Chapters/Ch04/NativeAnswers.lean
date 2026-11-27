import MindFormal.Chapters.Ch04.ExaminationAlternatives
set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false
namespace MindFormal
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators

/-- Earliest release compatible with the preceding certified time window. -/
def examinationReleaseLower (L : ℕ → ℝ) (pause : ℝ) : ℕ → ℝ
  | 0 => 0
  | k+1 => L k+pause

/-- Latest release compatible with the preceding certified time window. -/
def examinationReleaseUpper (U : ℕ → ℝ) (pause : ℝ) : ℕ → ℝ
  | 0 => 0
  | k+1 => U k+pause

/-- Complete primitive score windows determine the finite native prefix.
This uses the existing schedule and its actual next-release rule. -/
theorem examination_native_prefix {N : ℕ} {g f : ℝ → Fin N → ℝ} {H pause : ℝ}
    (S : NativeSchedule g f H pause) (K : ℕ) (label : ℕ → Fin N) (L U : ℕ → ℝ)
    (h_windows : ∀ k ≤ K, examinationReleaseUpper U pause k ≤ L k ∧ L k ≤ U k ∧ U k ≤ H)
    (h_before : ∀ k ≤ K, ∀ t, examinationReleaseLower L pause k ≤ t → t < L k → ∀ j, g t j < 0)
    (h_qual : ∀ k ≤ K, 0 ≤ g (U k) (label k))
    (h_dom : ∀ k ≤ K, ∀ t ∈ Icc (L k) (U k), ∀ j, j ≠ label k →
      0 ≤ g t j → 0 ≤ g t (label k) ∧ f t j < f t (label k)) :
    ∀ k ≤ K, examinationReleaseLower L pause k ≤ S.release k ∧
      S.release k ≤ examinationReleaseUpper U pause k ∧
      ∃ t ∈ Icc (L k) (U k), (S.search k).event = some (t,label k) := by
  have step (k : ℕ) (hk : k ≤ K)
      (hl : examinationReleaseLower L pause k ≤ S.release k)
      (hu : S.release k ≤ examinationReleaseUpper U pause k) :
      ∃ t ∈ Icc (L k) (U k), (S.search k).event = some (t,label k) := by
    apply native_first_certificate (S.search k) (label k)
      ((hu.trans (h_windows k hk).1).trans (h_windows k hk).2.1) (h_windows k hk).2.2
      (fun t ht htl ↦ h_before k hk t (hl.trans ht) htl) (h_qual k hk)
    exact h_dom k hk
  intro k
  induction k with
  | zero =>
    intro hk
    have hl : examinationReleaseLower L pause 0 ≤ S.release 0 := by rw [S.initial_release]; rfl
    have hu : S.release 0 ≤ examinationReleaseUpper U pause 0 := by rw [S.initial_release]; rfl
    exact ⟨hl,hu,step 0 hk hl hu⟩
  | succ k ih =>
    intro hk
    obtain ⟨_,_,t,ht,he⟩ := ih (by omega)
    have hr := S.next_release k t (label k) he
    have hl : examinationReleaseLower L pause (k+1) ≤ S.release (k+1) := by
      rw [hr]
      simpa only [examinationReleaseLower,add_comm] using add_le_add_right ht.1 pause
    have hu : S.release (k+1) ≤ examinationReleaseUpper U pause (k+1) := by
      rw [hr]
      simpa only [examinationReleaseUpper,add_comm] using add_le_add_right ht.2 pause
    exact ⟨hl,hu,step (k+1) hk hl hu⟩

/-- The complete positive writer's integral route, including retention and
one common-origin raw innovation. Both terms of II and actual gain remain. -/
theorem examination_retained_positive_write
    {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
    [Fintype T] [Fintype Λ] [Fintype J]
    (E : StateExperiment Ω N n T Λ J) (ω : Ω) (i j : Fin N)
    {tex t mm hh F nw : ℝ} (htex : 0 ≤ tex) (htt : tex ≤ t)
    (hmm : 0 ≤ mm) (hhh : 0 ≤ hh)
    (h_write : ∀ s ∈ Icc 0 tex,
      mm ≤ (E.supportHistory ω).gain s ∧
      hh ≤ structuralBracket (E.supportHistory ω).data ((E.supportHistory ω).input s)
        ((E.supportHistory ω).pulse s) ((E.supportHistory ω).state s) i j)
    (h_retention : ∀ s ∈ Icc tex t,
      -F ≤ assembledDrift (E.supportHistory ω).data ((E.supportHistory ω).input s)
        ((E.supportHistory ω).pulse s) ((E.supportHistory ω).state s) (.inl (i,j)))
    (h_noise : |(E.supportHistory ω).driver t.toNNReal (.inl (i,j))| ≤ nw) :
    (E.supportHistory ω).W 0 i j+mm*hh*tex-F*(t-tex)-nw ≤ (E.supportHistory ω).W t i j := by
  let G := E.supportHistory ω
  have h0 := physicalGlobal_increment G (.inl (i,j)) rfl (show (0 : ℝ) ≤ 0 from le_rfl) htex
  have h1 := physicalGlobal_increment G (.inl (i,j)) rfl htex htt
  have hgain (s : ℝ) (hs : s ∈ Icc 0 tex) :
      mm*hh ≤ assembledDrift G.data (G.input s) (G.pulse s) (G.state s) (.inl (i,j)) := by
    have hc := h_write s hs
    rw [relation_drift_eq]
    exact mul_le_mul hc.1 hc.2 hhh (hmm.trans hc.1)
  have hi0 := intervalIntegral.integral_mono_on htex (intervalIntegrable_const (c := mm*hh))
    (physicalGlobal_drift_coordinate_integrable G (.inl (i,j)) le_rfl htex) hgain
  have hi1 := intervalIntegral.integral_mono_on htt (intervalIntegrable_const (c := -F))
    (physicalGlobal_drift_coordinate_integrable G (.inl (i,j)) htex htt) h_retention
  simp only [intervalIntegral.integral_const,smul_eq_mul,sub_zero] at hi0 hi1
  change G.W tex i j-G.W 0 i j = _ at h0
  change G.W t i j-G.W tex i j = _ at h1
  have hn0 : G.driver (0 : ℝ).toNNReal (.inl (i,j)) = 0 := by
    simp only [Real.toNNReal_zero,G.driver_zero,Pi.zero_apply]
  rw [hn0] at h0
  have hn := (abs_le.mp h_noise).1
  nlinarith

/-- EW1.9's general-O branch on every own-noise experiment. P: E,omega,
the declared answer labels, wrong row/cue and finite question/read windows.
E: h_windows,h_before,h_qual,h_rivals are the entry's complete general-score
tests, including every eligible rival throughout every released search;
h_nonanswer excludes answers from the preceding question/transition acts.
h_start,h_caps,h_dx,h_dw,h_base,h_noise_growth,h_positive and the
printed coefficient signs are the full moving EW4--EW5 growth conditions; h_retention
bounds its full adverse drift, h_noise its common-origin innovation, and
h_linkmargin is the separate retained-link margin. Every earlier record,
the actual answer release, wrong first answer and retained wrong link are
derived. No value-sensitive output read is replaced by activity alone. -/
theorem movingExamination_first_answer
    {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
    [Fintype T] [Fintype Λ] [Fintype J]
    (E : StateExperiment Ω N n T Λ J) (ω : Ω) (H : ℝ≥0)
    (K : ℕ) (label : ℕ → Fin N) (L U : ℕ → ℝ) (answers : Finset (Fin N))
    (wrong cue : Fin N)
    {tex F nw need : ℝ}
    (htex : 0 ≤ tex) (hF : 0 ≤ F)
    (h_wrong : label K = wrong) (h_answer : wrong ∈ answers)
    (h_nonanswer : ∀ k < K, label k ∉ answers)
    (h_read : tex ≤ L K)
    (h_windows : ∀ k ≤ K,
      examinationReleaseUpper U (E.mind.pause false) k ≤ L k ∧ L k ≤ U k ∧ U k ≤ H)
    (h_before : ∀ k ≤ K, ∀ t, examinationReleaseLower L (E.mind.pause false) k ≤ t → t < L k →
      ∀ d, (E.supportHistory ω).reads.outputs d = true →
        (E.supportHistory ω).reads.output (physicalReadState d ((E.supportHistory ω).realPath t)) <
          (E.supportHistory ω).reads.actionBar)
    (h_qual : ∀ k ≤ K, (E.supportHistory ω).reads.outputs (label k) = true ∧
      (E.supportHistory ω).reads.actionBar ≤
        (E.supportHistory ω).reads.output (physicalReadState (label k) ((E.supportHistory ω).realPath (U k))))
    (h_rivals : ∀ k ≤ K, ∀ t ∈ Icc (L k) (U k), ∀ d, d ≠ label k →
      (E.supportHistory ω).reads.outputs d = true →
        (E.supportHistory ω).reads.output (physicalReadState d ((E.supportHistory ω).realPath t)) <
          (E.supportHistory ω).reads.actionBar)
    {xs ws xm wm m1 m2 g1 g2 ex ew varpi chi : ℝ}
    (hxs : 0 < xs)
    (hm1 : 0 ≤ m1) (hm2 : 0 ≤ m2) (hg1 : 0 < g1) (hg2 : 0 < g2)
    (hex : 0 ≤ ex) (hv : 0 ≤ varpi)
    (h_start : (E.supportHistory ω).x 0 wrong-xs = chi*growthDirection m1 m2 g1 g2 ∧
      (E.supportHistory ω).W 0 wrong cue-ws = chi)
    (h_caps : ∀ t ∈ Icc 0 tex, (E.supportHistory ω).x t wrong ≤ xm ∧
      (E.supportHistory ω).W t wrong cue ≤ wm)
    (h_dx : ∀ t ∈ Icc 0 tex, ∀ x ∈ Icc xs xm, ∀ w ∈ Icc ws wm,
      (-m1*(x-xs) ≤ examinationSection (E.supportHistory ω) wrong cue t x w (.inr (.inl wrong))-
        examinationSection (E.supportHistory ω) wrong cue t xs w (.inr (.inl wrong))) ∧
      (g2*(x-xs) ≤ examinationSection (E.supportHistory ω) wrong cue t x w (.inl (wrong,cue))-
        examinationSection (E.supportHistory ω) wrong cue t xs w (.inl (wrong,cue))))
    (h_dw : ∀ t ∈ Icc 0 tex, ∀ x ∈ Icc xs xm, ∀ w ∈ Icc ws wm,
      (g1*(w-ws) ≤ examinationSection (E.supportHistory ω) wrong cue t x w (.inr (.inl wrong))-
        examinationSection (E.supportHistory ω) wrong cue t x ws (.inr (.inl wrong))) ∧
      (-m2*(w-ws) ≤ examinationSection (E.supportHistory ω) wrong cue t x w (.inl (wrong,cue))-
        examinationSection (E.supportHistory ω) wrong cue t x ws (.inl (wrong,cue))))
    (h_base : ∀ t ∈ Icc 0 tex,
      -ex ≤ examinationSection (E.supportHistory ω) wrong cue t xs ws (.inr (.inl wrong)) ∧
      -ew ≤ examinationSection (E.supportHistory ω) wrong cue t xs ws (.inl (wrong,cue)))
    (h_noise_growth : ∀ t ∈ Icc 0 tex,
      |(E.supportHistory ω).driver t.toNNReal (.inr (.inl wrong))| ≤ varpi ∧
      |(E.supportHistory ω).driver t.toNNReal (.inl (wrong,cue))| ≤ varpi)
    (h_positive : ∀ t ∈ Icc 0 tex,
      let error := (max ex ew*t+varpi*(1+max (m1+g1) (m2+g2)*t))*Real.exp (max (m1+g1) (m2+g2)*t)
      0 < chi*Real.exp (growthRate m1 m2 g1 g2*t)*growthDirection m1 m2 g1 g2-error ∧
      0 < chi*Real.exp (growthRate m1 m2 g1 g2*t)-error)
    (h_retention : ∀ s ∈ Icc tex (U K),
      -F ≤ assembledDrift (E.supportHistory ω).data ((E.supportHistory ω).input s)
        ((E.supportHistory ω).pulse s) ((E.supportHistory ω).state s) (.inl (wrong,cue)))
    (h_noise : ∀ s ∈ Icc tex (U K), |(E.supportHistory ω).driver s.toNNReal (.inl (wrong,cue))| ≤ nw)
    (h_linkmargin : need < ws+chi*Real.exp (growthRate m1 m2 g1 g2*tex)-
      (max ex ew*tex+varpi*(1+max (m1+g1) (m2+g2)*tex))*Real.exp (max (m1+g1) (m2+g2)*tex)-
        F*(U K-tex)-2*nw) :
    (∀ k < K, ∃ t ∈ Icc (L k) (U k),
      E.supportRecord H false k ω = (t,Sum.inl (label k)) ∧ label k ∉ answers) ∧
    examinationReleaseLower L (E.mind.pause false) K ≤ ((E.supportHistory ω).native H false).release K ∧
    ((E.supportHistory ω).native H false).release K ≤ examinationReleaseUpper U (E.mind.pause false) K ∧
    ∃ t ∈ Icc (L K) (U K),
      E.supportRecord H false K ω = (t,Sum.inl wrong) ∧ wrong ∈ answers ∧
      need < (E.supportHistory ω).W t wrong cue ∧
      (∀ k < K, ∀ s d, E.supportRecord H false k ω = (s,Sum.inl d) → d ∉ answers) ∧
      (∀ s, ((E.supportHistory ω).native H false).release K ≤ s → s < t →
        ∀ d, (E.supportHistory ω).reads.guards false ((E.supportHistory ω).realPath s) d < 0) := by
  let G := E.supportHistory ω
  let S := G.native H false
  have all := examination_native_prefix S K label L U h_windows
    (fun k hk t ht htl d ↦ by
      change (if G.reads.outputs d then _ else -1) < 0
      split_ifs with hd
      · linarith [h_before k hk t ht htl d hd]
      · norm_num)
    (fun k hk ↦ by
      change 0 ≤ if G.reads.outputs (label k) then _ else -1
      rw [ite_eq_left (h_qual k hk).1]
      linarith [(h_qual k hk).2])
    (fun k hk t ht d hd hq ↦ by
      have hn : (G.reads.guards false (G.realPath t)) d < 0 := by
        change (if G.reads.outputs d then _ else -1) < 0
        split_ifs with hm
        · linarith [h_rivals k hk t ht d hd hm]
        · norm_num
      exact False.elim ((not_lt_of_ge hq) hn))
  have prior : ∀ k < K, ∃ t ∈ Icc (L k) (U k),
      E.supportRecord H false k ω = (t,Sum.inl (label k)) ∧ label k ∉ answers := by
    intro k hk
    obtain ⟨_,_,t,ht,he⟩ := all k hk.le
    exact ⟨t,ht,(E.support_record_event_iff H false k ω t (label k)).mpr he,h_nonanswer k hk⟩
  obtain ⟨hl,hu,t,ht,he⟩ := all K le_rfl
  rw [h_wrong] at he
  have hg := movingExamination_protected_growth E ω wrong cue htex hxs hm1 hm2 hg1 hg2 hex hv
    h_start h_caps h_dx h_dw h_base h_noise_growth h_positive
  have hgw := (hg tex ⟨htex,le_rfl⟩).2.1
  have hi := intervalIntegral.integral_mono_on (h_read.trans ht.1)
    (intervalIntegrable_const (c := -F))
    (physicalGlobal_drift_coordinate_integrable G (.inl (wrong,cue)) htex (h_read.trans ht.1))
    (fun s hs ↦ h_retention s ⟨hs.1,hs.2.trans ht.2⟩)
  simp only [intervalIntegral.integral_const,smul_eq_mul] at hi
  have hw := physicalGlobal_increment G (.inl (wrong,cue)) rfl htex (h_read.trans ht.1)
  change G.W t wrong cue-G.W tex wrong cue = _ at hw
  have hntex := (abs_le.mp (h_noise tex ⟨le_rfl,(h_read.trans ht.1).trans ht.2⟩)).2
  have hnt := (abs_le.mp (h_noise t ⟨h_read.trans ht.1,ht.2⟩)).1
  have hFt := mul_le_mul_of_nonneg_left ht.2 hF
  refine ⟨prior,hl,hu,t,ht,(E.support_record_event_iff H false K ω t wrong).mpr he,
    h_answer,by linarith,?_,(S.search K).earliest t wrong he⟩
  intro k hk s d hd
  obtain ⟨r,_,hr,hn⟩ := prior k hk
  have hx := hr.symm.trans hd
  have hlabel : label k = d := Sum.inl.inj (congrArg Prod.snd hx)
  simpa only [←hlabel] using hn

end
end MindFormal
