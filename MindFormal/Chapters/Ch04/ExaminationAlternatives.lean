import MindFormal.Chapters.Ch04.DeliveredValues
import MindFormal.Chapters.Ch04.ProtectedGrowth
import MindFormal.Chapters.Ch04.JointCertificate
set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false
namespace MindFormal
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators

/-- An initial return is obtained from primitive complete score margins. -/
theorem examination_initial_return
    {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
    [Fintype T] [Fintype Λ] [Fintype J]
    (E : StateExperiment Ω N n T Λ J) (ω : Ω) (H : ℝ≥0) (i : Fin N)
    (hq : 0 ≤ (E.supportHistory ω).reads.guards true ((E.supportHistory ω).realPath 0) i)
    (hw : ∀ d, d ≠ i → 0 ≤ (E.supportHistory ω).reads.guards true ((E.supportHistory ω).realPath 0) d →
      (E.supportHistory ω).reads.scores true ((E.supportHistory ω).realPath 0) d <
        (E.supportHistory ω).reads.scores true ((E.supportHistory ω).realPath 0) i) :
    E.supportRecord H true 0 ω = (0,Sum.inl i) := by
  let S := (E.supportHistory ω).native H true
  obtain ⟨t,ht,he⟩ := native_first_certificate (S.search 0) i
    (by rw [S.initial_release]) H.coe_nonneg
    (fun t hrt htl _ ↦ False.elim ((not_lt_of_ge (S.initial_release ▸ hrt)) htl))
    hq (fun t ht d hd hqual ↦ by
      have he : t = 0 := le_antisymm ht.2 ht.1
      subst t
      exact ⟨hq,hw d hd hqual⟩)
  have ht0 : t = 0 := le_antisymm ht.2 ht.1
  exact (E.support_record_event_iff H true 0 ω 0 i).mpr (ht0 ▸ he)

/-- EW12 and EW4--EW5 can hold on the SAME moving own-noise history.
P: the complete experiment and selected activity/link. E: every named growth
section/base/enclosure/innovation margin and every elementwise delivered,
other-content, transformed-noise and affine-score ending margin; initial
awareness/qualification/priority and the printed positive gap/range tests.
The initial native return, all later exclusions, pulse expiry, both growth
bounds and their SEPARATE strict-increase implications are derived. No
renewals are imposed after the ending time, and no value/gain/mode is held. -/
theorem movingExamination_ending_with_growth
    {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
    [Fintype T] [Fintype Λ] [Fintype J]
    (E : StateExperiment Ω N n T Λ J) (ω : Ω) (i j : Fin N)
    {H xs ws xm wm m1 m2 g1 g2 ex ew varpi chi0 : ℝ}
    (hH : 0 ≤ H) (hxs : 0 < xs)
    (hm1 : 0 ≤ m1) (hm2 : 0 ≤ m2) (hg1 : 0 < g1) (hg2 : 0 < g2)
    (hex : 0 ≤ ex) (hv : 0 ≤ varpi)
    (h_start : (E.supportHistory ω).x 0 i-xs = chi0*growthDirection m1 m2 g1 g2 ∧
      (E.supportHistory ω).W 0 i j-ws = chi0)
    (h_caps : ∀ t ∈ Icc 0 H, (E.supportHistory ω).x t i ≤ xm ∧
      (E.supportHistory ω).W t i j ≤ wm)
    (h_dx : ∀ t ∈ Icc 0 H, ∀ x ∈ Icc xs xm, ∀ w ∈ Icc ws wm,
      (-m1*(x-xs) ≤ examinationSection (E.supportHistory ω) i j t x w (.inr (.inl i))-
        examinationSection (E.supportHistory ω) i j t xs w (.inr (.inl i))) ∧
      (g2*(x-xs) ≤ examinationSection (E.supportHistory ω) i j t x w (.inl (i,j))-
        examinationSection (E.supportHistory ω) i j t xs w (.inl (i,j))))
    (h_dw : ∀ t ∈ Icc 0 H, ∀ x ∈ Icc xs xm, ∀ w ∈ Icc ws wm,
      (g1*(w-ws) ≤ examinationSection (E.supportHistory ω) i j t x w (.inr (.inl i))-
        examinationSection (E.supportHistory ω) i j t x ws (.inr (.inl i))) ∧
      (-m2*(w-ws) ≤ examinationSection (E.supportHistory ω) i j t x w (.inl (i,j))-
        examinationSection (E.supportHistory ω) i j t x ws (.inl (i,j))))
    (h_base : ∀ t ∈ Icc 0 H,
      -ex ≤ examinationSection (E.supportHistory ω) i j t xs ws (.inr (.inl i)) ∧
      -ew ≤ examinationSection (E.supportHistory ω) i j t xs ws (.inl (i,j)))
    (h_growth_noise : ∀ t ∈ Icc 0 H,
      |(E.supportHistory ω).driver t.toNNReal (.inr (.inl i))| ≤ varpi ∧
      |(E.supportHistory ω).driver t.toNNReal (.inl (i,j))| ≤ varpi)
    (h_positive : ∀ t ∈ Icc 0 H,
      let error := (max ex ew*t+varpi*(1+max (m1+g1) (m2+g2)*t))*Real.exp (max (m1+g1) (m2+g2)*t)
      0 < chi0*Real.exp (growthRate m1 m2 g1 g2*t)*growthDirection m1 m2 g1 g2-error ∧
      0 < chi0*Real.exp (growthRate m1 m2 g1 g2*t)-error)
    (l : Λ)
    (chi : Fin n → T → ℝ) (delivery : Fin n → ℝ) (other noise : Fin n → T → ℝ)
    {pp xp eps dstar : ℝ}
    (h_identity : ∀ δ, E.mind.drift.response δ = δ)
    (h_presence_shape : ∀ r, 0 ≤ r → E.mind.drift.presence r = r l)
    (h_score : ∀ z : NativeReadState n T,
      E.mind.reads.attention z = (z.val.1 : ℝ)+∑ b,∑ a,chi b a*z.val.2 b a)
    (h_eps : 0 < eps) (h_rate : 0 < dstar)
    (h_rates : ∀ b a, chi b a ≠ 0 → dstar ≤ E.mind.drift.η b/E.mind.drift.τ a)
    (h_presence : ∀ s ∈ Icc 0 H, (E.supportHistory ω).p s i ≤ pp)
    (h_activity : ∀ s ∈ Icc 0 H, (E.supportHistory ω).x s i ≤ xp)
    (h_delivery : ∀ b s, s ∈ Icc 0 H → |(E.supportHistory ω).data.reward
      ((E.supportHistory ω).input s) b| ≤ delivery b)
    (h_other : ∀ b a s, s ∈ Icc 0 H → |∑ j ∈ Finset.univ.erase i,
      (assembledPresenceRate (E.supportHistory ω).data ((E.supportHistory ω).state s) j-
        (E.supportHistory ω).p s j/(E.supportHistory ω).data.τ a)*
          (E.supportHistory ω).v s j b a| ≤ other b a)
    (h_noise : ∀ b a s, s ∈ Icc 0 H → |valueInnovation (E.mind.drift.η b)
      (fun z ↦ (E.supportHistory ω).p z i)
      (fun z ↦ assembledPresenceRate (E.supportHistory ω).data ((E.supportHistory ω).state z) i)
      (fun z ↦ (E.supportHistory ω).driver z.toNNReal (.inr (.inr (.inl (i,b,a))))) s| ≤ noise b a)
    (h_initial_qual : 0 ≤ (E.supportHistory ω).reads.guards true ((E.supportHistory ω).realPath 0) i)
    (h_initial_wins : ∀ d, d ≠ i → 0 ≤ (E.supportHistory ω).reads.guards true ((E.supportHistory ω).realPath 0) d →
      (E.supportHistory ω).reads.scores true ((E.supportHistory ω).realPath 0) d <
        (E.supportHistory ω).reads.scores true ((E.supportHistory ω).realPath 0) i) :
    let G := E.supportHistory ω
    let A := fun b a ↦ Real.exp (G.data.η b*(pp^2-G.p 0 i^2)/2)*|G.v 0 i b a|
    let R := fun b a ↦ Real.exp (G.data.η b*pp^2/2)*
      (G.data.η b*pp*(delivery b+other b a)*H+2*noise b a)
    let V := ∑ b,∑ a,|chi b a| *A b a
    let D := G.reads.attentionBar-eps-xp-∑ b,∑ a,|chi b a| *R b a
    let Q := Real.log (V/D)/dstar
    let finish := exposureClock (G.data.rate l) (G.p 0 i) Q
    0 < G.p 0 i → 0 < D → D < V → Q < G.p 0 i^2/(2*G.data.rate l) →
      finish+G.pause true < H →
      ((∀ t ∈ Icc finish H, G.reads.attention (physicalReadState i (G.realPath t)) ≤
        G.reads.attentionBar-eps) ∧
      (∀ k t, finish ≤ t → ((G.native H true).search k).event ≠ some (t,i)) ∧
      (∀ t ∈ Icc 0 H, finish+G.pause true ≤ t → G.pulse t i = 0)) ∧
      E.supportRecord ⟨H,hH⟩ true 0 ω = (0,Sum.inl i) ∧
      (∀ t ∈ Icc finish H,
        let error := (max ex ew*t+varpi*(1+max (m1+g1) (m2+g2)*t))*Real.exp (max (m1+g1) (m2+g2)*t)
        let ax := chi0*(Real.exp (growthRate m1 m2 g1 g2*t)-1)*growthDirection m1 m2 g1 g2-error
        let aw := chi0*(Real.exp (growthRate m1 m2 g1 g2*t)-1)-error
        ax ≤ G.x t i-G.x 0 i ∧ aw ≤ G.W t i j-G.W 0 i j ∧
        (0 < ax → G.x 0 i < G.x t i) ∧ (0 < aw → G.W 0 i j < G.W t i j) ∧
        ∀ s ∈ Icc finish t,
          (G.x s i-G.x 0 i < ax → G.x s i < G.x t i) ∧
          (G.W s i j-G.W 0 i j < aw → G.W s i j < G.W t i j)) := by
  dsimp only
  let G := E.supportHistory ω
  intro hp0 hD hV hQ hfinish
  have hend := movingExamination_native_ending E ω i l chi delivery other noise
    h_identity h_presence_shape h_score h_eps h_rate h_rates h_presence h_activity
    h_delivery h_other h_noise hp0 hD hV hQ hfinish
  have hg := movingExamination_protected_growth E ω i j hH hxs hm1 hm2 hg1 hg2 hex hv
    h_start h_caps h_dx h_dw h_base h_growth_noise h_positive
  refine ⟨hend,examination_initial_return E ω ⟨H,hH⟩ i h_initial_qual h_initial_wins,?_⟩
  intro t ht
  have ht0 : 0 ≤ t := by
    have hQ0 := div_pos (Real.log_pos ((one_lt_div hD).mpr hV)) h_rate
    have hclock := exposureClock_properties (E.admission.rate_positive l) hp0 hQ0 hQ
    exact hclock.1.trans ht.1
  have hgt := hg t ⟨ht0,ht.2⟩
  have ha : chi0*(Real.exp (growthRate m1 m2 g1 g2*t)-1)*growthDirection m1 m2 g1 g2-
      (max ex ew*t+varpi*(1+max (m1+g1) (m2+g2)*t))*Real.exp (max (m1+g1) (m2+g2)*t) ≤
        G.x t i-G.x 0 i := by nlinarith [hgt.1,h_start.1]
  have hw : chi0*(Real.exp (growthRate m1 m2 g1 g2*t)-1)-
      (max ex ew*t+varpi*(1+max (m1+g1) (m2+g2)*t))*Real.exp (max (m1+g1) (m2+g2)*t) ≤
        G.W t i j-G.W 0 i j := by nlinarith [hgt.2.1,h_start.2]
  exact ⟨ha,hw,fun hp ↦ by linarith,fun hp ↦ by linarith,
    fun _ _ ↦ ⟨fun hp ↦ by linarith,fun hp ↦ by linarith⟩⟩

end
end MindFormal
