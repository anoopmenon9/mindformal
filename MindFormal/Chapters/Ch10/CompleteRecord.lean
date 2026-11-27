import MindFormal.Chapters.Ch10.Native
set_option linter.style.header false
set_option linter.style.whitespace false

/-! A whole record, with releases derived from the preceding actual act.
The certificate uses a full moving learning reference. Prefix-dependent pending-act
envelopes require the additional construction described in the chapter's notes. -/
namespace MindFormal.Logic
noncomputable section
open Set MeasureTheory Filter
open scoped NNReal

variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]

theorem learning_complete_record (C : StateLearning Ω N n T Λ J)
    (K : ℕ) (labels : ℕ → Fin N) (L U : ℕ → ℝ)
    (margins : ∀ k, k < K → ∀ ω ∈ C.run.good,
      LearningWindowMargins C.run ω (labels k) (L k) (U k))
    (initial : ∀ h : 0 < K, ∀ ω (hω : ω ∈ C.run.good), (margins 0 h ω hω).phase ≤ 0)
    (next : ∀ k (hk : k+1 < K) ω (hω : ω ∈ C.run.good),
      (margins (k+1) hk ω hω).phase ≤ L k+C.run.data.pause false ∧
      U k+C.run.data.pause false ≤ U (k+1)) :
    ∀ ω ∈ C.run.good, ∀ k, k < K → ω ∈ C.run.act k (labels k) (L k) (U k) := by
  intro ω hω k
  induction k with
  | zero =>
    intro hk
    apply learningRun_window_at C.run ω hω 0 (labels 0) (margins 0 hk ω hω)
    rw [(C.run.schedule ω).initial_release]
    exact ⟨initial hk ω hω, (margins 0 hk ω hω).lower_nonneg.trans
      (margins 0 hk ω hω).ordered⟩
  | succ k ih =>
    intro hk
    obtain ⟨t,he,ht⟩ := (learningRun_act_iff C.run k (labels k) (L k) (U k) ω).mp
      (ih (by omega))
    apply learningRun_window_at C.run ω hω (k+1) (labels (k+1))
      (margins (k+1) hk ω hω)
    rw [(C.run.schedule ω).next_release k t (labels k) he]
    have hn := next k hk ω hω
    change _ ≤ t+C.run.data.pause false ∧ t+C.run.data.pause false ≤ U (k+1)
    constructor <;> linarith [hn.1,hn.2,ht.1,ht.2]

theorem own_event_transfer (C : StateLearning Ω N n T Λ J)
    (hC : C.Contained) (hu : C.control.εu = 0) :
    ∀ᵐ ω ∂C.run.data.μ, ω ∈ C.run.good → ∀ k t i,
      ((C.run.schedule ω).search k).event = some (t,i) →
      (ownGlobal C.experiment ω).finiteEvent C.horizon false k = some (t,i) := by
  filter_upwards [C.own_eq_run hC hu] with ω hown hg k t i he
  have hpath : ∀ s ∈ Icc 0 (C.horizon : ℝ),
      (C.run.data.toPhysicalNoiseData.globalData ω).realPath s =
        (ownGlobal C.experiment ω).realPath s := fun s hs ↦ Subtype.ext (hown hg s hs).symm
  have hguards : ∀ s ∈ Icc 0 (C.horizon : ℝ),
      C.run.data.reads.guards false ((C.run.data.toPhysicalNoiseData.globalData ω).realPath s) =
        (ownGlobal C.experiment ω).reads.guards false ((ownGlobal C.experiment ω).realPath s) := by
    intro s hs
    rw [hpath s hs]
    rfl
  have hscores : ∀ s ∈ Icc 0 (C.horizon : ℝ),
      C.run.data.reads.scores false ((C.run.data.toPhysicalNoiseData.globalData ω).realPath s) =
        (ownGlobal C.experiment ω).reads.scores false ((ownGlobal C.experiment ω).realPath s) := by
    intro s hs
    rw [hpath s hs]
    rfl
  rw [← physicalGlobal_native_event]
  exact native_schedule_local_transfer (C.run.schedule ω)
    ((ownGlobal C.experiment ω).native C.horizon false) le_rfl hguards hscores
    k t i he (((C.run.schedule ω).search k).attained t i he).2.1

def ownRecordEvent (C : StateLearning Ω N n T Λ J) (K : ℕ) (labels : ℕ → Fin N)
    (L U : ℕ → ℝ) : Set Ω :=
  {ω | ∀ k, k < K → ∃ t ∈ Icc (L k) (U k),
    (ownGlobal C.experiment ω).finiteEvent C.horizon false k = some (t,labels k)}

theorem own_complete_record (C : StateLearning Ω N n T Λ J)
    (hC : C.Contained) (hu : C.control.εu = 0)
    (K : ℕ) (labels : ℕ → Fin N) (L U : ℕ → ℝ)
    (margins : ∀ k, k < K → ∀ ω ∈ C.run.good,
      LearningWindowMargins C.run ω (labels k) (L k) (U k))
    (initial : ∀ h : 0 < K, ∀ ω (hω : ω ∈ C.run.good), (margins 0 h ω hω).phase ≤ 0)
    (next : ∀ k (hk : k+1 < K) ω (hω : ω ∈ C.run.good),
      (margins (k+1) hk ω hω).phase ≤ L k+C.run.data.pause false ∧
      U k+C.run.data.pause false ≤ U (k+1)) :
    1-C.run.control.failure ≤ C.run.data.μ.real (ownRecordEvent C K labels L U) := by
  have hsub : ∀ᵐ ω ∂C.run.data.μ, ω ∈ C.run.good → ω ∈ ownRecordEvent C K labels L U := by
    filter_upwards [own_event_transfer C hC hu] with ω hown hg k hk
    obtain ⟨t,he,ht⟩ := (learningRun_act_iff C.run k (labels k) (L k) (U k) ω).mp
      (learning_complete_record C K labels L U margins initial next ω hg k hk)
    exact ⟨t,ht,hown hg k t (labels k) he⟩
  apply (learningRun_good_spec C.run).2.1.trans
  exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hsub)

structure FirstCertificate (C : StateLearning Ω N n T Λ J) (i : Fin N) where
  lower : ℝ
  upper : ℝ
  margins : ∀ ω ∈ C.run.good, LearningWindowMargins C.run ω i lower upper
  initial : ∀ ω (hω : ω ∈ C.run.good), (margins ω hω).phase ≤ 0

def ownFirst (C : StateLearning Ω N n T Λ J) (i : Fin N) : Set Ω :=
  {ω | ∃ t, (ownGlobal C.experiment ω).finiteEvent C.horizon false 0 = some (t,i)}

theorem first_on_good (C : StateLearning Ω N n T Λ J) (hC : C.Contained)
    (hu : C.control.εu = 0) (i : Fin N) (cert : FirstCertificate C i) :
    ∀ᵐ ω ∂C.run.data.μ, ω ∈ C.run.good → ω ∈ ownFirst C i := by
  filter_upwards [own_event_transfer C hC hu] with ω hown hg
  have hw := learningRun_window_at C.run ω hg 0 i (cert.margins ω hg) (by
    rw [(C.run.schedule ω).initial_release]
    exact ⟨cert.initial ω hg, (cert.margins ω hg).lower_nonneg.trans
      (cert.margins ω hg).ordered⟩)
  obtain ⟨t,he,-⟩ := (learningRun_act_iff C.run 0 i cert.lower cert.upper ω).mp hw
  exact ⟨t,hown hg 0 t i he⟩

theorem first_probability (C : StateLearning Ω N n T Λ J) (hC : C.Contained)
    (hu : C.control.εu = 0) (i : Fin N) (cert : FirstCertificate C i) :
    1-C.run.control.failure ≤ C.run.data.μ.real (ownFirst C i) ∧
      ∀ j, j ≠ i → C.run.data.μ.real (ownFirst C j) ≤ C.run.control.failure := by
  have hg := first_on_good C hC hu i cert
  constructor
  · exact (learningRun_good_spec C.run).2.1.trans
      (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hg))
  · intro j hj
    apply le_trans _ (learningRun_good_spec C.run).2.2
    apply ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
    filter_upwards [hg] with ω hown hjω hgood
    obtain ⟨s,hs⟩ := hown hgood
    obtain ⟨t,ht⟩ := hjω
    have he : (t,j) = (s,i) := Option.some.inj (ht.symm.trans hs)
    exact hj (congrArg Prod.snd he)

theorem response_difference (simple added : StateLearning Ω N n T Λ J)
    (hs : simple.Contained) (ha : added.Contained)
    (hus : simple.control.εu = 0) (hua : added.control.εu = 0)
    (yes other : Fin N) (hne : yes ≠ other)
    (cs : FirstCertificate simple yes) (ca : FirstCertificate added other) :
    1-simple.run.control.failure-added.run.control.failure ≤
      simple.run.data.μ.real (ownFirst simple yes)-added.run.data.μ.real (ownFirst added yes) := by
  have h1 := (first_probability simple hs hus yes cs).1
  have h2 := (first_probability added ha hua other ca).2 yes hne
  linarith

def selectedBeforeDone (C : StateLearning Ω N n T Λ J) (done card : Fin N) : Set Ω :=
  {ω | ∃ k t, (ownGlobal C.experiment ω).finiteEvent C.horizon false k = some (t,card) ∧
    ∀ j, j < k → ∀ s,
      (ownGlobal C.experiment ω).finiteEvent C.horizon false j ≠ some (s,done)}

theorem record_excludes_card (C : StateLearning Ω N n T Λ J)
    (K : ℕ) (labels : ℕ → Fin N) (L U : ℕ → ℝ) (done card : Fin N)
    (hK : 0 < K) (last_done : labels (K-1) = done)
    (no_card : ∀ k, k < K → labels k ≠ card) :
    ownRecordEvent C K labels L U ⊆ (selectedBeforeDone C done card)ᶜ := by
  intro ω hr hs
  obtain ⟨k,t,he,hbefore⟩ := hs
  by_cases hk : k < K
  · obtain ⟨s,_,hl⟩ := hr k hk
    have h := congrArg Prod.snd (Option.some.inj (hl.symm.trans he))
    exact no_card k hk h
  · obtain ⟨s,_,hl⟩ := hr (K-1) (by omega)
    exact hbefore (K-1) (by omega) s (last_done ▸ hl)

theorem omission_probability (C : StateLearning Ω N n T Λ J)
    (hC : C.Contained) (hu : C.control.εu = 0)
    (K : ℕ) (labels : ℕ → Fin N) (L U : ℕ → ℝ)
    (margins : ∀ k, k < K → ∀ ω ∈ C.run.good,
      LearningWindowMargins C.run ω (labels k) (L k) (U k))
    (initial : ∀ h : 0 < K, ∀ ω (hω : ω ∈ C.run.good), (margins 0 h ω hω).phase ≤ 0)
    (next : ∀ k (hk : k+1 < K) ω (hω : ω ∈ C.run.good),
      (margins (k+1) hk ω hω).phase ≤ L k+C.run.data.pause false ∧
      U k+C.run.data.pause false ≤ U (k+1))
    (done card : Fin N) (hK : 0 < K) (last_done : labels (K-1) = done)
    (no_card : ∀ k, k < K → labels k ≠ card) :
    1-C.run.control.failure ≤ C.run.data.μ.real (ownRecordEvent C K labels L U) ∧
    1-C.run.control.failure ≤ C.run.data.μ.real (selectedBeforeDone C done card)ᶜ ∧
    C.run.data.μ.real (selectedBeforeDone C done card) ≤ C.run.control.failure := by
  have hg : ∀ᵐ ω ∂C.run.data.μ, ω ∈ C.run.good →
      ω ∈ (selectedBeforeDone C done card)ᶜ := by
    filter_upwards [own_event_transfer C hC hu] with ω hown hgood
    apply record_excludes_card C K labels L U done card hK last_done no_card
    intro k hk
    obtain ⟨t,he,ht⟩ := (learningRun_act_iff C.run k (labels k) (L k) (U k) ω).mp
      (learning_complete_record C K labels L U margins initial next ω hgood k hk)
    exact ⟨t,ht,hown hgood k t (labels k) he⟩
  refine ⟨own_complete_record C hC hu K labels L U margins initial next, ?_⟩
  constructor
  · exact (learningRun_good_spec C.run).2.1.trans
      (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hg))
  · apply le_trans _ (learningRun_good_spec C.run).2.2
    apply ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
    filter_upwards [hg] with ω hω hs hgood
    exact hω hgood hs

end
end MindFormal.Logic
