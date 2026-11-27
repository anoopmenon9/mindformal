import MindFormal.Chapters.Ch07.PracticeCounts
import MindFormal.Chapters.Ch04.ReportCounts
set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false

/-! Full moving-state recovery and separate response probability margins.
The source's product contribution does not replace the complete score test. -/
namespace MindFormal.ResponseRecovery
noncomputable section
open Set MeasureTheory Filter
open scoped BigOperators NNReal
variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]

def response (C : StateLearning Ω N n T Λ J) (i : Fin N) (L : ℝ) :=
  ⋃ k, C.run.act k i L C.horizon

theorem response_measurable (C : StateLearning Ω N n T Λ J) (i : Fin N) (L : ℝ) :
    MeasurableSet (response C i L) := by
  apply MeasurableSet.iUnion
  intro k
  exact learningRun_act_measurable C.run k i L C.horizon

theorem absent (C : StateLearning Ω N n T Λ J) (i : Fin N) {L : ℝ} (hL : 0 ≤ L)
    (upper : ∀ z ∈ C.run.good, ∀ t ∈ Icc L C.horizon,
      C.run.score z i t+C.run.error < C.run.data.reads.actionBar) :
    response C i L ⊆ C.run.goodᶜ ∧ C.run.data.μ.real (response C i L) ≤ C.run.control.failure := by
  have hs : response C i L ⊆ C.run.goodᶜ := by
    intro z hz
    rw [mem_compl_iff]
    intro hzg
    obtain ⟨k,hk⟩ := mem_iUnion.mp hz
    obtain ⟨t,he,ht⟩ := (learningRun_act_iff C.run k i L C.horizon z).mp hk
    have ha := ((C.run.schedule z).search k).attained t i he
    have hdiff := (abs_le.mp (learning_score_distance C.run.control _ C.run.output_regular
      z hzg i t ⟨hL.trans ht.1,ht.2⟩)).2
    have hq := ha.2.2
    have hguard := PracticeSequence.guard_eq (C.run.data.toPhysicalNoiseData.globalData z) t i
    rw [hguard] at hq
    split_ifs at hq with ho
    · have hu := upper z hzg t ht
      change learningScoreReference C.run.reference C.run.data.reads.output z i t+
        C.run.control.scoreError C.run.data.reads.output C.run.output_regular < _ at hu
      change learningScoreActual C.run.data.toPhysicalNoiseData C.run.data.reads.output z i t-C.run.data.reads.actionBar ≥ 0 at hq
      linarith
    · norm_num at hq
  exact ⟨hs,(measureReal_mono hs).trans (learningRun_good_spec C.run).2.2⟩

theorem recovery (R E : StateLearning Ω N n T Λ J)
    (hR : R.Contained) (huR : R.control.εu=0) (hE : E.Contained) (huE : E.control.εu=0)
    (hmu : R.run.data.μ=E.run.data.μ)
    {K : ℕ} (label : Ω → Fin K → Fin N) (center : Ω → Fin K → ℝ)
    (radius phase : Fin K → ℝ) (hr : ∀ q, 0 ≤ radius q) (hp : ∀ q, 0 ≤ phase q)
    (hl : ∀ z q, 0 ≤ center z q-radius q) (hH : ∀ z q, center z q+radius q ≤ R.horizon)
    (hout : ∀ z q, R.run.data.reads.outputs (label z q)=true)
    (before : ∀ z ∈ R.run.good, ∀ q j, R.run.data.reads.outputs j=true →
      ∀ t ∈ Ico (phase q) (center z q-radius q), R.run.score z j t+R.run.error < R.run.data.reads.actionBar)
    (winner : ∀ z ∈ R.run.good, ∀ q, R.run.data.reads.actionBar+R.run.error ≤
      R.run.score z (label z q) (center z q+radius q))
    (rivals : ∀ z ∈ R.run.good, ∀ q j, j ≠ label z q → R.run.data.reads.outputs j=true →
      ∀ t ∈ Icc (center z q-radius q) (center z q+radius q),
      R.run.score z j t+R.run.error < R.run.score z (label z q) t-R.run.error)
    (initial : ∀ h : 0<K, phase ⟨0,h⟩ ≤ 0)
    (next : ∀ z (q : Fin K) (h : q.val+1<K),
      phase ⟨q.val+1,h⟩ ≤ center z q-radius q+R.run.data.pause false ∧
      center z q+radius q+R.run.data.pause false ≤ center z ⟨q.val+1,h⟩+radius ⟨q.val+1,h⟩)
    (qtest : Fin K) (i cue context outcome : Fin N) {unpairedFrom L tR tE : ℝ}
    (hL : 0 ≤ L) (hU : unpairedFrom ≤ L) (test : ∀ z, L ≤ center z qtest-radius qtest)
    (mapped : ∀ z, label z qtest=i)
    (upper : ∀ z ∈ E.run.good, ∀ t ∈ Icc L E.horizon,
      E.run.score z i t+E.run.error < E.run.data.reads.actionBar)
    (htR : tR ∈ Icc 0 (R.horizon:ℝ)) (htE : tE ∈ Icc 0 (E.horizon:ℝ))
    (opponentR : ∀ z, mindRelation ((R.reference z).realPath tR).val i context < -R.run.control.error)
    (opponentE : ∀ z, mindRelation ((E.reference z).realPath tE).val i context < -E.run.control.error)
    (surviving : ∀ z, R.run.control.error < mindRelation ((R.reference z).realPath tR).val i cue)
    (sender : ∀ z, mindActivity ((R.reference z).realPath tR).val context+R.run.control.error <
      mindActivity ((E.reference z).realPath tE).val context-E.run.control.error)
    (unreinforced : ∀ z, ∀ t ∈ Icc unpairedFrom R.horizon,
      (R.run.data.toPhysicalNoiseData.globalData z).input t cue*
      (R.run.data.toPhysicalNoiseData.globalData z).input t outcome=0) :
    MeasurableSet (R.run.good ∩ E.run.good) ∧
    1-R.run.control.failure-E.run.control.failure ≤ R.run.data.μ.real (R.run.good ∩ E.run.good) ∧
    (∀ᵐ z ∂ R.run.data.μ, z ∈ R.run.good → R.experiment.OnOwnNoise z R.horizon) ∧
    (∀ᵐ z ∂ E.run.data.μ, z ∈ E.run.good → E.experiment.OnOwnNoise z E.horizon) ∧
    (∀ z ∈ R.run.good ∩ E.run.good,
      z ∈ response R i L ∧ z ∉ response E i L ∧
      let sR := (R.run.data.toPhysicalNoiseData.globalData z).state tR
      let sE := (E.run.data.toPhysicalNoiseData.globalData z).state tE
      mindRelation sR i context < 0 ∧ mindRelation sE i context < 0 ∧
      0 < mindRelation sR i cue ∧ mindActivity sR context < mindActivity sE context ∧
      0 < mindRelation sR i context*(mindActivity sR context-mindActivity sE context) ∧
      mindRelation sR i context*mindActivity sR context-mindRelation sE i context*mindActivity sE context=
        mindActivity sE context*(mindRelation sR i context-mindRelation sE i context)+
        mindRelation sR i context*(mindActivity sR context-mindActivity sE context) ∧
      (∀ t ∈ Icc L R.horizon, (R.run.data.toPhysicalNoiseData.globalData z).input t cue*
        (R.run.data.toPhysicalNoiseData.globalData z).input t outcome=0) ∧
      (∀ t ∈ Icc unpairedFrom R.horizon, (R.run.data.toPhysicalNoiseData.globalData z).input t cue*
        (R.run.data.toPhysicalNoiseData.globalData z).input t outcome=0)) ∧
    1-R.run.control.failure-E.run.control.failure ≤
      R.run.data.μ.real (response R i L)-E.run.data.μ.real (response E i L) := by
  have cert := PracticeSequence.records R hR huR label center radius phase hr hp hl hH hout
    before winner rivals initial next
  have ownE := E.own_tube hE huE
  have events z (hz : z ∈ R.run.good) : z ∈ response R i L := by
    have hc := cert.2.2.2 z hz qtest
    have ht := abs_le.mp hc.2
    apply mem_iUnion.mpr ⟨qtest.val,?_⟩
    exact ⟨by simpa only [mapped z] using hc.1,by linarith [test z],
      by linarith [hH z qtest]⟩
  have excluded z (hz : z ∈ E.run.good) : z ∉ response E i L :=
    fun he ↦ (absent E i hL upper).1 he hz
  have hm := cert.1.inter ownE.1
  have hj : 1-R.run.control.failure-E.run.control.failure ≤ R.run.data.μ.real (R.run.good ∩ E.run.good) := by
    have h := measureReal_union_le (μ := R.run.data.μ) R.run.goodᶜ E.run.goodᶜ
    have hc := probReal_add_probReal_compl (μ := R.run.data.μ) hm
    rw [compl_inter] at hc
    have hfR := (learningRun_good_spec R.run).2.2
    have hfE := (learningRun_good_spec E.run).2.2
    rw [← hmu] at hfE
    linarith
  refine ⟨hm,hj,cert.2.2.1,ownE.2.2.1,fun z hz ↦ ?_,?_⟩
  · have dR (c : CoordinateIndex (Fin N) n T Λ) :
        -R.run.control.error ≤ (R.run.data.toPhysicalNoiseData.globalData z).state tR c-
          ((R.reference z).realPath tR).val c ∧
        (R.run.data.toPhysicalNoiseData.globalData z).state tR c-
          ((R.reference z).realPath tR).val c ≤ R.run.control.error := by
      exact abs_le.mp (learning_state_distance R.run.control z hz.1 c tR htR)
    have dE (c : CoordinateIndex (Fin N) n T Λ) :
        -E.run.control.error ≤ (E.run.data.toPhysicalNoiseData.globalData z).state tE c-
          ((E.reference z).realPath tE).val c ∧
        (E.run.data.toPhysicalNoiseData.globalData z).state tE c-
          ((E.reference z).realPath tE).val c ≤ E.run.control.error := by
      exact abs_le.mp (learning_state_distance E.run.control z hz.2 c tE htE)
    have wR : mindRelation ((R.run.data.toPhysicalNoiseData.globalData z).state tR) i context < 0 := by
      have h := opponentR z
      dsimp only [mindRelation] at h ⊢
      linarith [(dR (.inl (i,context))).2]
    have wE : mindRelation ((E.run.data.toPhysicalNoiseData.globalData z).state tE) i context < 0 := by
      have h := opponentE z
      dsimp only [mindRelation] at h ⊢
      linarith [(dE (.inl (i,context))).2]
    have wc : 0 < mindRelation ((R.run.data.toPhysicalNoiseData.globalData z).state tR) i cue := by
      have h := surviving z
      dsimp only [mindRelation] at h ⊢
      linarith [(dR (.inl (i,cue))).1]
    have xx : mindActivity ((R.run.data.toPhysicalNoiseData.globalData z).state tR) context <
        mindActivity ((E.run.data.toPhysicalNoiseData.globalData z).state tE) context := by
      have h := sender z
      dsimp only [mindActivity] at h ⊢
      linarith [(dR (.inr (.inl context))).2,(dE (.inr (.inl context))).1]
    exact ⟨events z hz.1,excluded z hz.2,wR,wE,wc,xx,mul_pos_of_neg_of_neg wR (sub_neg.mpr xx),
      by ring,(fun t ht ↦ unreinforced z t ⟨hU.trans ht.1,ht.2⟩),unreinforced z⟩
  · have hrp := cert.2.1.trans (measureReal_mono events)
    have hep := (absent E i hL upper).2
    linarith

end
end MindFormal.ResponseRecovery
