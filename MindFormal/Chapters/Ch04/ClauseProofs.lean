import MindFormal.Chapters.Ch04.LearningWindows
import MindFormal.Chapters.Ch04.ReportCounts
import MindFormal.Chapters.Ch04.Cooperative
import MindFormal.Chapters.Ch04.ValueWrites
import MindFormal.Run.ChapterBundles
import MindFormal.Chapters.Ch05.ReadIdentifications
import MindFormal.Chapters.Ch04.RetainedMeans
import MindFormal.Chapters.Ch04.ActualEnvelopes
set_option linter.style.header false
set_option linter.style.whitespace false

/-!
The general forms of chapter 4's clause theorems, each for any case of noise meeting the
interface and on a continuing-learning reference; `Chapters/Ch04` applies each at constant
noise. Nothing here is tagged.
-/

namespace MindFormal
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal BigOperators

variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]
  {𝒩 : NoiseCase Ω (CoordinateIndex (Fin N) n T Λ) J}

/-- For any case of noise. At the constant case this theorem is
`result_04_26_clause_1`. -/
theorem result_04_26_clause_1_general (C : NoiseLearning Ω N n T Λ J 𝒩) (i : Fin N)
    (R1 : ∀ z ∈ C.run.good, ∀ t ∈ Icc 0 (C.run.horizon : ℝ),
      LearningFocusMargin C.run C.experiment.admission.attention_lipschitz z i t) :
    1 - C.run.control.failure ≤ C.run.data.μ.real {z |
      (∀ k : ℕ, (k : ℝ) * C.run.data.pause true ≤ C.run.horizon →
        ((C.run.focus z).search k).event = some ((k : ℝ) * C.run.data.pause true, i)) ∧
      ∀ t ∈ Icc 0 (C.run.horizon : ℝ),
        (C.run.data.toPhysicalNoiseData.globalData z).pulse t i = 1} := by
  refine (learningRun_good_spec C.run).2.1.trans (measureReal_mono ?_)
  intro z hz
  have h := learningRun_focus_renewal C.run _ i hz (R1 z hz)
  exact ⟨fun k hk ↦ (h.1 k hk).2, h.2⟩

/-- For any case of noise. At the constant case this theorem is
`result_04_28_clause_2`. -/
theorem result_04_28_clause_2_general (C : NoiseLearning Ω N n T Λ J 𝒩) (k : ℕ)
    (correct : Fin N) {p U : ℝ}
    (B4 : ∀ z ∈ C.run.good, LearningTargetWindow C.run z correct p U)
    (answerRelease : ∀ z ∈ C.run.good,
      p ≤ (C.run.schedule z).release k ∧ (C.run.schedule z).release k ≤ U) :
    1 - C.run.control.failure ≤ C.run.data.μ.real (C.run.act k correct p U) :=
  learningRun_window_probability C.run k correct (fun z hz ↦ (B4 z hz).margins) answerRelease

/-- 04.28 (B5): on the corridor event the answer slot's record is the window's winner, so a
different label has probability at most the failure bound. -/
theorem learningRun_other_label (C : LearningRun Ω N n T Λ J 𝒩) (k : ℕ) {winner other : Fin N}
    (hne : winner ≠ other) {p U : ℝ} (W : ∀ z ∈ C.good, LearningTargetWindow C z winner p U)
    (release : ∀ z ∈ C.good, p ≤ (C.schedule z).release k ∧ (C.schedule z).release k ≤ U) :
    C.data.μ.real {z | (C.record k z).2 = .inl other} ≤ C.control.failure := by
  refine le_trans (measureReal_mono ?_) (learningRun_good_spec C).2.2
  intro z hz hzg
  have ha := learningRun_window_at C z hzg k winner (W z hzg).margins (release z hzg)
  have h1 : (C.record k z).2 = .inl winner := ha.1
  have h2 : (C.record k z).2 = .inl other := hz
  rw [h1] at h2
  exact hne (Sum.inl_injective h2)

/-- For any case of noise. At the constant case this theorem is
`result_04_28_clause_3`. -/
theorem result_04_28_clause_3_general (S Cc : NoiseLearning Ω N n T Λ J 𝒩) (ks kc : ℕ)
    (correct wrong : Fin N) (hne : wrong ≠ correct) {ps Us pc Uc : ℝ}
    (stopB4 : ∀ z ∈ S.run.good, LearningTargetWindow S.run z correct ps Us)
    (stopRelease : ∀ z ∈ S.run.good,
      ps ≤ (S.run.schedule z).release ks ∧ (S.run.schedule z).release ks ≤ Us)
    (contB4 : ∀ z ∈ Cc.run.good, LearningTargetWindow Cc.run z wrong pc Uc)
    (contRelease : ∀ z ∈ Cc.run.good,
      pc ≤ (Cc.run.schedule z).release kc ∧ (Cc.run.schedule z).release kc ≤ Uc) :
    Cc.run.data.μ.real {z | (Cc.run.record kc z).2 = .inl correct} ≤ Cc.run.control.failure ∧
    1 - S.run.control.failure - Cc.run.control.failure ≤
      S.run.data.μ.real {z | (S.run.record ks z).2 = .inl correct} -
        Cc.run.data.μ.real {z | (Cc.run.record kc z).2 = .inl correct} := by
  have hc := learningRun_other_label Cc.run kc hne contB4 contRelease
  have hs := result_04_28_clause_2_general S ks correct stopB4 stopRelease
  have hsub : S.run.data.μ.real (S.run.act ks correct ps Us) ≤
      S.run.data.μ.real {z | (S.run.record ks z).2 = .inl correct} :=
    measureReal_mono fun z hz ↦ hz.1
  exact ⟨hc, by linarith⟩

/-- For any case of noise. At the constant case this theorem is
`result_04_24_clause_5`. -/
theorem result_04_24_clause_5_general (C : NoiseLearning Ω N n T Λ J 𝒩) (i : Fin N) :
    1 - C.run.control.failure ≤ C.run.data.μ.real {z | ∀ t ∈ Icc 0 (C.run.horizon : ℝ),
      C.run.coordinate z (.inr (.inl i)) t ≤
        max (C.run.coordinate z (.inr (.inl i)) 0)
          (1 - C.run.data.toPhysicalNoiseData.data.activity.g) +
          4 * C.run.noiseAllowance (.inr (.inl i))} := by
  refine (learningRun_good_spec C.run).2.1.trans (measureReal_mono ?_)
  intro z hz t ht
  set g := C.run.data.toPhysicalNoiseData.data.activity.g with hg
  set ν := C.run.data.toPhysicalNoiseData.data.activity.ν with hν
  have hν0 : 0 < ν := C.run.data.toPhysicalNoiseData.data.activity.ν_pos
  have hg1 : 0 ≤ 1 - g := sub_nonneg.mpr C.run.data.toPhysicalNoiseData.data.activity.g_lt_one.le
  have henv := learningRun_activity_envelope C.run hz i le_rfl ht.1 ht.2 hg1 le_rfl
    (fun s _ ↦ (assembledTarget_bounds _ _ _ _ i).2.le)
  have hb : 0 ≤ C.run.noiseAllowance (.inr (.inl i)) :=
    (abs_nonneg _).trans (learningRun_driver_bound C.run hz _ ht.2)
  have hcurve : referenceActivity ν (1 - g) (C.run.coordinate z (.inr (.inl i)) 0) (t - 0) ≤
      max (C.run.coordinate z (.inr (.inl i)) 0) (1 - g) := by
    unfold referenceActivity
    have he0 := Real.exp_pos (-ν * (t - 0))
    have he1 : Real.exp (-ν * (t - 0)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [ht.1])
    rcases le_total (C.run.coordinate z (.inr (.inl i)) 0) (1 - g) with h | h
    · rw [max_eq_right h]; nlinarith
    · rw [max_eq_left h]; nlinarith
  linarith

/-- 04.20 (R1), 04.22 (T2): interleaved practice on the continuing reference of draw z.
Practice interval m<k is [e(m+1)-h m, e(m+1)]⊆[0,H], h m≥0; on each, the cue's presence lies
in [p₋,p₊], p₋≥0, the receiver's prediction exceeds its drive by s₋≥0, the link is
nonnegative, the receiver's activity is at most a₀ and the gain at least m₋≥0; from the
checkpoint e m to practice interval m the link rises by at most g m. From W(e 0)≤w₀ the link
at e k is at most w₀-m₋d₋Σh m+Σg m, d₋=(1-β)p₋s₋-βa₀p₊≥0: the useful practice accumulates and
every gap is charged. -/
theorem learningRun_practice_episodes (C : LearningRun Ω N n T Λ J 𝒩) (z : Ω) (r c : Fin N)
    (e h g : ℕ → ℝ) (k : ℕ) {w0 pm pp sm a0 mm : ℝ}
    (hβ0 : 0 ≤ C.data.toPhysicalNoiseData.data.β) (hβ1 : C.data.toPhysicalNoiseData.data.β ≤ 1)
    (hs : ∀ m < k, 0 ≤ e (m + 1) - h m ∧ 0 ≤ h m ∧ e (m + 1) ≤ C.horizon)
    (start : C.refCoordinate z (.inl (r, c)) (e 0) ≤ w0)
    (gap : ∀ m < k, C.refCoordinate z (.inl (r, c)) (e (m + 1) - h m) ≤
      C.refCoordinate z (.inl (r, c)) (e m) + g m)
    (presence : ∀ m < k, ∀ s ∈ Icc (e (m + 1) - h m) (e (m + 1)),
      pm ≤ C.refPresence z c s ∧ C.refPresence z c s ≤ pp)
    (hpm : 0 ≤ pm) (hsm : 0 ≤ sm)
    (prediction : ∀ m < k, ∀ s ∈ Icc (e (m + 1) - h m) (e (m + 1)), C.refError z r s ≤ -sm)
    (linkSign : ∀ m < k, ∀ s ∈ Icc (e (m + 1) - h m) (e (m + 1)),
      0 ≤ C.refCoordinate z (.inl (r, c)) s)
    (receiver : ∀ m < k, ∀ s ∈ Icc (e (m + 1) - h m) (e (m + 1)), C.refAct z r s ≤ a0)
    (hmm : 0 ≤ mm)
    (gain : ∀ m < k, ∀ s ∈ Icc (e (m + 1) - h m) (e (m + 1)), mm ≤ C.refGain z s)
    (R1 : 0 ≤ (1 - C.data.toPhysicalNoiseData.data.β) * pm * sm -
      C.data.toPhysicalNoiseData.data.β * a0 * pp) :
    C.refCoordinate z (.inl (r, c)) (e k) ≤ w0 - mm * ((1 - C.data.toPhysicalNoiseData.data.β) *
      pm * sm - C.data.toPhysicalNoiseData.data.β * a0 * pp) * ∑ m ∈ Finset.range k, h m +
        ∑ m ∈ Finset.range k, g m := by
  have step : ∀ m ∈ Finset.range k, C.refCoordinate z (.inl (r, c)) (e (m + 1)) -
      C.refCoordinate z (.inl (r, c)) (e m) ≤ g m - mm * ((1 - C.data.toPhysicalNoiseData.data.β) *
        pm * sm - C.data.toPhysicalNoiseData.data.β * a0 * pp) * h m := by
    intro m hm
    have hmk := Finset.mem_range.mp hm
    obtain ⟨h0, hh, hH⟩ := hs m hmk
    have hl := learningRun_omission_loss C z r c h0 (by linarith) hH hβ0 hβ1 (presence m hmk)
      hpm hsm (prediction m hmk) (linkSign m hmk) (receiver m hmk) hmm (gain m hmk) R1
    rw [show e (m + 1) - (e (m + 1) - h m) = h m by ring] at hl
    linarith [gap m hmk]
  have hsum := Finset.sum_le_sum step
  rw [Finset.sum_range_sub (fun m ↦ C.refCoordinate z (.inl (r, c)) (e m)),
    Finset.sum_sub_distrib, ← Finset.mul_sum] at hsum
  linarith

/-- 04.23 (F1), 04.28 (B1)–(B2): study accumulated across useful intervals on the continuing
reference of draw z. Useful interval m<k is [e(m+1)-h m, e(m+1)]⊆[0,H], h m≥0; on each, the
sender's presence lies in [p₋,p₊], the receiver's activity is at least a≥0, the link is at most
w₊ with 0≤w₊<p₋, the prediction error at least -E*, E*≥0, and the gain at least m₋≥0; from
the checkpoint e m to useful interval m (the opposing intervals) the link falls by at most
g m. From W(e 0)≥w₀ the link at e k is at least w₀+m₋d₊Σh m-Σg m,
d₊=βa(p₋-w₊)-(1-β)p₊E*≥0. -/
theorem learningRun_study_episodes (C : LearningRun Ω N n T Λ J 𝒩) (z : Ω) (i c : Fin N)
    (e h g : ℕ → ℝ) (k : ℕ) {w0 pm pp a wp Es mm : ℝ}
    (hβ0 : 0 ≤ C.data.toPhysicalNoiseData.data.β) (hβ1 : C.data.toPhysicalNoiseData.data.β ≤ 1)
    (hs : ∀ m < k, 0 ≤ e (m + 1) - h m ∧ 0 ≤ h m ∧ e (m + 1) ≤ C.horizon)
    (start : w0 ≤ C.refCoordinate z (.inl (i, c)) (e 0))
    (gap : ∀ m < k, C.refCoordinate z (.inl (i, c)) (e m) - g m ≤
      C.refCoordinate z (.inl (i, c)) (e (m + 1) - h m))
    (presence : ∀ m < k, ∀ s ∈ Icc (e (m + 1) - h m) (e (m + 1)),
      pm ≤ C.refPresence z c s ∧ C.refPresence z c s ≤ pp)
    (ha : 0 ≤ a) (active : ∀ m < k, ∀ s ∈ Icc (e (m + 1) - h m) (e (m + 1)), a ≤ C.refAct z i s)
    (cap : ∀ m < k, ∀ s ∈ Icc (e (m + 1) - h m) (e (m + 1)),
      C.refCoordinate z (.inl (i, c)) s ≤ wp)
    (hwp0 : 0 ≤ wp) (hwp : wp < pm) (hEs : 0 ≤ Es)
    (prediction : ∀ m < k, ∀ s ∈ Icc (e (m + 1) - h m) (e (m + 1)), -Es ≤ C.refError z i s)
    (hmm : 0 ≤ mm)
    (gain : ∀ m < k, ∀ s ∈ Icc (e (m + 1) - h m) (e (m + 1)), mm ≤ C.refGain z s)
    (hd : 0 ≤ C.data.toPhysicalNoiseData.data.β * a * (pm - wp) -
      (1 - C.data.toPhysicalNoiseData.data.β) * pp * Es) :
    w0 + mm * (C.data.toPhysicalNoiseData.data.β * a * (pm - wp) -
      (1 - C.data.toPhysicalNoiseData.data.β) * pp * Es) * ∑ m ∈ Finset.range k, h m -
        ∑ m ∈ Finset.range k, g m ≤ C.refCoordinate z (.inl (i, c)) (e k) := by
  have step : ∀ m ∈ Finset.range k, mm * (C.data.toPhysicalNoiseData.data.β * a * (pm - wp) -
      (1 - C.data.toPhysicalNoiseData.data.β) * pp * Es) * h m - g m ≤
        C.refCoordinate z (.inl (i, c)) (e (m + 1)) - C.refCoordinate z (.inl (i, c)) (e m) := by
    intro m hm
    have hmk := Finset.mem_range.mp hm
    obtain ⟨h0, hh, hH⟩ := hs m hmk
    have hl := learningRun_binding_gain C z i c h0 (by linarith) hH hβ0 hβ1 (presence m hmk) ha
      (active m hmk) (cap m hmk) hwp0 hwp hEs (prediction m hmk) hmm (gain m hmk) hd
    rw [show e (m + 1) - (e (m + 1) - h m) = h m by ring] at hl
    linarith [gap m hmk]
  have hsum := Finset.sum_le_sum step
  rw [Finset.sum_range_sub (fun m ↦ C.refCoordinate z (.inl (i, c)) (e m)),
    Finset.sum_sub_distrib, ← Finset.mul_sum] at hsum
  linarith

/-- For any case of noise. At the constant case this theorem is
`result_04_20_clause_1`. -/
theorem result_04_20_clause_1_general (C : NoiseLearning Ω N n T Λ J 𝒩)
    (r c r' c' : Fin N) (k q : ℕ) (e h g : ℕ → ℝ)
    {a b p U w0 w0' pm pp sm a0 mm Bd B0 wF wS AF aS : ℝ} (hpa : a ≤ p) (hUb : U ≤ b)
    (hs : ∀ m < q, 0 ≤ e (m + 1) - h m ∧ 0 ≤ h m ∧ e (m + 1) ≤ C.run.horizon)
    (start : ∀ z ∈ C.run.good, C.run.refCoordinate z (.inl (r, c)) (e 0) ≤ w0 ∧
      w0' ≤ C.run.refCoordinate z (.inl (r', c')) (e 0))
    (gaps : ∀ z ∈ C.run.good, ∀ m < q, C.run.refCoordinate z (.inl (r, c)) (e (m + 1) - h m) ≤
      C.run.refCoordinate z (.inl (r, c)) (e m) + g m)
    (presence : ∀ z ∈ C.run.good, ∀ m < q, ∀ s ∈ Icc (e (m + 1) - h m) (e (m + 1)),
      pm ≤ C.run.refPresence z c s ∧ C.run.refPresence z c s ≤ pp)
    (hpm : 0 ≤ pm) (hsm : 0 ≤ sm)
    (prediction : ∀ z ∈ C.run.good, ∀ m < q, ∀ s ∈ Icc (e (m + 1) - h m) (e (m + 1)),
      C.run.refError z r s ≤ -sm)
    (linkSign : ∀ z ∈ C.run.good, ∀ m < q, ∀ s ∈ Icc (e (m + 1) - h m) (e (m + 1)),
      0 ≤ C.run.refCoordinate z (.inl (r, c)) s)
    (receiver : ∀ z ∈ C.run.good, ∀ m < q, ∀ s ∈ Icc (e (m + 1) - h m) (e (m + 1)),
      C.run.refAct z r s ≤ a0)
    (hmm : 0 ≤ mm) (gain : ∀ z ∈ C.run.good, ∀ m < q, ∀ s ∈ Icc (e (m + 1) - h m) (e (m + 1)),
      mm ≤ C.run.refGain z s)
    (R1 : 0 ≤ (1 - C.run.data.toPhysicalNoiseData.data.β) * pm * sm -
      C.run.data.toPhysicalNoiseData.data.β * a0 * pp)
    (delay : ∀ z ∈ C.run.good, ∀ s ∈ Icc a b,
      C.run.refCoordinate z (.inl (r, c)) s ≤ C.run.refCoordinate z (.inl (r, c)) (e q) + Bd)
    (comparison : ∀ z ∈ C.run.good, ∀ s ∈ Ioc p U,
      C.run.refCoordinate z (.inl (r', c')) (e 0) - B0 ≤ C.run.refCoordinate z (.inl (r', c')) s)
    (failureCue : ∀ z ∈ C.run.good, ∀ s ∈ Ioc a b, C.run.refAct z c s ≤ AF)
    (failureSide : ∀ z ∈ C.run.good, LinkedExclusion C.run z r c a b wF AF)
    (successCue : ∀ z ∈ C.run.good, ∀ s ∈ Ioc p U, aS ≤ C.run.refAct z c' s)
    (successSide : ∀ z ∈ C.run.good, LinkedWindow C.run z r' c' p U wS aS)
    (successRelease : ∀ z ∈ C.run.good,
      p ≤ (C.run.schedule z).release k ∧ (C.run.schedule z).release k ≤ U)
    (R3 : w0 - mm * ((1 - C.run.data.toPhysicalNoiseData.data.β) * pm * sm -
        C.run.data.toPhysicalNoiseData.data.β * a0 * pp) * ∑ m ∈ Finset.range q, h m +
          ∑ m ∈ Finset.range q, g m + Bd ≤ wF ∧
      wS ≤ w0' - B0) :
    1 - C.run.control.failure ≤ C.run.data.μ.real
      {z | nativeRecall C.run r' a b z ∧ ¬nativeRecall C.run r a b z} ∧
    1 - 2 * C.run.control.failure ≤ C.run.data.μ.real {z | nativeRecall C.run r' a b z} -
      C.run.data.μ.real {z | nativeRecall C.run r a b z} := by
  have hβ0 : 0 ≤ C.run.data.toPhysicalNoiseData.data.β :=
    C.experiment.admission.binding_positive.le
  have hβ1 : C.run.data.toPhysicalNoiseData.data.β ≤ 1 :=
    C.experiment.admission.binding_lt_one.le
  have hon : ∀ z ∈ C.run.good, nativeRecall C.run r' a b z ∧ ¬nativeRecall C.run r a b z := by
    intro z hz
    have hpr := learningRun_practice_episodes C.run z r c e h g q hβ0 hβ1 hs (start z hz).1
      (gaps z hz) (presence z hz) hpm hsm (prediction z hz) (linkSign z hz) (receiver z hz) hmm
      (gain z hz) R1
    have hlinkF : ∀ s ∈ Ioc a b, C.run.refCoordinate z (.inl (r, c)) s ≤ wF := fun s hs' ↦ by
      linarith [delay z hz s ⟨hs'.1.le, hs'.2⟩, R3.1]
    have hlinkS : ∀ s ∈ Ioc p U, wS ≤ C.run.refCoordinate z (.inl (r', c')) s := fun s hs' ↦ by
      linarith [comparison z hz s hs', (start z hz).2, R3.2]
    have hwin := learningRun_window_at C.run z hz k r'
      ((successSide z hz).toWindow hlinkS (successCue z hz)).margins (successRelease z hz)
    refine ⟨⟨k, hwin.1, ⟨hpa.trans hwin.2.1, hwin.2.2.trans hUb⟩⟩, ?_⟩
    rintro ⟨j, hj, hjt⟩
    exact learningRun_no_act C.run hz r ((failureSide z hz).lower_nonneg)
      ((failureSide z hz).within) (((failureSide z hz).toExclusion hlinkF
        (failureCue z hz)).below) j ⟨hj, hjt⟩
  have hgood := (learningRun_good_spec C.run).2.1
  have hcomp := (learningRun_good_spec C.run).2.2
  have h1 : C.run.data.μ.real C.run.good ≤ C.run.data.μ.real
      {z | nativeRecall C.run r' a b z ∧ ¬nativeRecall C.run r a b z} :=
    measureReal_mono fun z hz ↦ hon z hz
  have h2 : C.run.data.μ.real C.run.good ≤ C.run.data.μ.real {z | nativeRecall C.run r' a b z} :=
    measureReal_mono fun z hz ↦ (hon z hz).1
  have h3 : C.run.data.μ.real {z | nativeRecall C.run r a b z} ≤
      C.run.data.μ.real C.run.goodᶜ :=
    measureReal_mono fun z hz hzg ↦ (hon z hzg).2 hz
  exact ⟨hgood.trans h1, by linarith⟩

/-- For any case of noise. At the constant case this theorem is
`result_04_20_clause_2`. -/
theorem result_04_20_clause_2_general (C : NoiseLearning Ω N n T Λ J 𝒩)
    (r c : Fin N) (q : ℕ) (e h g : ℕ → ℝ) {a b w0 pm pp sm a0 mm Bd wF AF : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hbH : b ≤ C.run.horizon)
    (hs : ∀ m < q, 0 ≤ e (m + 1) - h m ∧ 0 ≤ h m ∧ e (m + 1) ≤ C.run.horizon)
    (start : ∀ z ∈ C.run.good, C.run.refCoordinate z (.inl (r, c)) (e 0) ≤ w0)
    (gaps : ∀ z ∈ C.run.good, ∀ m < q, C.run.refCoordinate z (.inl (r, c)) (e (m + 1) - h m) ≤
      C.run.refCoordinate z (.inl (r, c)) (e m) + g m)
    (presence : ∀ z ∈ C.run.good, ∀ m < q, ∀ s ∈ Icc (e (m + 1) - h m) (e (m + 1)),
      pm ≤ C.run.refPresence z c s ∧ C.run.refPresence z c s ≤ pp)
    (hpm : 0 ≤ pm) (hsm : 0 ≤ sm)
    (prediction : ∀ z ∈ C.run.good, ∀ m < q, ∀ s ∈ Icc (e (m + 1) - h m) (e (m + 1)),
      C.run.refError z r s ≤ -sm)
    (linkSign : ∀ z ∈ C.run.good, ∀ m < q, ∀ s ∈ Icc (e (m + 1) - h m) (e (m + 1)),
      0 ≤ C.run.refCoordinate z (.inl (r, c)) s)
    (receiver : ∀ z ∈ C.run.good, ∀ m < q, ∀ s ∈ Icc (e (m + 1) - h m) (e (m + 1)),
      C.run.refAct z r s ≤ a0)
    (hmm : 0 ≤ mm) (gain : ∀ z ∈ C.run.good, ∀ m < q, ∀ s ∈ Icc (e (m + 1) - h m) (e (m + 1)),
      mm ≤ C.run.refGain z s)
    (R1 : 0 ≤ (1 - C.run.data.toPhysicalNoiseData.data.β) * pm * sm -
      C.run.data.toPhysicalNoiseData.data.β * a0 * pp)
    (delay : ∀ z ∈ C.run.good, ∀ s ∈ Icc a b,
      C.run.refCoordinate z (.inl (r, c)) s ≤ C.run.refCoordinate z (.inl (r, c)) (e q) + Bd)
    (failureCue : ∀ z ∈ C.run.good, ∀ s ∈ Ioc a b, C.run.refAct z c s ≤ AF)
    (failureSide : ∀ z ∈ C.run.good, LinkedExclusion C.run z r c a b wF AF)
    (R3 : w0 - mm * ((1 - C.run.data.toPhysicalNoiseData.data.β) * pm * sm -
        C.run.data.toPhysicalNoiseData.data.β * a0 * pp) * ∑ m ∈ Finset.range q, h m +
          ∑ m ∈ Finset.range q, g m + Bd ≤ wF) :
    1 - C.run.control.failure ≤ C.run.data.μ.real {z |
      C.run.coordinate z (.inl (r, c)) a ≤ w0 - mm * ((1 -
        C.run.data.toPhysicalNoiseData.data.β) * pm * sm -
          C.run.data.toPhysicalNoiseData.data.β * a0 * pp) * ∑ m ∈ Finset.range q, h m +
          ∑ m ∈ Finset.range q, g m + Bd + C.run.control.error ∧
      ∀ j, z ∉ C.run.act j r a b} := by
  have hβ0 : 0 ≤ C.run.data.toPhysicalNoiseData.data.β :=
    C.experiment.admission.binding_positive.le
  have hβ1 : C.run.data.toPhysicalNoiseData.data.β ≤ 1 :=
    C.experiment.admission.binding_lt_one.le
  refine (learningRun_good_spec C.run).2.1.trans (measureReal_mono ?_)
  intro z hz
  have hpr := learningRun_practice_episodes C.run z r c e h g q hβ0 hβ1 hs (start z hz)
    (gaps z hz) (presence z hz) hpm hsm (prediction z hz) (linkSign z hz) (receiver z hz) hmm
    (gain z hz) R1
  have hd := abs_le.mp (learningRun_coordinate_distance C.run z hz (.inl (r, c)) a
    ⟨ha, hab.trans hbH⟩)
  have hlinkF : ∀ s ∈ Ioc a b, C.run.refCoordinate z (.inl (r, c)) s ≤ wF := fun s hs' ↦ by
    linarith [delay z hz s ⟨hs'.1.le, hs'.2⟩, R3]
  refine ⟨by linarith [hd.1, delay z hz a ⟨le_rfl, hab⟩], fun j ↦ ?_⟩
  exact learningRun_no_act C.run hz r ((failureSide z hz).lower_nonneg)
    ((failureSide z hz).within) (((failureSide z hz).toExclusion hlinkF (failureCue z hz)).below) j

/-- For any case of noise. At the constant case this theorem is
`result_04_22_clause_1`. -/
theorem result_04_22_clause_1_general (C : NoiseLearning Ω N n T Λ J 𝒩) (w f t : Fin N)
    (kf kt : ℕ) {p U pf Uf pt Ut x0 : ℝ} (hp : 0 ≤ p) (hU : U ≤ C.run.horizon)
    (T1a : ∀ z ∈ C.run.good, ∀ s ∈ Ioc p U, C.run.refInput z w s ≤
      C.run.data.toPhysicalNoiseData.data.activity.g /
        (1 - C.run.data.toPhysicalNoiseData.data.activity.g) * C.run.refOtherLoad z w s)
    (wordStart : ∀ z ∈ C.run.good, C.run.refAct z w p ≤ x0)
    (wordRead : ∀ z ∈ C.run.good, ∀ s ∈ Icc p U, C.run.refAct z w s ≤
      referenceActivity C.run.data.toPhysicalNoiseData.data.activity.ν 0 x0 (s - p) →
      C.run.score z w s < C.run.data.reads.actionBar - C.run.error)
    (T1bFragment : ∀ z ∈ C.run.good, LearningTargetWindow C.run z f pf Uf)
    (fragmentRelease : ∀ z ∈ C.run.good,
      pf ≤ (C.run.schedule z).release kf ∧ (C.run.schedule z).release kf ≤ Uf)
    (T1bReport : ∀ z ∈ C.run.good, LearningTargetWindow C.run z t pt Ut)
    (reportRelease : ∀ z ∈ C.run.good,
      pt ≤ (C.run.schedule z).release kt ∧ (C.run.schedule z).release kt ≤ Ut) :
    1 - C.run.control.failure ≤ C.run.data.μ.real {z | z ∈ C.run.act kf f pf Uf ∧
      z ∈ C.run.act kt t pt Ut ∧ ∀ k, z ∉ C.run.act k w p U} := by
  refine (learningRun_good_spec C.run).2.1.trans (measureReal_mono ?_)
  intro z hz
  let E : LearningExclusion C.run z w p U :=
    { lower_nonneg := hp
      within := hU
      target := 0
      start := x0
      start_ge := wordStart z hz
      target_ge := fun s hs ↦ target_le_zero_of_input _ _ _ _ w (T1a z hz s hs)
      read := wordRead z hz }
  exact ⟨learningRun_window_at C.run z hz kf f (T1bFragment z hz).margins (fragmentRelease z hz),
    learningRun_window_at C.run z hz kt t (T1bReport z hz).margins (reportRelease z hz),
    learningRun_no_act C.run hz w hp hU E.below⟩

/-- For any case of noise. At the constant case this theorem is
`result_04_22_clause_2`. -/
theorem result_04_22_clause_2_general (C : NoiseLearning Ω N n T Λ J 𝒩) (f t r m : Fin N)
    (kf kt kr : ℕ) {pf Uf pt Ut pr Ur : ℝ}
    (T1bFragment : ∀ z ∈ C.run.good, LearningTargetWindow C.run z f pf Uf)
    (fragmentRelease : ∀ z ∈ C.run.good,
      pf ≤ (C.run.schedule z).release kf ∧ (C.run.schedule z).release kf ≤ Uf)
    (T1bReport : ∀ z ∈ C.run.good, LearningTargetWindow C.run z t pt Ut)
    (reportRelease : ∀ z ∈ C.run.good,
      pt ≤ (C.run.schedule z).release kt ∧ (C.run.schedule z).release kt ≤ Ut)
    (confirmation : ∀ z ∈ C.run.good, LearningTargetWindow C.run z r pr Ur)
    (confirmationRelease : ∀ z ∈ C.run.good,
      pr ≤ (C.run.schedule z).release kr ∧ (C.run.schedule z).release kr ≤ Ur)
    (comparisonExcluded : ∀ z ∈ C.run.good, LearningExclusion C.run z m pf Uf)
    (hε : 2 * C.run.control.failure < 1) :
    0 < (1 - 2 * C.run.control.failure) /
        C.run.data.μ.real (C.run.act kt t pt Ut ∩ C.run.act kr r pr Ur) ∧
    (1 - 2 * C.run.control.failure) /
        C.run.data.μ.real (C.run.act kt t pt Ut ∩ C.run.act kr r pr Ur) ≤
      (cond C.run.data.μ (C.run.act kt t pt Ut ∩ C.run.act kr r pr Ur)).real
          (C.run.act kf f pf Uf) -
        (cond C.run.data.μ (C.run.act kt t pt Ut ∩ C.run.act kr r pr Ur)).real
          {z | ∃ k, z ∈ C.run.act k m pf Uf} := by
  set Tset := C.run.act kt t pt Ut ∩ C.run.act kr r pr Ur
  have hTm : MeasurableSet Tset :=
    (learningRun_act_measurable C.run kt t pt Ut).inter
      (learningRun_act_measurable C.run kr r pr Ur)
  have hgood := (learningRun_good_spec C.run).2.1
  have hcomp := (learningRun_good_spec C.run).2.2
  have hon : ∀ z ∈ C.run.good, z ∈ Tset ∧ z ∈ C.run.act kf f pf Uf ∧
      ¬∃ k, z ∈ C.run.act k m pf Uf := by
    intro z hz
    refine ⟨⟨learningRun_window_at C.run z hz kt t (T1bReport z hz).margins (reportRelease z hz),
      learningRun_window_at C.run z hz kr r (confirmation z hz).margins
        (confirmationRelease z hz)⟩,
      learningRun_window_at C.run z hz kf f (T1bFragment z hz).margins (fragmentRelease z hz), ?_⟩
    rintro ⟨k, hk⟩
    exact learningRun_no_act C.run hz m (comparisonExcluded z hz).lower_nonneg
      (comparisonExcluded z hz).within (comparisonExcluded z hz).below k hk
  have hT : 1 - C.run.control.failure ≤ C.run.data.μ.real Tset :=
    hgood.trans (measureReal_mono fun z hz ↦ (hon z hz).1)
  have hpos : 0 < C.run.data.μ.real Tset := by linarith
  have hA : 1 - C.run.control.failure ≤ C.run.data.μ.real (Tset ∩ C.run.act kf f pf Uf) :=
    hgood.trans (measureReal_mono fun z hz ↦ ⟨(hon z hz).1, (hon z hz).2.1⟩)
  have hB : C.run.data.μ.real (Tset ∩ {z | ∃ k, z ∈ C.run.act k m pf Uf}) ≤
      C.run.control.failure :=
    (measureReal_mono fun z hz hzg ↦ (hon z hzg).2.2 hz.2).trans hcomp
  refine ⟨div_pos (by linarith) hpos, ?_⟩
  rw [live_cond_real C.run.data.μ _ _ hTm, live_cond_real C.run.data.μ _ _ hTm, ← sub_div]
  exact div_le_div_of_nonneg_right (by linarith) hpos.le

/-- 04.23 (F1): on the continuing reference of draw z, a link i←c that starts at least w₀,
gains by (B) over study [S₀,S₁] and loses at most F per unit time on [S₁,b] stays at least
w₀+m₋d₊(S₁-S₀)-F(b-S₁) at every time of [S₁,b]. -/
theorem learningRun_study_link (C : LearningRun Ω N n T Λ J 𝒩) (z : Ω) (i c : Fin N)
    {S0 S1 b s w0 pm pp a wp Es mm F : ℝ} (hS0 : 0 ≤ S0) (hS : S0 ≤ S1) (hs1 : S1 ≤ s)
    (hsb : s ≤ b) (hbH : b ≤ C.horizon)
    (hβ0 : 0 ≤ C.data.toPhysicalNoiseData.data.β) (hβ1 : C.data.toPhysicalNoiseData.data.β ≤ 1)
    (start : w0 ≤ C.refCoordinate z (.inl (i, c)) S0)
    (presence : ∀ s ∈ Icc S0 S1, pm ≤ C.refPresence z c s ∧ C.refPresence z c s ≤ pp)
    (ha : 0 ≤ a) (active : ∀ s ∈ Icc S0 S1, a ≤ C.refAct z i s)
    (cap : ∀ s ∈ Icc S0 S1, C.refCoordinate z (.inl (i, c)) s ≤ wp)
    (hwp0 : 0 ≤ wp) (hwp : wp < pm) (hEs : 0 ≤ Es)
    (prediction : ∀ s ∈ Icc S0 S1, -Es ≤ C.refError z i s)
    (hmm : 0 ≤ mm) (gain : ∀ s ∈ Icc S0 S1, mm ≤ C.refGain z s)
    (hd : 0 ≤ C.data.toPhysicalNoiseData.data.β * a * (pm - wp) -
      (1 - C.data.toPhysicalNoiseData.data.β) * pp * Es)
    (hF : 0 ≤ F) (retention : ∀ s ∈ Icc S1 b, -F ≤ C.refDrift z s (.inl (i, c))) :
    w0 + mm * (C.data.toPhysicalNoiseData.data.β * a * (pm - wp) -
      (1 - C.data.toPhysicalNoiseData.data.β) * pp * Es) * (S1 - S0) - F * (b - S1) ≤
      C.refCoordinate z (.inl (i, c)) s := by
  have hg := learningRun_binding_gain C z i c hS0 hS (hs1.trans (hsb.trans hbH)) hβ0 hβ1 presence
    ha active cap hwp0 hwp hEs prediction hmm gain hd
  have hr := learningRun_relation_lower C z i c (hS0.trans hS) hs1 (hsb.trans hbH)
    fun u hu ↦ retention u ⟨hu.1, hu.2.trans hsb⟩
  nlinarith

/-- 04.23 (F1): on the continuing reference of draw z, a link that starts at most w₀ at time
zero and whose complete drift is at most F≥0 on [0,b] stays at most w₀+Fb on [0,b]. -/
theorem learningRun_budget_link (C : LearningRun Ω N n T Λ J 𝒩) (z : Ω) (i c : Fin N)
    {b s w0 F : ℝ} (hs0 : 0 ≤ s) (hsb : s ≤ b) (hbH : b ≤ C.horizon)
    (start : C.refCoordinate z (.inl (i, c)) 0 ≤ w0) (hF : 0 ≤ F)
    (budget : ∀ s ∈ Icc 0 b, C.refDrift z s (.inl (i, c)) ≤ F) :
    C.refCoordinate z (.inl (i, c)) s ≤ w0 + F * b := by
  have h := learningRun_relation_upper C z i c le_rfl hs0 (hsb.trans hbH)
    fun u hu ↦ budget u ⟨hu.1, hu.2.trans hsb⟩
  nlinarith

/-- For any case of noise. At the constant case this theorem is
`result_04_23_clause_1`. -/
theorem result_04_23_clause_1_general (L Nl : NoiseLearning Ω N n T Λ J 𝒩) (l c : Fin N)
    (k q : ℕ) (e h g : ℕ → ℝ) {a b p U a' b' w0 w0' pm pp xl wp Es mm F F' wS wF aS AF : ℝ}
    (hap : a ≤ p) (hUb : U ≤ b)
    (hs : ∀ m < q, 0 ≤ e (m + 1) - h m ∧ 0 ≤ h m ∧ e (m + 1) ≤ L.run.horizon)
    (listStart : ∀ z ∈ L.run.good, w0 ≤ L.run.refCoordinate z (.inl (l, c)) (e 0))
    (opposing : ∀ z ∈ L.run.good, ∀ m < q, L.run.refCoordinate z (.inl (l, c)) (e m) - g m ≤
      L.run.refCoordinate z (.inl (l, c)) (e (m + 1) - h m))
    (presence : ∀ z ∈ L.run.good, ∀ m < q, ∀ s ∈ Icc (e (m + 1) - h m) (e (m + 1)),
      pm ≤ L.run.refPresence z c s ∧ L.run.refPresence z c s ≤ pp)
    (hxl : 0 ≤ xl) (lureActive : ∀ z ∈ L.run.good, ∀ m < q,
      ∀ s ∈ Icc (e (m + 1) - h m) (e (m + 1)), xl ≤ L.run.refAct z l s)
    (linkCap : ∀ z ∈ L.run.good, ∀ m < q, ∀ s ∈ Icc (e (m + 1) - h m) (e (m + 1)),
      L.run.refCoordinate z (.inl (l, c)) s ≤ wp)
    (hwp0 : 0 ≤ wp) (hwp : wp < pm) (hEs : 0 ≤ Es)
    (prediction : ∀ z ∈ L.run.good, ∀ m < q, ∀ s ∈ Icc (e (m + 1) - h m) (e (m + 1)),
      -Es ≤ L.run.refError z l s)
    (hmm : 0 ≤ mm) (gain : ∀ z ∈ L.run.good, ∀ m < q, ∀ s ∈ Icc (e (m + 1) - h m) (e (m + 1)),
      mm ≤ L.run.refGain z s)
    (F1 : 0 ≤ L.run.data.toPhysicalNoiseData.data.β * xl * (pm - wp) -
      (1 - L.run.data.toPhysicalNoiseData.data.β) * pp * Es)
    (listRetention : ∀ z ∈ L.run.good, ∀ s ∈ Ioc p U,
      L.run.refCoordinate z (.inl (l, c)) (e q) - F ≤ L.run.refCoordinate z (.inl (l, c)) s)
    (recallCue : ∀ z ∈ L.run.good, ∀ s ∈ Ioc p U, aS ≤ L.run.refAct z c s)
    (recallSide : ∀ z ∈ L.run.good, LinkedWindow L.run z l c p U wS aS)
    (recallRelease : ∀ z ∈ L.run.good,
      p ≤ (L.run.schedule z).release k ∧ (L.run.schedule z).release k ≤ U)
    (listMargin : wS ≤ w0 + mm * (L.run.data.toPhysicalNoiseData.data.β * xl * (pm - wp) -
      (1 - L.run.data.toPhysicalNoiseData.data.β) * pp * Es) * ∑ m ∈ Finset.range q, h m -
        ∑ m ∈ Finset.range q, g m - F)
    (noListStart : ∀ z ∈ Nl.run.good, Nl.run.refCoordinate z (.inl (l, c)) 0 ≤ w0')
    (hF' : 0 ≤ F') (noListBudget : ∀ z ∈ Nl.run.good, ∀ s ∈ Icc 0 b',
      Nl.run.refDrift z s (.inl (l, c)) ≤ F')
    (noRecallCue : ∀ z ∈ Nl.run.good, ∀ s ∈ Ioc a' b', Nl.run.refAct z c s ≤ AF)
    (noRecallSide : ∀ z ∈ Nl.run.good, LinkedExclusion Nl.run z l c a' b' wF AF)
    (noListMargin : w0' + F' * b' ≤ wF) :
    1 - L.run.control.failure - Nl.run.control.failure ≤
      L.run.data.μ.real {z | nativeRecall L.run l a b z} -
        Nl.run.data.μ.real {z | nativeRecall Nl.run l a' b' z} := by
  have hβ0 : 0 ≤ L.run.data.toPhysicalNoiseData.data.β :=
    L.experiment.admission.binding_positive.le
  have hβ1 : L.run.data.toPhysicalNoiseData.data.β ≤ 1 :=
    L.experiment.admission.binding_lt_one.le
  have hL : L.run.good ⊆ {z | nativeRecall L.run l a b z} := by
    intro z hz
    have hst := learningRun_study_episodes L.run z l c e h g q hβ0 hβ1 hs (listStart z hz)
      (opposing z hz) (presence z hz) hxl (lureActive z hz) (linkCap z hz) hwp0 hwp hEs
      (prediction z hz) hmm (gain z hz) F1
    have hlink : ∀ s ∈ Ioc p U, wS ≤ L.run.refCoordinate z (.inl (l, c)) s := fun s hs' ↦ by
      linarith [listRetention z hz s hs']
    have hw := learningRun_window_at L.run z hz k l
      ((recallSide z hz).toWindow hlink (recallCue z hz)).margins (recallRelease z hz)
    exact ⟨k, hw.1, hap.trans hw.2.1, hw.2.2.trans hUb⟩
  have hN : {z | nativeRecall Nl.run l a' b' z} ⊆ Nl.run.goodᶜ := by
    intro z hz hzg
    obtain ⟨j, hj⟩ := hz
    have E := noRecallSide z hzg
    have hlink : ∀ s ∈ Ioc a' b', Nl.run.refCoordinate z (.inl (l, c)) s ≤ wF := fun s hs ↦
      (learningRun_budget_link Nl.run z l c (E.lower_nonneg.trans hs.1.le) hs.2 E.within
        (noListStart z hzg) hF' (noListBudget z hzg)).trans noListMargin
    exact learningRun_no_act Nl.run hzg l E.lower_nonneg E.within
      (E.toExclusion hlink (noRecallCue z hzg)).below j hj
  have h1 := (learningRun_good_spec L.run).2.1.trans (measureReal_mono hL)
  have h2 := (measureReal_mono hN).trans (learningRun_good_spec Nl.run).2.2
  linarith

/-- For any case of noise. At the constant case this theorem is
`result_04_23_clause_2`. -/
theorem result_04_23_clause_2_general (L Nl : NoiseLearning Ω N n T Λ J 𝒩) (l c o : Fin N)
    (k q : ℕ) (e h g : ℕ → ℝ) {p0 p U a' b' w0 w0' pm pp xc wp Es mm F F' wc wc' al Al Bc Bc' Sc
      Sc' zc zc' wT wT' : ℝ}
    (hp00 : 0 ≤ p0) (hp0p : p0 ≤ p) (hUH : U ≤ L.run.horizon)
    (hs : ∀ m < q, 0 ≤ e (m + 1) - h m ∧ 0 ≤ h m ∧ e (m + 1) ≤ L.run.horizon)
    (listStart : ∀ z ∈ L.run.good, w0 ≤ L.run.refCoordinate z (.inl (c, l)) (e 0))
    (opposing : ∀ z ∈ L.run.good, ∀ m < q, L.run.refCoordinate z (.inl (c, l)) (e m) - g m ≤
      L.run.refCoordinate z (.inl (c, l)) (e (m + 1) - h m))
    (presence : ∀ z ∈ L.run.good, ∀ m < q, ∀ s ∈ Icc (e (m + 1) - h m) (e (m + 1)),
      pm ≤ L.run.refPresence z l s ∧ L.run.refPresence z l s ≤ pp)
    (hxc : 0 ≤ xc) (contextActive : ∀ z ∈ L.run.good, ∀ m < q,
      ∀ s ∈ Icc (e (m + 1) - h m) (e (m + 1)), xc ≤ L.run.refAct z c s)
    (linkCap : ∀ z ∈ L.run.good, ∀ m < q, ∀ s ∈ Icc (e (m + 1) - h m) (e (m + 1)),
      L.run.refCoordinate z (.inl (c, l)) s ≤ wp)
    (hwp0 : 0 ≤ wp) (hwp : wp < pm) (hEs : 0 ≤ Es)
    (prediction : ∀ z ∈ L.run.good, ∀ m < q, ∀ s ∈ Icc (e (m + 1) - h m) (e (m + 1)),
      -Es ≤ L.run.refError z c s)
    (hmm : 0 ≤ mm) (gain : ∀ z ∈ L.run.good, ∀ m < q, ∀ s ∈ Icc (e (m + 1) - h m) (e (m + 1)),
      mm ≤ L.run.refGain z s)
    (F1 : 0 ≤ L.run.data.toPhysicalNoiseData.data.β * xc * (pm - wp) -
      (1 - L.run.data.toPhysicalNoiseData.data.β) * pp * Es)
    (listRetention : ∀ z ∈ L.run.good, ∀ s ∈ Ioc p0 U,
      L.run.refCoordinate z (.inl (c, l)) (e q) - F ≤ L.run.refCoordinate z (.inl (c, l)) s)
    (hwc : 0 ≤ wc) (listMargin : wc ≤ w0 + mm * (L.run.data.toPhysicalNoiseData.data.β * xc *
      (pm - wp) - (1 - L.run.data.toPhysicalNoiseData.data.β) * pp * Es) *
        ∑ m ∈ Finset.range q, h m - ∑ m ∈ Finset.range q, g m - F)
    (hal : 0 ≤ al) (probeWord : ∀ z ∈ L.run.good, ∀ s ∈ Ioc p0 U, al ≤ L.run.refAct z l s)
    (probeRest : ∀ z ∈ L.run.good, ∀ s ∈ Ioc p0 U, Bc ≤ L.run.refOtherInput z c l s)
    (probeLoad : ∀ z ∈ L.run.good, ∀ s ∈ Ioc p0 U, L.run.refOtherLoad z c s ≤ Sc)
    (contextStart : ∀ z ∈ L.run.good, zc ≤ L.run.refAct z c p0)
    (contextRise : zc ≤ max (L.run.data.toPhysicalNoiseData.data.transform.ψ (wc * al + Bc) /
      (L.run.data.toPhysicalNoiseData.data.transform.ψ (wc * al + Bc) + Sc) -
        L.run.data.toPhysicalNoiseData.data.activity.g) 0)
    (taskRoute : ∀ z ∈ L.run.good, ∀ s ∈ Ioc p U, wT ≤ L.run.refCoordinate z (.inl (o, c)) s)
    (oldSide : ∀ z ∈ L.run.good, LinkedWindow L.run z o c p U wT
      (referenceActivity L.run.data.toPhysicalNoiseData.data.activity.ν
        (max (L.run.data.toPhysicalNoiseData.data.transform.ψ (wc * al + Bc) /
          (L.run.data.toPhysicalNoiseData.data.transform.ψ (wc * al + Bc) + Sc) -
            L.run.data.toPhysicalNoiseData.data.activity.g) 0) zc (p - p0)))
    (oldRelease : ∀ z ∈ L.run.good,
      p ≤ (L.run.schedule z).release k ∧ (L.run.schedule z).release k ≤ U)
    (noListStart : ∀ z ∈ Nl.run.good, Nl.run.refCoordinate z (.inl (c, l)) 0 ≤ w0')
    (hF' : 0 ≤ F') (noListBudget : ∀ z ∈ Nl.run.good, ∀ s ∈ Icc 0 b',
      Nl.run.refDrift z s (.inl (c, l)) ≤ F')
    (hwc' : 0 ≤ wc') (noListMargin : w0' + F' * b' ≤ wc')
    (noProbeWord : ∀ z ∈ Nl.run.good, ∀ s ∈ Ioc a' b', Nl.run.refAct z l s ≤ Al)
    (noProbeRest : ∀ z ∈ Nl.run.good, ∀ s ∈ Ioc a' b', Nl.run.refOtherInput z c l s ≤ Bc')
    (hSc' : 0 < Sc')
    (noProbeLoad : ∀ z ∈ Nl.run.good, ∀ s ∈ Ioc a' b', Sc' ≤ Nl.run.refOtherLoad z c s)
    (noContextStart : ∀ z ∈ Nl.run.good, Nl.run.refAct z c a' ≤ zc')
    (noTaskRoute : ∀ z ∈ Nl.run.good, ∀ s ∈ Ioc a' b',
      Nl.run.refCoordinate z (.inl (o, c)) s ≤ wT')
    (noOldSide : ∀ z ∈ Nl.run.good, LinkedExclusion Nl.run z o c a' b' wT'
      (max zc' (max (Nl.run.data.toPhysicalNoiseData.data.transform.ψ (wc' * Al + Bc') /
        (Nl.run.data.toPhysicalNoiseData.data.transform.ψ (wc' * Al + Bc') + Sc') -
          Nl.run.data.toPhysicalNoiseData.data.activity.g) 0))) :
    1 - L.run.control.failure - Nl.run.control.failure ≤
      L.run.data.μ.real {z | nativeRecall L.run o p U z} -
        Nl.run.data.μ.real {z | nativeRecall Nl.run o a' b' z} := by
  have hβ0 : 0 ≤ L.run.data.toPhysicalNoiseData.data.β :=
    L.experiment.admission.binding_positive.le
  have hβ1 : L.run.data.toPhysicalNoiseData.data.β ≤ 1 :=
    L.experiment.admission.binding_lt_one.le
  have hν := L.run.data.toPhysicalNoiseData.data.activity.ν_pos
  have hL : L.run.good ⊆ {z | nativeRecall L.run o p U z} := by
    intro z hz
    have hst := learningRun_study_episodes L.run z c l e h g q hβ0 hβ1 hs (listStart z hz)
      (opposing z hz) (presence z hz) hxc (contextActive z hz) (linkCap z hz) hwp0 hwp hEs
      (prediction z hz) hmm (gain z hz) F1
    have hlink : ∀ s ∈ Ioc p0 U, wc ≤ L.run.refCoordinate z (.inl (c, l)) s := fun s hs' ↦ by
      linarith [listRetention z hz s hs']
    have hcue : ∀ s ∈ Ioc p U, referenceActivity L.run.data.toPhysicalNoiseData.data.activity.ν
        (max (L.run.data.toPhysicalNoiseData.data.transform.ψ (wc * al + Bc) /
          (L.run.data.toPhysicalNoiseData.data.transform.ψ (wc * al + Bc) + Sc) -
            L.run.data.toPhysicalNoiseData.data.activity.g) 0) zc (p - p0) ≤
        L.run.refAct z c s := fun s hs ↦
      (referenceActivity_time_mono hν.le contextRise (by linarith [hs.1])).trans
        (learningRun_linked_rise L.run z c l hp00
          (hp0p.trans hs.1.le) (hs.2.trans hUH) hwc hal (contextStart z hz)
          (fun u hu ↦ hlink u ⟨hu.1, hu.2.trans hs.2⟩)
          (fun u hu ↦ probeWord z hz u ⟨hu.1, hu.2.trans hs.2⟩)
          (fun u hu ↦ probeRest z hz u ⟨hu.1, hu.2.trans hs.2⟩)
          (fun u hu ↦ probeLoad z hz u ⟨hu.1, hu.2.trans hs.2⟩))
    have hw := learningRun_window_at L.run z hz k o
      ((oldSide z hz).toWindow (taskRoute z hz) hcue).margins (oldRelease z hz)
    exact ⟨k, hw.1, hw.2⟩
  have hN : {z | nativeRecall Nl.run o a' b' z} ⊆ Nl.run.goodᶜ := by
    intro z hz hzg
    obtain ⟨j, hj⟩ := hz
    have E := noOldSide z hzg
    have hν' := Nl.run.data.toPhysicalNoiseData.data.activity.ν_pos
    have hlink : ∀ s ∈ Ioc a' b', Nl.run.refCoordinate z (.inl (c, l)) s ≤ wc' := fun s hs ↦
      (learningRun_budget_link Nl.run z c l (E.lower_nonneg.trans hs.1.le) hs.2 E.within
        (noListStart z hzg) hF' (noListBudget z hzg)).trans noListMargin
    have hcue : ∀ s ∈ Ioc a' b', Nl.run.refAct z c s ≤ max zc'
        (max (Nl.run.data.toPhysicalNoiseData.data.transform.ψ (wc' * Al + Bc') /
          (Nl.run.data.toPhysicalNoiseData.data.transform.ψ (wc' * Al + Bc') + Sc') -
            Nl.run.data.toPhysicalNoiseData.data.activity.g) 0) := fun s hs ↦
      (learningRun_linked_fall Nl.run z c l E.lower_nonneg hs.1.le (hs.2.trans E.within) hwc'
        hSc' (noContextStart z hzg) (fun u hu ↦ hlink u ⟨hu.1, hu.2.trans hs.2⟩)
        (fun u hu ↦ noProbeWord z hzg u ⟨hu.1, hu.2.trans hs.2⟩)
        (fun u hu ↦ noProbeRest z hzg u ⟨hu.1, hu.2.trans hs.2⟩)
        (fun u hu ↦ noProbeLoad z hzg u ⟨hu.1, hu.2.trans hs.2⟩)).trans
        (referenceActivity_le_max hν'.le (by linarith [hs.1]))
    exact learningRun_no_act Nl.run hzg o E.lower_nonneg E.within
      (E.toExclusion (noTaskRoute z hzg) hcue).below j hj
  have h1 := (learningRun_good_spec L.run).2.1.trans (measureReal_mono hL)
  have h2 := (measureReal_mono hN).trans (learningRun_good_spec Nl.run).2.2
  linarith

/-- For any case of noise. At the constant case this theorem is
`result_04_33_clause_8`. -/
theorem result_04_33_clause_8_general (S Cc : NoiseLearning Ω N n T Λ J 𝒩)
    (wrong right cue : Fin N) (hne : wrong ≠ right) (ks kc : ℕ)
    {s t ps Us pc Uc finish : ℝ} (hs : s ∈ Icc 0 (Cc.run.horizon : ℝ))
    (ht : t ∈ Icc 0 (Cc.run.horizon : ℝ))
    (leadMargins : ∀ z ∈ Cc.run.good,
      4 * Cc.run.control.error < (Cc.run.refAct z wrong t - Cc.run.refAct z right t) -
        (Cc.run.refAct z wrong s - Cc.run.refAct z right s) ∧
      4 * Cc.run.control.error <
        (Cc.run.refCoordinate z (.inl (wrong, cue)) t -
          Cc.run.refCoordinate z (.inl (right, cue)) t) -
        (Cc.run.refCoordinate z (.inl (wrong, cue)) s -
          Cc.run.refCoordinate z (.inl (right, cue)) s))
    (contAnswer : ∀ z ∈ Cc.run.good, LearningTargetWindow Cc.run z wrong pc Uc)
    (contRelease : ∀ z ∈ Cc.run.good,
      pc ≤ (Cc.run.schedule z).release kc ∧ (Cc.run.schedule z).release kc ≤ Uc)
    (stopAnswer : ∀ z ∈ S.run.good, LearningTargetWindow S.run z right ps Us)
    (stopRelease : ∀ z ∈ S.run.good,
      ps ≤ (S.run.schedule z).release ks ∧ (S.run.schedule z).release ks ≤ Us)
    (returnsEnd : ∀ z ∈ Cc.run.good, ∀ u ∈ Icc finish (Cc.run.horizon : ℝ),
      Cc.run.refAttention z wrong u < Cc.run.data.reads.attentionBar -
        Cc.run.control.scoreError _ Cc.experiment.admission.attention_lipschitz) :
    1 - Cc.run.control.failure ≤ Cc.run.data.μ.real {z |
      Cc.run.coordinate z (.inr (.inl wrong)) s - Cc.run.coordinate z (.inr (.inl right)) s <
        Cc.run.coordinate z (.inr (.inl wrong)) t - Cc.run.coordinate z (.inr (.inl right)) t ∧
      Cc.run.coordinate z (.inl (wrong, cue)) s - Cc.run.coordinate z (.inl (right, cue)) s <
        Cc.run.coordinate z (.inl (wrong, cue)) t - Cc.run.coordinate z (.inl (right, cue)) t ∧
      z ∈ Cc.run.act kc wrong pc Uc ∧
      (∀ j u, finish ≤ u → ((Cc.run.focus z).search j).event ≠ some (u, wrong)) ∧
      ∀ u ∈ Icc 0 (Cc.run.horizon : ℝ), finish + Cc.run.data.pause true ≤ u →
        (Cc.run.data.toPhysicalNoiseData.globalData z).pulse u wrong = 0} ∧
    1 - S.run.control.failure ≤ S.run.data.μ.real (S.run.act ks right ps Us) ∧
    Cc.run.data.μ.real {z | (Cc.run.record kc z).2 = .inl right} ≤ Cc.run.control.failure ∧
    1 - S.run.control.failure - Cc.run.control.failure ≤
      S.run.data.μ.real {z | (S.run.record ks z).2 = .inl right} -
        Cc.run.data.μ.real {z | (Cc.run.record kc z).2 = .inl right} := by
  have hx := learningRun_lead_growth Cc.run (.inr (.inl wrong)) (.inr (.inl right)) hs ht
    fun z hz ↦ (leadMargins z hz).1
  have hw := learningRun_lead_growth Cc.run (.inl (wrong, cue)) (.inl (right, cue)) hs ht
    fun z hz ↦ (leadMargins z hz).2
  refine ⟨(learningRun_good_spec Cc.run).2.1.trans (measureReal_mono fun z hz ↦
    ⟨hx z hz, hw z hz,
      learningRun_window_at Cc.run z hz kc wrong (contAnswer z hz).margins (contRelease z hz),
      learningRun_focus_excluded Cc.run _ wrong returnsEnd z hz,
      learningRun_focus_pulse_end Cc.run _ wrong returnsEnd z hz⟩), ?_⟩
  have h3 := result_04_28_clause_3_general S Cc ks kc right wrong hne stopAnswer stopRelease
    contAnswer contRelease
  exact ⟨result_04_28_clause_2_general S ks right stopAnswer stopRelease, h3⟩

/-- For any case of noise. At the constant case this theorem is
`result_04_33_clause_7`. -/
theorem result_04_33_clause_7_general (C : NoiseLearning Ω N n T Λ J 𝒩) (i j : Fin N)
    {s0 s1 ecut Ipred Irest Pm Tcut xm xp Cm Cp Wm mm : ℝ}
    (h0 : 0 ≤ s0) (h01 : s0 ≤ s1) (h1 : s1 ≤ C.run.horizon)
    (driveCap : ∀ z ∈ C.run.good, ∀ s ∈ Icc s0 s1, C.run.refDrive z i s ≤ ecut)
    (activityBand : ∀ z ∈ C.run.good, ∀ s ∈ Icc s0 s1,
      xm ≤ C.run.refAct z i s ∧ C.run.refAct z i s ≤ xp)
    (presenceBand : ∀ z ∈ C.run.good, ∀ s ∈ Icc s0 s1,
      Cm ≤ C.run.refPresence z j s ∧ C.run.refPresence z j s ≤ Cp) (hCm : 0 ≤ Cm)
    (linkFloor : ∀ z ∈ C.run.good, ∀ s ∈ Icc s0 s1, Wm ≤ C.run.refCoordinate z (.inl (i, j)) s)
    (prediction : ∀ z ∈ C.run.good, ∀ s ∈ Icc s0 s1, Ipred ≤ C.run.refPrediction z i s)
    (rest : ∀ z ∈ C.run.good, ∀ s ∈ Icc s0 s1, C.run.refNondrive z i s ≤ Irest)
    (load : ∀ z ∈ C.run.good, ∀ s ∈ Icc s0 s1, Pm ≤ C.run.refOtherLoad z i s)
    (hT0 : 0 ≤ Tcut) (hTx : Tcut < xm)
    (hgT : C.run.data.toPhysicalNoiseData.data.activity.g + Tcut < 1)
    (TC11target : C.run.data.toPhysicalNoiseData.data.transform.ψ (ecut + Irest) ≤
      (C.run.data.toPhysicalNoiseData.data.activity.g + Tcut) /
        (1 - (C.run.data.toPhysicalNoiseData.data.activity.g + Tcut)) * Pm)
    (hcut : ecut < Ipred)
    (TC11link : 0 < (1 - C.run.data.toPhysicalNoiseData.data.β) * Cm * (Ipred - ecut) -
      C.run.data.toPhysicalNoiseData.data.β * xp * max (Cp - Wm) 0)
    (hmm : 0 < mm) (gain : ∀ z ∈ C.run.good, ∀ s ∈ Icc s0 s1, mm ≤ C.run.refGain z s)
    (activityMargin : 2 * C.run.control.error < (xm - Tcut) *
      (1 - Real.exp (-C.run.data.toPhysicalNoiseData.data.activity.ν * (s1 - s0))))
    (linkMargin : 2 * C.run.control.error <
      mm * ((1 - C.run.data.toPhysicalNoiseData.data.β) * Cm * (Ipred - ecut) -
        C.run.data.toPhysicalNoiseData.data.β * xp * max (Cp - Wm) 0) * (s1 - s0)) :
    (∀ z ∈ C.run.good, ∀ s ∈ Icc s0 s1,
      C.run.refDrift z s (.inr (.inl i)) ≤
        -(C.run.data.toPhysicalNoiseData.data.activity.ν * (xm - Tcut)) ∧
      C.run.refDrift z s (.inl (i, j)) ≤
        -(mm * ((1 - C.run.data.toPhysicalNoiseData.data.β) * Cm * (Ipred - ecut) -
          C.run.data.toPhysicalNoiseData.data.β * xp * max (Cp - Wm) 0))) ∧
    1 - C.run.control.failure ≤ C.run.data.μ.real {z |
      C.run.coordinate z (.inr (.inl i)) s1 < C.run.coordinate z (.inr (.inl i)) s0 ∧
      C.run.coordinate z (.inl (i, j)) s1 < C.run.coordinate z (.inl (i, j)) s0} := by
  have hβ0 : 0 ≤ C.run.data.toPhysicalNoiseData.data.β :=
    C.experiment.admission.binding_positive.le
  have hβ1 : C.run.data.toPhysicalNoiseData.data.β ≤ 1 :=
    C.experiment.admission.binding_lt_one.le
  have hν := C.run.data.toPhysicalNoiseData.data.activity.ν_pos
  have htarget : ∀ z ∈ C.run.good, ∀ s ∈ Icc s0 s1, (C.run.reference z).target i s ≤ Tcut :=
    fun z hz s hs ↦ target_le_of_drive_cap _ _ _ _ i (driveCap z hz s hs) (rest z hz s hs)
      (load z hz s hs) hT0 hgT TC11target
  have hrates : ∀ z ∈ C.run.good, ∀ s ∈ Icc s0 s1,
      C.run.refDrift z s (.inr (.inl i)) ≤
        -(C.run.data.toPhysicalNoiseData.data.activity.ν * (xm - Tcut)) ∧
      C.run.refDrift z s (.inl (i, j)) ≤
        -(mm * ((1 - C.run.data.toPhysicalNoiseData.data.β) * Cm * (Ipred - ecut) -
          C.run.data.toPhysicalNoiseData.data.β * xp * max (Cp - Wm) 0)) := by
    intro z hz s hs
    constructor
    · have hd : C.run.refDrift z s (.inr (.inl i)) =
          C.run.data.toPhysicalNoiseData.data.activity.ν *
            ((C.run.reference z).target i s - C.run.refAct z i s) := rfl
      rw [hd]
      have := htarget z hz s hs
      have := (activityBand z hz s hs).1
      nlinarith
    · exact cessation_drift_upper _ _ _ _ i j hβ0 hβ1 (driveCap z hz s hs) (prediction z hz s hs)
        hcut (presenceBand z hz s hs).1 (presenceBand z hz s hs).2 hCm (linkFloor z hz s hs)
        (learningRun_refAct_nonneg C.run z i s) (activityBand z hz s hs).2 hmm (gain z hz s hs)
        TC11link
  refine ⟨hrates, (learningRun_good_spec C.run).2.1.trans (measureReal_mono ?_)⟩
  intro z hz
  have hs0 : s0 ∈ Icc 0 (C.run.horizon : ℝ) := ⟨h0, h01.trans h1⟩
  have hs1 : s1 ∈ Icc 0 (C.run.horizon : ℝ) := ⟨h0.trans h01, h1⟩
  have hx0 := abs_le.mp (learningRun_coordinate_distance C.run z hz (.inr (.inl i)) s0 hs0)
  have hx1 := abs_le.mp (learningRun_coordinate_distance C.run z hz (.inr (.inl i)) s1 hs1)
  have hw0 := abs_le.mp (learningRun_coordinate_distance C.run z hz (.inl (i, j)) s0 hs0)
  have hw1 := abs_le.mp (learningRun_coordinate_distance C.run z hz (.inl (i, j)) s1 hs1)
  have hheld := learningRun_refAct_upper C.run z i h0 h01 h1 le_rfl
    fun s hs ↦ htarget z hz s ⟨hs.1.le, hs.2⟩
  have hlink := learningRun_relation_upper C.run z i j h0 h01 h1 fun s hs ↦ (hrates z hz s hs).2
  have hstart := (activityBand z hz s0 ⟨le_rfl, h01⟩).1
  have he1 : Real.exp (-C.run.data.toPhysicalNoiseData.data.activity.ν * (s1 - s0)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith)
  unfold referenceActivity at hheld
  unfold LearningRun.refAct at hheld hstart
  constructor
  · nlinarith
  · nlinarith

/-- For any case of noise. At the constant case this theorem is
`result_04_24_clause_6`. -/
theorem result_04_24_clause_6_general (C : NoiseLearning Ω N n T Λ J 𝒩) (i j : Fin N)
    {Am Fp : ℝ} (hAm : 0 < Am) (hFp : 0 ≤ Fp)
    (Nloss : ∀ z ∈ C.run.good, ∀ s ∈ Icc 0 (C.run.horizon : ℝ),
      Am ≤ actualLoss (C.run.data.toPhysicalNoiseData.globalData z) i j s)
    (Nforcing : ∀ z ∈ C.run.good, ∀ s ∈ Icc 0 (C.run.horizon : ℝ),
      actualForcing (C.run.data.toPhysicalNoiseData.globalData z) i j s ≤ Fp) :
    1 - C.run.control.failure ≤ C.run.data.μ.real {z | ∀ t ∈ Icc 0 (C.run.horizon : ℝ),
      C.run.coordinate z (.inl (i, j)) t ≤
        max (C.run.coordinate z (.inl (i, j)) 0) 0 * Real.exp (-Am * t) +
          Fp / Am * (1 - Real.exp (-Am * t)) + 2 * C.run.noiseAllowance (.inl (i, j)) ∧
      C.run.coordinate z (.inl (i, j)) t ≤
        max (C.run.coordinate z (.inl (i, j)) 0) (Fp / Am) +
          2 * C.run.noiseAllowance (.inl (i, j))} := by
  refine (learningRun_good_spec C.run).2.1.trans (measureReal_mono ?_)
  intro z hz t ht
  have h1 := learningRun_relation_ceiling C.run hz i j ht.1 ht.2 hAm hFp
    (fun s hs ↦ Nloss z hz s ⟨hs.1, hs.2.trans ht.2⟩)
    (fun s hs ↦ Nforcing z hz s ⟨hs.1, hs.2.trans ht.2⟩)
  refine ⟨h1, ?_⟩
  have he0 := Real.exp_pos (-Am * t)
  have he1 : Real.exp (-Am * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [ht.1])
  have hK : 0 ≤ Fp / Am := div_nonneg hFp hAm.le
  have hm1 : max (C.run.coordinate z (.inl (i, j)) 0) 0 ≤
      max (C.run.coordinate z (.inl (i, j)) 0) (Fp / Am) :=
    max_le_max le_rfl hK
  have hm2 := le_max_right (C.run.coordinate z (.inl (i, j)) 0) (Fp / Am)
  have hconv : max (C.run.coordinate z (.inl (i, j)) 0) 0 * Real.exp (-Am * t) +
      Fp / Am * (1 - Real.exp (-Am * t)) ≤ max (C.run.coordinate z (.inl (i, j)) 0) (Fp / Am) := by
    nlinarith
  linarith

/-- For any case of noise. At the constant case this theorem is
`result_04_28_clause_4`. -/
theorem result_04_28_clause_4_general (C : NoiseLearning Ω N n T Λ J 𝒩) (k : ℕ)
    (correct cue : Fin N) {h0 h1 p U fr ar wr0 Fret wr acue : ℝ}
    (hh0 : 0 ≤ h0) (hh : h0 ≤ h1) (hhp : h1 ≤ p) (hUH : U ≤ C.run.horizon)
    (hfr : 0 ≤ fr) (har : 0 < ar) (hwr0 : 0 ≤ wr0)
    (supportStart : ∀ z ∈ C.run.good, wr0 ≤ C.run.refCoordinate z (.inl (correct, cue)) h0)
    (B7forcing : ∀ z ∈ C.run.good, ∀ s ∈ Icc h0 h1, fr ≤ C.run.refForcing z correct cue s)
    (B7loss : ∀ z ∈ C.run.good, ∀ s ∈ Icc h0 h1, C.run.refLoss z correct cue s ≤ ar)
    (hFret : 0 ≤ Fret) (retention : ∀ z ∈ C.run.good, ∀ s ∈ Icc h1 U,
      -Fret ≤ C.run.refDrift z s (.inl (correct, cue)))
    (cueRead : ∀ z ∈ C.run.good, ∀ s ∈ Ioc p U, acue ≤ C.run.refAct z cue s)
    (B6 : ∀ z ∈ C.run.good, LinkedWindow C.run z correct cue p U wr acue)
    (answerRelease : ∀ z ∈ C.run.good,
      p ≤ (C.run.schedule z).release k ∧ (C.run.schedule z).release k ≤ U)
    (B7 : wr ≤ wr0 * Real.exp (-ar * (h1 - h0)) + fr / ar * (1 - Real.exp (-ar * (h1 - h0))) -
      Fret * (U - h1)) :
    1 - C.run.control.failure ≤ C.run.data.μ.real (C.run.act k correct p U) := by
  refine (learningRun_good_spec C.run).2.1.trans (measureReal_mono ?_)
  intro z hz
  have hgrow := (learningRun_relation_exp_bounds C.run z correct cue hh0 hh
    (hhp.trans ((B6 z hz).phase_le.trans hUH)) har).1 (B7loss z hz) (B7forcing z hz) hfr
    (hwr0.trans (supportStart z hz))
  have hlink : ∀ s ∈ Ioc p U, wr ≤ C.run.refCoordinate z (.inl (correct, cue)) s := by
    intro s hs
    have hr := learningRun_relation_lower C.run z correct cue (hh0.trans hh) (hhp.trans hs.1.le)
      (hs.2.trans hUH) fun u hu ↦ retention z hz u ⟨hu.1, hu.2.trans hs.2⟩
    have he := Real.exp_pos (-ar * (h1 - h0))
    have hst := mul_le_mul_of_nonneg_right (supportStart z hz) he.le
    nlinarith [hs.1, hs.2]
  exact learningRun_window_at C.run z hz k correct ((B6 z hz).toWindow hlink (cueRead z hz)).margins
    (answerRelease z hz)

/-- For any case of noise. At the constant case this theorem is
`result_04_28_clause_1`. -/
theorem result_04_28_clause_1_general (S Cc : NoiseLearning Ω N n T Λ J 𝒩) (ks kc : ℕ)
    (correct wrong cue support : Fin N) (hne : wrong ≠ correct)
    {e0 e1 pc Uc ps Us w0 w0' pm pp bm wp Es mm Fc Fs wH wL ac r0 r0' Gc Gs : ℝ}
    (he0 : 0 ≤ e0) (he : e0 ≤ e1) (hep : e1 ≤ pc) (hUc : Uc ≤ Cc.run.horizon)
    (contStart : ∀ z ∈ Cc.run.good, w0 ≤ Cc.run.refCoordinate z (.inl (wrong, cue)) e0)
    (B1presence : ∀ z ∈ Cc.run.good, ∀ s ∈ Icc e0 e1,
      pm ≤ Cc.run.refPresence z cue s ∧ Cc.run.refPresence z cue s ≤ pp)
    (hbm : 0 ≤ bm) (B1leader : ∀ z ∈ Cc.run.good, ∀ s ∈ Icc e0 e1, bm ≤ Cc.run.refAct z wrong s)
    (B1cap : ∀ z ∈ Cc.run.good, ∀ s ∈ Icc e0 e1,
      Cc.run.refCoordinate z (.inl (wrong, cue)) s ≤ wp)
    (hwp0 : 0 ≤ wp) (hwp : wp < pm) (hEs : 0 ≤ Es)
    (B1error : ∀ z ∈ Cc.run.good, ∀ s ∈ Icc e0 e1, -Es ≤ Cc.run.refError z wrong s)
    (hmm : 0 ≤ mm) (B1gain : ∀ z ∈ Cc.run.good, ∀ s ∈ Icc e0 e1, mm ≤ Cc.run.refGain z s)
    (B2 : 0 ≤ Cc.run.data.toPhysicalNoiseData.data.β * bm * (pm - wp) -
      (1 - Cc.run.data.toPhysicalNoiseData.data.β) * pp * Es)
    (hFc : 0 ≤ Fc) (contRetention : ∀ z ∈ Cc.run.good, ∀ s ∈ Icc e1 Uc,
      -Fc ≤ Cc.run.refDrift z s (.inl (wrong, cue)))
    (B3cont : wH ≤ w0 + mm * (Cc.run.data.toPhysicalNoiseData.data.β * bm *
      (pm - wp) - (1 - Cc.run.data.toPhysicalNoiseData.data.β) * pp * Es) * (e1 - e0) -
        Fc * (Uc - e1))
    (stopStart : ∀ z ∈ S.run.good, S.run.refCoordinate z (.inl (wrong, cue)) 0 ≤ w0')
    (hFs : 0 ≤ Fs) (stopBudget : ∀ z ∈ S.run.good, ∀ s ∈ Icc 0 Us,
      S.run.refDrift z s (.inl (wrong, cue)) ≤ Fs)
    (hUs : Us ≤ S.run.horizon) (B3stop : w0' + Fs * Us ≤ wL)
    (contSupport : ∀ z ∈ Cc.run.good, r0 ≤ Cc.run.refCoordinate z (.inl (correct, support)) 0)
    (contSupportGain : ∀ z ∈ Cc.run.good,
      Cc.run.refCoordinate z (.inl (correct, support)) 0 + Gc ≤
        Cc.run.refCoordinate z (.inl (correct, support)) Uc)
    (stopSupport : ∀ z ∈ S.run.good, S.run.refCoordinate z (.inl (correct, support)) 0 ≤ r0')
    (stopSupportGain : ∀ z ∈ S.run.good,
      S.run.refCoordinate z (.inl (correct, support)) Us ≤
        S.run.refCoordinate z (.inl (correct, support)) 0 + Gs)
    (contCue : ∀ z ∈ Cc.run.good, ∀ s ∈ Ioc pc Uc, ac ≤ Cc.run.refAct z cue s)
    (contB4 : ∀ z ∈ Cc.run.good, LinkedWindow Cc.run z wrong cue pc Uc wH ac)
    (contRelease : ∀ z ∈ Cc.run.good,
      pc ≤ (Cc.run.schedule z).release kc ∧ (Cc.run.schedule z).release kc ≤ Uc)
    (stopB4 : ∀ z ∈ S.run.good, LearningTargetWindow S.run z correct ps Us)
    (stopRelease : ∀ z ∈ S.run.good,
      ps ≤ (S.run.schedule z).release ks ∧ (S.run.schedule z).release ks ≤ Us)
    (paired : S.run.data.μ = Cc.run.data.μ)
    (retainedSupport : r0' + Gs + S.run.control.error ≤ r0 + Gc - Cc.run.control.error) :
    1 - Cc.run.control.failure ≤ Cc.run.data.μ.real {z |
      wH - Cc.run.control.error ≤ Cc.run.coordinate z (.inl (wrong, cue)) Uc ∧
      r0 + Gc - Cc.run.control.error ≤ Cc.run.coordinate z (.inl (correct, support)) Uc ∧
      z ∈ Cc.run.act kc wrong pc Uc} ∧
    1 - S.run.control.failure ≤ S.run.data.μ.real {z |
      S.run.coordinate z (.inl (wrong, cue)) Us ≤ wL + S.run.control.error ∧
      S.run.coordinate z (.inl (correct, support)) Us ≤ r0' + Gs + S.run.control.error ∧
      z ∈ S.run.act ks correct ps Us} ∧
    1 - S.run.control.failure - Cc.run.control.failure ≤
      S.run.data.μ.real {z | (S.run.record ks z).2 = .inl correct} -
        Cc.run.data.μ.real {z | (Cc.run.record kc z).2 = .inl correct} ∧
    1 - S.run.control.failure - Cc.run.control.failure ≤ Cc.run.data.μ.real {z |
      S.run.coordinate z (.inl (correct, support)) Us ≤
        Cc.run.coordinate z (.inl (correct, support)) Uc} := by
  have hβ0 : 0 ≤ Cc.run.data.toPhysicalNoiseData.data.β :=
    Cc.experiment.admission.binding_positive.le
  have hβ1 : Cc.run.data.toPhysicalNoiseData.data.β ≤ 1 :=
    Cc.experiment.admission.binding_lt_one.le
  have hlinkc : ∀ z ∈ Cc.run.good, ∀ s ∈ Icc e1 Uc,
      wH ≤ Cc.run.refCoordinate z (.inl (wrong, cue)) s := fun z hz s hs ↦
    B3cont.trans (learningRun_study_link Cc.run z wrong cue he0 he hs.1 hs.2 hUc hβ0 hβ1
      (contStart z hz) (B1presence z hz) hbm (B1leader z hz) (B1cap z hz) hwp0 hwp hEs
      (B1error z hz) hmm (B1gain z hz) B2 hFc (contRetention z hz))
  have hwin : ∀ z ∈ Cc.run.good, LearningTargetWindow Cc.run z wrong pc Uc := fun z hz ↦
    (contB4 z hz).toWindow (fun s hs ↦ hlinkc z hz s ⟨hep.trans hs.1.le, hs.2⟩) (contCue z hz)
  have hcont : Cc.run.good ⊆ {z |
      wH - Cc.run.control.error ≤ Cc.run.coordinate z (.inl (wrong, cue)) Uc ∧
      r0 + Gc - Cc.run.control.error ≤ Cc.run.coordinate z (.inl (correct, support)) Uc ∧
      z ∈ Cc.run.act kc wrong pc Uc} := by
    intro z hz
    have hpU := (hwin z hz).phase_le
    have hUc0 : Uc ∈ Icc 0 (Cc.run.horizon : ℝ) := ⟨he0.trans (he.trans (hep.trans hpU)), hUc⟩
    have hw := hlinkc z hz Uc ⟨hep.trans hpU, le_rfl⟩
    have hr := (contSupport z hz).trans (le_sub_iff_add_le.mpr (contSupportGain z hz))
    have dw := abs_le.mp (learningRun_coordinate_distance Cc.run z hz (.inl (wrong, cue)) Uc hUc0)
    have dr := abs_le.mp
      (learningRun_coordinate_distance Cc.run z hz (.inl (correct, support)) Uc hUc0)
    refine ⟨by linarith [dw.1], by linarith [dr.1], ?_⟩
    exact learningRun_window_at Cc.run z hz kc wrong (hwin z hz).margins (contRelease z hz)
  have hstop : S.run.good ⊆ {z |
      S.run.coordinate z (.inl (wrong, cue)) Us ≤ wL + S.run.control.error ∧
      S.run.coordinate z (.inl (correct, support)) Us ≤ r0' + Gs + S.run.control.error ∧
      z ∈ S.run.act ks correct ps Us} := by
    intro z hz
    have hUs0 : Us ∈ Icc 0 (S.run.horizon : ℝ) :=
      ⟨(stopB4 z hz).phase_nonneg.trans (stopB4 z hz).phase_le, hUs⟩
    have hw := learningRun_budget_link S.run z wrong cue hUs0.1 le_rfl hUs (stopStart z hz) hFs
      (stopBudget z hz)
    have hr := stopSupportGain z hz
    have hr0 := stopSupport z hz
    have dw := abs_le.mp (learningRun_coordinate_distance S.run z hz (.inl (wrong, cue)) Us hUs0)
    have dr := abs_le.mp
      (learningRun_coordinate_distance S.run z hz (.inl (correct, support)) Us hUs0)
    refine ⟨by linarith [dw.2], by linarith [dr.2], ?_⟩
    exact learningRun_window_at S.run z hz ks correct (stopB4 z hz).margins (stopRelease z hz)
  have h1 := (learningRun_good_spec Cc.run).2.1.trans (measureReal_mono hcont)
  have h2 := (learningRun_good_spec S.run).2.1.trans (measureReal_mono hstop)
  have hc := learningRun_other_label Cc.run kc hne hwin contRelease
  have hsub : S.run.data.μ.real {z |
      S.run.coordinate z (.inl (wrong, cue)) Us ≤ wL + S.run.control.error ∧
      S.run.coordinate z (.inl (correct, support)) Us ≤ r0' + Gs + S.run.control.error ∧
      z ∈ S.run.act ks correct ps Us} ≤
      S.run.data.μ.real {z | (S.run.record ks z).2 = .inl correct} :=
    measureReal_mono fun z hz ↦ hz.2.2.1
  -- the support comparison on the common event of the paired protocols
  have hboth : S.run.good ∩ Cc.run.good ⊆ {z |
      S.run.coordinate z (.inl (correct, support)) Us ≤
        Cc.run.coordinate z (.inl (correct, support)) Uc} := fun z hz ↦ by
    change S.run.coordinate z (.inl (correct, support)) Us ≤
      Cc.run.coordinate z (.inl (correct, support)) Uc
    linarith [(hstop hz.1).2.1, (hcont hz.2).2.1, retainedSupport]
  have hcompl : Cc.run.data.μ.real (S.run.good ∩ Cc.run.good)ᶜ ≤
      S.run.control.failure + Cc.run.control.failure := by
    rw [compl_inter]
    have hs := (learningRun_good_spec S.run).2.2
    rw [paired] at hs
    linarith [measureReal_union_le (μ := Cc.run.data.μ) S.run.goodᶜ Cc.run.goodᶜ,
      (learningRun_good_spec Cc.run).2.2]
  have hmeas := (learningRun_good_spec S.run).1.inter (learningRun_good_spec Cc.run).1
  have hsum := probReal_add_probReal_compl (μ := Cc.run.data.μ) hmeas
  exact ⟨h1, h2, by linarith, by linarith [measureReal_mono (μ := Cc.run.data.μ) hboth]⟩

/-- For any case of noise. At the constant case this theorem is
`result_04_26_clause_5`. -/
theorem result_04_26_clause_5_general (C : NoiseLearning Ω N n T Λ J 𝒩) (i : Fin N)
    {tq sfall Toff xp : ℝ} (htq : 0 ≤ tq)
    (offTarget : ∀ z ∈ C.run.good, ∀ s ∈ Ioc tq (C.run.horizon : ℝ), C.run.actTarget z i s ≤ Toff)
    (activityCap : ∀ z ∈ C.run.good, C.run.coordinate z (.inr (.inl i)) tq ≤ xp)
    (hx : C.run.data.reads.awarenessBar < xp)
    (R7margin : Toff + 4 * C.run.noiseAllowance (.inr (.inl i)) < C.run.data.reads.awarenessBar)
    (R7fall : 1 / C.run.data.toPhysicalNoiseData.data.activity.ν *
      Real.log ((xp - Toff) / (C.run.data.reads.awarenessBar - Toff -
        4 * C.run.noiseAllowance (.inr (.inl i)))) < sfall) :
    1 - C.run.control.failure ≤ C.run.data.μ.real {z | ∀ t ∈ Icc (tq + sfall) (C.run.horizon : ℝ),
      C.run.coordinate z (.inr (.inl i)) t < C.run.data.reads.awarenessBar} := by
  refine (learningRun_good_spec C.run).2.1.trans (measureReal_mono ?_)
  intro z hz t ht
  set ν := C.run.data.toPhysicalNoiseData.data.activity.ν
  set α := C.run.data.reads.awarenessBar
  set bx := C.run.noiseAllowance (.inr (.inl i))
  have hν : 0 < ν := C.run.data.toPhysicalNoiseData.data.activity.ν_pos
  have htH : t ≤ C.run.horizon := ht.2
  have hbx : 0 ≤ bx := (abs_nonneg _).trans (learningRun_driver_bound C.run hz _ htH)
  have hpos : 0 < xp - Toff := by linarith
  have hden : 0 < α - Toff - 4 * bx := by linarith
  have hlog : Real.log ((xp - Toff) / (α - Toff - 4 * bx)) < ν * sfall := by
    have h := mul_lt_mul_of_pos_left R7fall hν
    rwa [← mul_assoc, mul_one_div_cancel hν.ne', one_mul] at h
  have hlog0 : 0 < Real.log ((xp - Toff) / (α - Toff - 4 * bx)) :=
    Real.log_pos ((one_lt_div hden).mpr (by linarith))
  have hsf : 0 < sfall := by nlinarith
  have hqt : tq < t := by linarith [ht.1]
  have hT0 : 0 ≤ Toff :=
    (assembledTarget_bounds _ _ _ _ i).1.trans (offTarget z hz t ⟨hqt, htH⟩)
  have henv := learningRun_activity_envelope C.run hz i htq hqt.le htH hT0 (activityCap z hz)
    (fun s hs ↦ offTarget z hz s ⟨hs.1, hs.2.trans htH⟩)
  have hexp : Real.exp (-ν * sfall) < (α - Toff - 4 * bx) / (xp - Toff) := by
    have h1 : (xp - Toff) / (α - Toff - 4 * bx) < Real.exp (ν * sfall) :=
      (Real.log_lt_iff_lt_exp (div_pos hpos hden)).mp hlog
    rw [show -ν * sfall = -(ν * sfall) by ring, Real.exp_neg, lt_div_iff₀ hpos]
    rw [div_lt_iff₀ hden] at h1
    have he := Real.exp_pos (ν * sfall)
    calc (Real.exp (ν * sfall))⁻¹ * (xp - Toff)
        < (Real.exp (ν * sfall))⁻¹ * (Real.exp (ν * sfall) * (α - Toff - 4 * bx)) :=
          mul_lt_mul_of_pos_left h1 (inv_pos.mpr he)
      _ = α - Toff - 4 * bx := by field_simp
  have hmono : Real.exp (-ν * (t - tq)) ≤ Real.exp (-ν * sfall) :=
    Real.exp_le_exp.mpr (by nlinarith [ht.1])
  have hcurve : (xp - Toff) * Real.exp (-ν * (t - tq)) < α - Toff - 4 * bx := by
    have h2 : (xp - Toff) * Real.exp (-ν * (t - tq)) ≤ (xp - Toff) * Real.exp (-ν * sfall) :=
      mul_le_mul_of_nonneg_left hmono hpos.le
    have h3 : (xp - Toff) * Real.exp (-ν * sfall) < α - Toff - 4 * bx := by
      have := mul_lt_mul_of_pos_left hexp hpos
      rwa [mul_div_cancel₀ _ hpos.ne'] at this
    linarith
  unfold referenceActivity at henv
  linarith

/-- 04.32 (C11): the lab's outlier rule within one group: of the trials in S keep those whose
time lies within three standard deviations of the group mean (population deviation). -/
def sdRetained {m : ℕ} (time : Fin m → ℝ) (S : Finset (Fin m)) : Finset (Fin m) :=
  S.filter (fun q ↦ |time q - (∑ k ∈ S, time k) / S.card| ≤
    3 * Real.sqrt ((∑ k ∈ S, (time k - (∑ l ∈ S, time l) / S.card) ^ 2) / S.card))

/-- 04.32 (C11): the three-deviation rule never empties a nonempty group: if every time lay
beyond 3σ, the squared deviations would sum to more than nine times their own sum. -/
theorem sdRetained_nonempty {m : ℕ} (time : Fin m → ℝ) {S : Finset (Fin m)}
    (hS : S.Nonempty) : (sdRetained time S).Nonempty := by
  by_contra hn
  rw [Finset.not_nonempty_iff_eq_empty, sdRetained, Finset.filter_eq_empty_iff] at hn
  set μ := (∑ k ∈ S, time k) / S.card
  set V := ∑ k ∈ S, (time k - μ) ^ 2
  have hc : 0 < (S.card : ℝ) := by exact_mod_cast S.card_pos.mpr hS
  have hV : 0 ≤ V := Finset.sum_nonneg fun k _ ↦ sq_nonneg _
  set σ := Real.sqrt (V / S.card)
  have hσ : σ ^ 2 = V / S.card := Real.sq_sqrt (div_nonneg hV hc.le)
  have hσ0 : 0 ≤ σ := Real.sqrt_nonneg _
  have hlt : ∀ k ∈ S, 9 * σ ^ 2 < (time k - μ) ^ 2 := by
    intro k hk
    have h := not_le.mp (hn hk)
    have h3 : 0 ≤ 3 * σ := by positivity
    have := mul_self_lt_mul_self h3 h
    rw [← sq_abs (time k - μ)]
    nlinarith
  have hsum := Finset.sum_lt_sum_of_nonempty hS hlt
  rw [Finset.sum_const, nsmul_eq_mul, hσ] at hsum
  have : (S.card : ℝ) * (9 * (V / S.card)) = 9 * V := by field_simp
  rw [this] at hsum
  linarith

/-- 04.32 (C11): the trials of a group whose native act in their slot is the correct
response. -/
def RetainedTrials.correctTrials {C : LearningRun Ω N n T Λ J 𝒩} {m : ℕ}
    (R : RetainedTrials C m) (z : Ω) : Finset (Fin m) :=
  Finset.univ.filter (fun q ↦ (C.record (R.slot q) z).2 = .inl (R.correct q))

/-- 04.32 (C7)–(C8), (C11): delayed response windows for every trial of a group, each with
its slot released inside it, under the lab's rule (correct trials, then three deviations),
give the group's calibration: on the corridor event every trial is correct, so the retained
group is nonempty and every retained time lies in its window. -/
theorem retained_calibration (C : LearningRun Ω N n T Λ J 𝒩) {m : ℕ} (R : RetainedTrials C m)
    (hm : 0 < m) {a : ℝ}
    (labRule : ∀ z, R.selected z = sdRetained (R.time z) (R.correctTrials z))
    (C8 : ∀ z ∈ C.good, ∀ q, LearningDelayedWindow C z (R.correct q) (R.onset q + a)
      (R.onset q + R.lower) (R.onset q + R.upper))
    (release : ∀ z ∈ C.good, ∀ q, R.onset q + a ≤ (C.schedule z).release (R.slot q) ∧
      (C.schedule z).release (R.slot q) ≤ R.onset q + R.upper) :
    R.Calibration := by
  intro z hz
  refine ⟨?_, fun q ↦ ⟨(C8 z hz q).margins, release z hz q⟩⟩
  rw [labRule]
  apply sdRetained_nonempty
  refine ⟨⟨0, hm⟩, ?_⟩
  simp only [RetainedTrials.correctTrials, Finset.mem_filter, Finset.mem_univ, true_and]
  exact (learningRun_window_at C z hz (R.slot ⟨0, hm⟩) (R.correct ⟨0, hm⟩)
    (C8 z hz ⟨0, hm⟩).margins (release z hz ⟨0, hm⟩)).1

/-- For any case of noise. At the constant case this theorem is
`result_04_32_clause_1`. -/
theorem result_04_32_clause_1_general (C : NoiseLearning Ω N n T Λ J 𝒩) {m r : ℕ}
    (high : RetainedTrials C.run m) (neutral : RetainedTrials C.run r) (hm : 0 < m) (hr : 0 < r)
    {a : ℝ}
    (highRule : ∀ z, high.selected z = sdRetained (high.time z) (high.correctTrials z))
    (neutralRule : ∀ z, neutral.selected z = sdRetained (neutral.time z) (neutral.correctTrials z))
    (highC8 : ∀ z ∈ C.run.good, ∀ q, LearningDelayedWindow C.run z (high.correct q)
      (high.onset q + a) (high.onset q + high.lower) (high.onset q + high.upper))
    (highRelease : ∀ z ∈ C.run.good, ∀ q,
      high.onset q + a ≤ (C.run.schedule z).release (high.slot q) ∧
        (C.run.schedule z).release (high.slot q) ≤ high.onset q + high.upper)
    (neutralC8 : ∀ z ∈ C.run.good, ∀ q, LearningDelayedWindow C.run z (neutral.correct q)
      (neutral.onset q + a) (neutral.onset q + neutral.lower) (neutral.onset q + neutral.upper))
    (neutralRelease : ∀ z ∈ C.run.good, ∀ q,
      neutral.onset q + a ≤ (C.run.schedule z).release (neutral.slot q) ∧
        (C.run.schedule z).release (neutral.slot q) ≤ neutral.onset q + neutral.upper)
    (C9 : 0 < high.lower - neutral.upper) :
    0 < high.lower - neutral.upper ∧
    1 - C.run.control.failure ≤ C.run.data.μ.real {z |
      (high.selected z).Nonempty ∧ (neutral.selected z).Nonempty ∧
      high.lower - neutral.upper ≤ high.mean z - neutral.mean z} :=
  ⟨C9, live_04_32 C.run high neutral
    ⟨retained_calibration C.run high hm highRule highC8 highRelease,
      retained_calibration C.run neutral hr neutralRule neutralC8 neutralRelease⟩⟩

/-- For any case of noise. At the constant case this theorem is
`result_04_32_clause_4`. -/
theorem result_04_32_clause_4_general (C : NoiseLearning Ω N n T Λ J 𝒩) {m r : ℕ}
    (high : RetainedTrials C.run m) (neutral : RetainedTrials C.run r) (hm : 0 < m) (hr : 0 < r)
    {a H : ℝ} (hH : 0 ≤ H)
    (highRule : ∀ z, high.selected z = sdRetained (high.time z) (high.correctTrials z))
    (neutralRule : ∀ z, neutral.selected z = sdRetained (neutral.time z) (neutral.correctTrials z))
    (highC8 : ∀ z ∈ C.run.good, ∀ q, LearningDelayedWindow C.run z (high.correct q)
      (high.onset q + a) (high.onset q + high.lower) (high.onset q + high.upper))
    (highRelease : ∀ z ∈ C.run.good, ∀ q,
      high.onset q + a ≤ (C.run.schedule z).release (high.slot q) ∧
        (C.run.schedule z).release (high.slot q) ≤ high.onset q + high.upper)
    (neutralC8 : ∀ z ∈ C.run.good, ∀ q, LearningDelayedWindow C.run z (neutral.correct q)
      (neutral.onset q + a) (neutral.onset q + neutral.lower) (neutral.onset q + neutral.upper))
    (neutralRelease : ∀ z ∈ C.run.good, ∀ q,
      neutral.onset q + a ≤ (C.run.schedule z).release (neutral.slot q) ∧
        (C.run.schedule z).release (neutral.slot q) ≤ neutral.onset q + neutral.upper)
    (deadline : ∀ z, (∀ q ∈ high.selected z, high.time z q ∈ Icc 0 H) ∧
      (∀ q ∈ neutral.selected z, neutral.time z q ∈ Icc 0 H))
    (C9 : 0 < high.lower - neutral.upper)
    (C10 : C.run.control.failure < (high.lower - neutral.upper) /
      (H + (high.lower - neutral.upper)))
    (hQ : MeasurableSet {z | (high.selected z).Nonempty ∧ (neutral.selected z).Nonempty})
    (scoredMeans : Integrable (fun z ↦ high.mean z - neutral.mean z)
      (cond C.run.data.μ {z | (high.selected z).Nonempty ∧ (neutral.selected z).Nonempty})) :
    0 < (high.lower - neutral.upper) * (1 - C.run.control.failure) - H * C.run.control.failure ∧
    (high.lower - neutral.upper) * (1 - C.run.control.failure) - H * C.run.control.failure ≤
      ∫ z, high.mean z - neutral.mean z ∂
        (cond C.run.data.μ {z | (high.selected z).Nonempty ∧ (neutral.selected z).Nonempty}) := by
  have hcH := retained_calibration C.run high hm highRule highC8 highRelease
  have hcN := retained_calibration C.run neutral hr neutralRule neutralC8 neutralRelease
  have hd : 0 < H + (high.lower - neutral.upper) := by linarith
  have hε : C.run.control.failure * (H + (high.lower - neutral.upper)) <
      high.lower - neutral.upper := (lt_div_iff₀ hd).mp C10
  have hε1 : C.run.control.failure < 1 := by
    by_contra h
    push Not at h
    nlinarith
  have hpos : 0 < C.run.data.μ.real
      {z | (high.selected z).Nonempty ∧ (neutral.selected z).Nonempty} := by
    have hsub : C.run.good ⊆
        {z | (high.selected z).Nonempty ∧ (neutral.selected z).Nonempty} :=
      fun z hz ↦ ⟨(hcH z hz).1, (hcN z hz).1⟩
    have := (learningRun_good_spec C.run).2.1.trans (measureReal_mono hsub)
    linarith
  refine ⟨by nlinarith, ?_⟩
  exact live_04_32_mean C.run high neutral hH ⟨hcH, hcN⟩ deadline C9.le hQ hpos scoredMeans

/-- For any case of noise. At the constant case this theorem is
`result_04_32_clause_3`. -/
theorem result_04_32_clause_3_general (C : NoiseLearning Ω N n T Λ J 𝒩) {m : ℕ}
    (slot : Fin m → ℕ) (winner : Fin m → Fin N) (p L U : Fin m → ℝ)
    (C5 : ∀ z ∈ C.run.good, ∀ q, FocusTargetWindow C.run C.experiment.admission.attention_lipschitz
      z (winner q) (p q) (L q) (U q))
    (onsetSearch : ∀ z ∈ C.run.good, ∀ q,
      p q ≤ (C.run.focus z).release (slot q) ∧ (C.run.focus z).release (slot q) ≤ U q) :
    1 - C.run.control.failure ≤ C.run.data.μ.real {z | ∀ q, ∃ t,
      ((C.run.focus z).search (slot q)).event = some (t, winner q) ∧ t ∈ Icc (L q) (U q)} := by
  refine (learningRun_good_spec C.run).2.1.trans (measureReal_mono ?_)
  intro z hz q
  exact learningRun_focus_window_at C.run _ hz (slot q) (winner q) (C5 z hz q).margins
    (onsetSearch z hz q)

/-- 04.17 (E): on an admitted application the loss rate of every relation on the continuing
reference is nonnegative: positive gain, binding share below one, nonnegative presence and
activity. -/
theorem noiseLearning_refLoss_nonneg (C : NoiseLearning Ω N n T Λ J 𝒩) (z : Ω) (i j : Fin N)
    (t : ℝ) : 0 ≤ C.run.refLoss z i j t := by
  have hg : 0 ≤ C.run.refGain z t :=
    (C.experiment.admission.gain_positive _ (fun _ _ ↦ abs_nonneg _)).le
  have hc : 0 ≤ C.run.refPresence z j t :=
    C.experiment.admission.presence_nonnegative _ (fun l ↦ by
      simp only [LearningRun.refState, mindTrace, ContinuousMap.coe_IccExtend]
      exact ((C.run.reference z).physical _).2 j l)
  have hβ0 : 0 ≤ C.run.data.toPhysicalNoiseData.data.β :=
    C.experiment.admission.binding_positive.le
  have hβ1 : C.run.data.toPhysicalNoiseData.data.β ≤ 1 :=
    C.experiment.admission.binding_lt_one.le
  unfold LearningRun.refLoss writerLoss
  exact mul_nonneg hg (add_nonneg (mul_nonneg (mul_nonneg (sub_nonneg.mpr hβ1) hc)
    (learningRun_refAct_nonneg C.run z j t))
    (mul_nonneg hβ0 (learningRun_refAct_nonneg C.run z i t)))

/-- 04.22 (T3): a scalar w on [0,L] with w(s)=w(0)+∫₀ˢ(R-μw), μ≥0 integrable, R integrable and w
continuous, starting at w(0)≥0, ends at least e^{-A}w(0)-B when ∫₀ᴸμ≤A and ∫₀ᴸ|R|≤B: the
damping contracts the start by at most e^{-A}, and the mismatch passes through kernels at most
one. -/
theorem linear_difference_lower {L W0 A B : ℝ} (hL : 0 ≤ L) (w μ R : ℝ → ℝ)
    (hμ : IntervalIntegrable μ volume 0 L) (hR : IntervalIntegrable R volume 0 L)
    (hwc : Continuous w) (hμ0 : ∀ s ∈ Icc 0 L, 0 ≤ μ s)
    (hw : ∀ s ∈ Icc 0 L, w s = W0 + ∫ u in (0:ℝ)..s, (R u - μ u * w u))
    (hW0 : 0 ≤ W0) (hA : ∫ u in (0:ℝ)..L, μ u ≤ A) (hB : ∫ u in (0:ℝ)..L, |R u| ≤ B) :
    Real.exp (-A) * W0 - B ≤ w L := by
  have hv := linear_variation hL w (fun _ ↦ 0) μ R hμ hR hwc continuous_const
    (fun s hs ↦ by rw [hw s hs, add_zero])
  simp only [mul_zero, sub_zero, intervalIntegral.integral_zero, add_zero] at hv
  set V : ℝ → ℝ := fun s ↦ ∫ u in (0:ℝ)..s, μ u with hV
  have hsub (s : ℝ) (hs : s ∈ Icc 0 L) : IntervalIntegrable μ volume s L :=
    hμ.mono_set (by rw [uIcc_of_le hs.2, uIcc_of_le hL]; exact Icc_subset_Icc hs.1 le_rfl)
  have hsub0 (s : ℝ) (hs : s ∈ Icc 0 L) : IntervalIntegrable μ volume 0 s :=
    hμ.mono_set (by rw [uIcc_of_le hs.1, uIcc_of_le hL]; exact Icc_subset_Icc le_rfl hs.2)
  have hVc : ContinuousOn V (uIcc 0 L) :=
    (hμ.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc).continuousOn
  have hker : IntervalIntegrable (fun s ↦ Real.exp (V s - V L) * R s) volume 0 L :=
    hR.continuousOn_mul (Real.continuous_exp.comp_continuousOn (hVc.sub continuousOn_const))
  have hrw : Real.exp (-V L) * (W0 + ∫ s in (0:ℝ)..L, Real.exp (V s) * R s) =
      Real.exp (-V L) * W0 + ∫ s in (0:ℝ)..L, Real.exp (V s - V L) * R s := by
    rw [mul_add, ← intervalIntegral.integral_const_mul]
    congr 1
    apply intervalIntegral.integral_congr
    intro s _
    simp only
    rw [show V s - V L = -V L + V s by ring, Real.exp_add]
    ring
  have hVL : 0 ≤ V L := intervalIntegral.integral_nonneg hL hμ0
  have h1 : Real.exp (-A) * W0 ≤ Real.exp (-V L) * W0 :=
    mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith)) hW0
  have h2 : -∫ s in (0:ℝ)..L, |R s| ≤ ∫ s in (0:ℝ)..L, Real.exp (V s - V L) * R s := by
    rw [← intervalIntegral.integral_neg]
    apply intervalIntegral.integral_mono_on hL hR.abs.neg hker
    intro s hs
    have hk : Real.exp (V s - V L) ≤ 1 := by
      rw [Real.exp_le_one_iff, sub_nonpos]
      have hd := intervalIntegral.integral_interval_sub_left hμ (hsub0 s hs)
      have := intervalIntegral.integral_nonneg (μ := volume) hs.2
        (fun u hu ↦ hμ0 u ⟨hs.1.trans hu.1, hu.2⟩)
      simp only [hV]
      linarith
    have hk0 := (Real.exp_pos (V s - V L)).le
    have habs : |Real.exp (V s - V L) * R s| ≤ |R s| := by
      rw [abs_mul, abs_of_nonneg hk0]
      exact mul_le_of_le_one_left (abs_nonneg _) hk
    change -|R s| ≤ Real.exp (V s - V L) * R s
    linarith [neg_abs_le (Real.exp (V s - V L) * R s)]
  rw [hv, hrw]
  linarith

/-- 04.22 (T3): the forcing mismatch R_Δ=F₁₀-F₃₀-(A₁₀-A₃₀)W₃₀ of relation (i,j) in two aligned
branches at phase age u, the first branch's phase starting at a, the second's at b. -/
def pairedMismatch (C10 C30 : LearningRun Ω N n T Λ J 𝒩) (z : Ω) (i j : Fin N) (a b u : ℝ) : ℝ :=
  C10.refForcing z i j (u + a) - C30.refForcing z i j (u + b) -
    (C10.refLoss z i j (u + a) - C30.refLoss z i j (u + b)) *
      C30.refCoordinate z (.inl (i, j)) (u + b)

/-- 04.22 (T3): the paired difference of two branches on one draw, aligned by phase age:
Δ(u)=W¹⁰(a+u)-W³⁰(b+u) obeys dΔ=-A₁₀Δ+R_Δ, so with a nonnegative start, damping ∫A₁₀≤A and
mismatch ∫|R_Δ|≤B over [0,L], Δ(L)≥e^{-A}Δ(0)-B. -/
theorem learningRun_paired_difference (C10 C30 : LearningRun Ω N n T Λ J 𝒩) (z : Ω)
    (i j : Fin N) {a b L A B : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hL : 0 ≤ L)
    (h10 : a + L ≤ C10.horizon) (h30 : b + L ≤ C30.horizon)
    (hA0 : ∀ u ∈ Icc 0 L, 0 ≤ C10.refLoss z i j (u + a))
    (hΔ0 : 0 ≤ C10.refCoordinate z (.inl (i, j)) a - C30.refCoordinate z (.inl (i, j)) b)
    (damping : ∫ u in (0:ℝ)..L, C10.refLoss z i j (u + a) ≤ A)
    (mismatch : ∫ u in (0:ℝ)..L, |pairedMismatch C10 C30 z i j a b u| ≤ B) :
    Real.exp (-A) * (C10.refCoordinate z (.inl (i, j)) a -
        C30.refCoordinate z (.inl (i, j)) b) - B ≤
      C10.refCoordinate z (.inl (i, j)) (a + L) - C30.refCoordinate z (.inl (i, j)) (b + L) := by
  obtain ⟨hA10, hF10⟩ := learningRun_loss_forcing_integrable C10 z i j ha
    (le_add_of_nonneg_right hL) h10
  obtain ⟨hA30, hF30⟩ := learningRun_loss_forcing_integrable C30 z i j hb
    (le_add_of_nonneg_right hL) h30
  have sh (f : ℝ → ℝ) (c : ℝ) (hf : IntervalIntegrable f volume c (c + L)) :
      IntervalIntegrable (fun u ↦ f (u + c)) volume 0 L := by
    simpa using hf.comp_add_right c
  have hcW (C : LearningRun Ω N n T Λ J 𝒩) (c : ℝ) :
      Continuous (fun u ↦ C.refCoordinate z (.inl (i, j)) (u + c)) :=
    ((continuous_apply (Sum.inl (i, j) : CoordinateIndex (Fin N) n T Λ)).comp
      ((C.reference z).path.IccExtend C.horizon.coe_nonneg).continuous).comp
        (continuous_id.add continuous_const)
  have hR : IntervalIntegrable (fun u ↦ pairedMismatch C10 C30 z i j a b u) volume 0 L :=
    (((sh _ a hF10).sub (sh _ b hF30)).sub
      (((sh _ a hA10).sub (sh _ b hA30)).mul_continuousOn (hcW C30 b).continuousOn)).congr
      (fun u _ ↦ by simp [pairedMismatch])
  have hD (C : LearningRun Ω N n T Λ J 𝒩) (c : ℝ) (hc : 0 ≤ c) (hcH : c + L ≤ C.horizon)
      (s : ℝ) (hs : s ∈ Icc 0 L) :
      C.refCoordinate z (.inl (i, j)) (s + c) = C.refCoordinate z (.inl (i, j)) c +
        ∫ u in (0:ℝ)..s, (C.refForcing z i j (u + c) - C.refLoss z i j (u + c) *
          C.refCoordinate z (.inl (i, j)) (u + c)) := by
    have hch := learningRun_relation_change C z i j hc (by linarith [hs.1] : c ≤ s + c)
      (by linarith [hs.2] : s + c ≤ C.horizon)
    have hshift : ∫ u in c..(s + c), C.refDrift z u (.inl (i, j)) =
        ∫ u in (0:ℝ)..s, C.refDrift z (u + c) (.inl (i, j)) := by
      rw [intervalIntegral.integral_comp_add_right (fun u ↦ C.refDrift z u (.inl (i, j))) c]
      simp
    rw [show (∫ u in (0:ℝ)..s, (C.refForcing z i j (u + c) - C.refLoss z i j (u + c) *
        C.refCoordinate z (.inl (i, j)) (u + c))) =
        ∫ u in (0:ℝ)..s, C.refDrift z (u + c) (.inl (i, j)) from
      intervalIntegral.integral_congr (fun u _ ↦ (learningRun_drift_forcing_loss C z i j _).symm)]
    linarith
  have hdrift (C : LearningRun Ω N n T Λ J 𝒩) (c : ℝ) (hc : 0 ≤ c) (hcH : c + L ≤ C.horizon)
      (s : ℝ) (hs : s ∈ Icc 0 L) : IntervalIntegrable (fun u ↦ C.refForcing z i j (u + c) -
        C.refLoss z i j (u + c) * C.refCoordinate z (.inl (i, j)) (u + c)) volume 0 s := by
    obtain ⟨hA, hF⟩ := learningRun_loss_forcing_integrable C z i j hc
      (by linarith [hs.1] : c ≤ c + s) (by linarith [hs.2] : c + s ≤ C.horizon)
    have hA' : IntervalIntegrable (fun u ↦ C.refLoss z i j (u + c)) volume 0 s := by
      simpa using hA.comp_add_right c
    have hF' : IntervalIntegrable (fun u ↦ C.refForcing z i j (u + c)) volume 0 s := by
      simpa using hF.comp_add_right c
    exact hF'.sub (hA'.mul_continuousOn (hcW C c).continuousOn)
  have hw : ∀ s ∈ Icc 0 L, (fun u ↦ C10.refCoordinate z (.inl (i, j)) (u + a) -
      C30.refCoordinate z (.inl (i, j)) (u + b)) s =
      (C10.refCoordinate z (.inl (i, j)) a - C30.refCoordinate z (.inl (i, j)) b) +
        ∫ u in (0:ℝ)..s, (pairedMismatch C10 C30 z i j a b u - C10.refLoss z i j (u + a) *
          (fun u ↦ C10.refCoordinate z (.inl (i, j)) (u + a) -
            C30.refCoordinate z (.inl (i, j)) (u + b)) u) := by
    intro s hs
    simp only
    rw [hD C10 a ha h10 s hs, hD C30 b hb h30 s hs]
    have hcongr : (∫ u in (0:ℝ)..s, (pairedMismatch C10 C30 z i j a b u -
        C10.refLoss z i j (u + a) * (C10.refCoordinate z (.inl (i, j)) (u + a) -
          C30.refCoordinate z (.inl (i, j)) (u + b)))) =
        ∫ u in (0:ℝ)..s, ((C10.refForcing z i j (u + a) - C10.refLoss z i j (u + a) *
          C10.refCoordinate z (.inl (i, j)) (u + a)) - (C30.refForcing z i j (u + b) -
            C30.refLoss z i j (u + b) * C30.refCoordinate z (.inl (i, j)) (u + b))) := by
      apply intervalIntegral.integral_congr
      intro u _
      simp only [pairedMismatch]
      ring
    rw [hcongr, intervalIntegral.integral_sub (hdrift C10 a ha h10 s hs)
      (hdrift C30 b hb h30 s hs)]
    ring
  have h := linear_difference_lower hL (fun u ↦ C10.refCoordinate z (.inl (i, j)) (u + a) -
      C30.refCoordinate z (.inl (i, j)) (u + b)) (fun u ↦ C10.refLoss z i j (u + a))
    (fun u ↦ pairedMismatch C10 C30 z i j a b u) (sh _ a hA10) hR
    ((hcW C10 a).sub (hcW C30 b)) hA0 hw hΔ0 damping mismatch
  rwa [add_comm L a, add_comm L b] at h

/-- For any case of noise. At the constant case this theorem is
`result_04_22_clause_3`. -/
theorem result_04_22_clause_3_general (B30 B10 : NoiseLearning Ω N n T Λ J 𝒩)
    (word cue state : Fin N) (hne : word ≠ state) (k30 k10 q : ℕ) (e h g : ℕ → ℝ)
    {p U p' U' L A B Boff w0 w0' pm pp sm a0 mm G30 G10 wF wS AF aS : ℝ}
    (hs : ∀ m < q, 0 ≤ e (m + 1) - h m ∧ 0 ≤ h m ∧ e (m + 1) ≤ B30.run.horizon)
    (T2gaps : ∀ z ∈ B30.run.good, ∀ m < q,
      B30.run.refCoordinate z (.inl (word, cue)) (e (m + 1) - h m) ≤
        B30.run.refCoordinate z (.inl (word, cue)) (e m) + g m)
    (T2presence : ∀ z ∈ B30.run.good, ∀ m < q, ∀ s ∈ Icc (e (m + 1) - h m) (e (m + 1)),
      pm ≤ B30.run.refPresence z cue s ∧ B30.run.refPresence z cue s ≤ pp)
    (hpm : 0 ≤ pm) (hsm : 0 ≤ sm)
    (T2unreturned : ∀ z ∈ B30.run.good, ∀ m < q, ∀ s ∈ Icc (e (m + 1) - h m) (e (m + 1)),
      B30.run.refError z word s ≤ -sm)
    (T2sign : ∀ z ∈ B30.run.good, ∀ m < q, ∀ s ∈ Icc (e (m + 1) - h m) (e (m + 1)),
      0 ≤ B30.run.refCoordinate z (.inl (word, cue)) s)
    (T2word : ∀ z ∈ B30.run.good, ∀ m < q, ∀ s ∈ Icc (e (m + 1) - h m) (e (m + 1)),
      B30.run.refAct z word s ≤ a0)
    (hmm : 0 ≤ mm) (T2gain : ∀ z ∈ B30.run.good, ∀ m < q,
      ∀ s ∈ Icc (e (m + 1) - h m) (e (m + 1)), mm ≤ B30.run.refGain z s)
    (T2 : 0 ≤ (1 - B30.run.data.toPhysicalNoiseData.data.β) * pm * sm -
      B30.run.data.toPhysicalNoiseData.data.β * a0 * pp)
    (T2loss : ∑ m ∈ Finset.range q, g m ≤ mm * ((1 - B30.run.data.toPhysicalNoiseData.data.β) *
      pm * sm - B30.run.data.toPhysicalNoiseData.data.β * a0 * pp) * ∑ m ∈ Finset.range q, h m)
    (paired : B10.run.data.μ = B30.run.data.μ)
    (common : ∀ z ∈ B30.run.good, z ∈ B10.run.good →
      B30.run.refCoordinate z (.inl (word, cue)) (e 0) ≤
        B10.run.refCoordinate z (.inl (word, cue)) (e 0))
    (he0 : 0 ≤ e 0) (heq : e 0 ≤ e q) (hL : 0 ≤ L) (hT30 : e q + L ≤ B30.run.horizon)
    (hT10 : e q + L ≤ B10.run.horizon)
    (T3damping : ∀ z ∈ B10.run.good,
      ∫ u in (0:ℝ)..L, B10.run.refLoss z word cue (u + e 0) ≤ A)
    (T3mismatch : ∀ z ∈ B10.run.good, z ∈ B30.run.good →
      ∫ u in (0:ℝ)..L, |pairedMismatch B10.run B30.run z word cue (e 0) (e q) u| ≤ B)
    (T3offset : ∀ z ∈ B10.run.good, B10.run.refCoordinate z (.inl (word, cue)) (e 0 + L) - Boff ≤
      B10.run.refCoordinate z (.inl (word, cue)) (e q + L))
    (longStart : ∀ z ∈ B30.run.good, B30.run.refCoordinate z (.inl (word, cue)) (e 0) ≤ w0')
    (longMove : ∀ z ∈ B30.run.good, ∀ s ∈ Ioc p U,
      B30.run.refCoordinate z (.inl (word, cue)) s ≤
        B30.run.refCoordinate z (.inl (word, cue)) (e q) + G30)
    (longCue : ∀ z ∈ B30.run.good, ∀ s ∈ Ioc p U, B30.run.refAct z cue s ≤ AF)
    (longWordFails : ∀ z ∈ B30.run.good, LinkedExclusion B30.run z word cue p U wF AF)
    (longState : ∀ z ∈ B30.run.good, LearningTargetWindow B30.run z state p U)
    (longRelease : ∀ z ∈ B30.run.good,
      p ≤ (B30.run.schedule z).release k30 ∧ (B30.run.schedule z).release k30 ≤ U)
    (shortStart : ∀ z ∈ B10.run.good, w0 ≤ B10.run.refCoordinate z (.inl (word, cue)) (e 0))
    (shortMove : ∀ z ∈ B10.run.good, ∀ s ∈ Ioc p' U',
      B10.run.refCoordinate z (.inl (word, cue)) (e 0) + G10 ≤
        B10.run.refCoordinate z (.inl (word, cue)) s)
    (shortCue : ∀ z ∈ B10.run.good, ∀ s ∈ Ioc p' U', aS ≤ B10.run.refAct z cue s)
    (shortWordRecalled : ∀ z ∈ B10.run.good, LinkedWindow B10.run z word cue p' U' wS aS)
    (shortRelease : ∀ z ∈ B10.run.good,
      p' ≤ (B10.run.schedule z).release k10 ∧ (B10.run.schedule z).release k10 ≤ U')
    (T4 : w0' - mm * ((1 - B30.run.data.toPhysicalNoiseData.data.β) * pm * sm -
        B30.run.data.toPhysicalNoiseData.data.β * a0 * pp) * ∑ m ∈ Finset.range q, h m +
          ∑ m ∈ Finset.range q, g m + G30 ≤ wF ∧ wS ≤ w0 + G10) :
    1 - B30.run.control.failure ≤ B30.run.data.μ.real {z | z ∈ B30.run.act k30 state p U ∧
      ∀ j, z ∉ B30.run.act j word p U} ∧
    B10.run.data.μ.real {z | (B10.run.record k10 z).2 = .inl state} ≤ B10.run.control.failure ∧
    1 - B30.run.control.failure - B10.run.control.failure ≤
      B30.run.data.μ.real {z | (B30.run.record k30 z).2 = .inl state} -
        B10.run.data.μ.real {z | (B10.run.record k10 z).2 = .inl state} ∧
    1 - B10.run.control.failure - B30.run.control.failure ≤ B30.run.data.μ.real {z |
      Real.exp (-A) * (mm * ((1 - B30.run.data.toPhysicalNoiseData.data.β) * pm * sm -
          B30.run.data.toPhysicalNoiseData.data.β * a0 * pp) * ∑ m ∈ Finset.range q, h m -
            ∑ m ∈ Finset.range q, g m) - B - Boff - B10.run.control.error -
              B30.run.control.error ≤
        B10.run.coordinate z (.inl (word, cue)) (e q + L) -
          B30.run.coordinate z (.inl (word, cue)) (e q + L)} := by
  have hβ0 : 0 ≤ B30.run.data.toPhysicalNoiseData.data.β :=
    B30.experiment.admission.binding_positive.le
  have hβ1 : B30.run.data.toPhysicalNoiseData.data.β ≤ 1 :=
    B30.experiment.admission.binding_lt_one.le
  have hT2 := fun z (hz : z ∈ B30.run.good) ↦ learningRun_practice_episodes B30.run z word cue
    e h g q hβ0 hβ1 hs le_rfl (T2gaps z hz) (T2presence z hz) hpm hsm (T2unreturned z hz)
    (T2sign z hz) (T2word z hz) hmm (T2gain z hz) T2
  have hlong : B30.run.good ⊆ {z | z ∈ B30.run.act k30 state p U ∧
      ∀ j, z ∉ B30.run.act j word p U} := by
    intro z hz
    have hlink : ∀ s ∈ Ioc p U, B30.run.refCoordinate z (.inl (word, cue)) s ≤ wF :=
      fun s hs' ↦ by linarith [longMove z hz s hs', hT2 z hz, longStart z hz, T4.1]
    refine ⟨learningRun_window_at B30.run z hz k30 state (longState z hz).margins
      (longRelease z hz), fun j ↦ ?_⟩
    exact learningRun_no_act B30.run hz word (longWordFails z hz).lower_nonneg
      (longWordFails z hz).within ((longWordFails z hz).toExclusion hlink (longCue z hz)).below j
  have hwin : ∀ z ∈ B10.run.good, LearningTargetWindow B10.run z word p' U' := fun z hz ↦
    (shortWordRecalled z hz).toWindow (fun s hs' ↦ by
      linarith [shortMove z hz s hs', shortStart z hz, T4.2]) (shortCue z hz)
  have hshort := learningRun_other_label B10.run k10 hne hwin shortRelease
  have h1 := (learningRun_good_spec B30.run).2.1.trans (measureReal_mono hlong)
  have h2 : B30.run.data.μ.real {z | z ∈ B30.run.act k30 state p U ∧
      ∀ j, z ∉ B30.run.act j word p U} ≤
      B30.run.data.μ.real {z | (B30.run.record k30 z).2 = .inl state} :=
    measureReal_mono fun z hz ↦ hz.1.1
  -- (T3): the paired difference on the common event of the two branches
  have hboth : B10.run.good ∩ B30.run.good ⊆ {z |
      Real.exp (-A) * (mm * ((1 - B30.run.data.toPhysicalNoiseData.data.β) * pm * sm -
          B30.run.data.toPhysicalNoiseData.data.β * a0 * pp) * ∑ m ∈ Finset.range q, h m -
            ∑ m ∈ Finset.range q, g m) - B - Boff - B10.run.control.error -
              B30.run.control.error ≤
        B10.run.coordinate z (.inl (word, cue)) (e q + L) -
          B30.run.coordinate z (.inl (word, cue)) (e q + L)} := by
    intro z hz
    rw [mem_ofPred_eq]
    have hz10 := hz.1
    have hz30 := hz.2
    have hΔ0 : mm * ((1 - B30.run.data.toPhysicalNoiseData.data.β) * pm * sm -
        B30.run.data.toPhysicalNoiseData.data.β * a0 * pp) * ∑ m ∈ Finset.range q, h m -
          ∑ m ∈ Finset.range q, g m ≤ B10.run.refCoordinate z (.inl (word, cue)) (e 0) -
            B30.run.refCoordinate z (.inl (word, cue)) (e q) := by
      linarith [hT2 z hz30, common z hz30 hz10]
    have hpd := learningRun_paired_difference B10.run B30.run z word cue he0 (he0.trans heq) hL
      (by linarith) hT30 (fun u _ ↦ noiseLearning_refLoss_nonneg B10 z word cue _)
      (by linarith) (T3damping z hz10) (T3mismatch z hz10 hz30)
    have hmono := mul_le_mul_of_nonneg_left hΔ0 (Real.exp_pos (-A)).le
    have hm0 : 0 ≤ e q + L := by linarith
    have d10 := abs_le.mp (learningRun_coordinate_distance B10.run z hz10 (.inl (word, cue))
      (e q + L) ⟨hm0, hT10⟩)
    have d30 := abs_le.mp (learningRun_coordinate_distance B30.run z hz30 (.inl (word, cue))
      (e q + L) ⟨hm0, hT30⟩)
    linarith [T3offset z hz10]
  have hcompl : B30.run.data.μ.real (B10.run.good ∩ B30.run.good)ᶜ ≤
      B10.run.control.failure + B30.run.control.failure := by
    rw [compl_inter]
    have hs10 := (learningRun_good_spec B10.run).2.2
    rw [paired] at hs10
    linarith [measureReal_union_le (μ := B30.run.data.μ) B10.run.goodᶜ B30.run.goodᶜ,
      (learningRun_good_spec B30.run).2.2]
  have hmeas := (learningRun_good_spec B10.run).1.inter (learningRun_good_spec B30.run).1
  have hsum := probReal_add_probReal_compl (μ := B30.run.data.μ) hmeas
  exact ⟨h1, hshort, by linarith, by linarith [measureReal_mono (μ := B30.run.data.μ) hboth]⟩

/-- 04.24 (P5): from the positive-mode start s₀(v,1) the reference displacements obey
X(t₁)≥s₀e^{λ₊Δ}v-D₁ and U(t₁)≥s₀e^{λ₊Δ}-D₂, Δ=t₁-t₀, D the base-cost integrals. -/
theorem learningRun_positive_mode (C : LearningRun Ω N n T Λ J 𝒩) (z : Ω) (i j : Fin N)
    {t0 t1 xs ws s0 μ₁ μ₂ γ₁ γ₂ ex ew : ℝ} (h0 : 0 ≤ t0) (h01 : t0 ≤ t1) (h1 : t1 ≤ C.horizon)
    (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂)
    (P4x : ∀ s ∈ Icc t0 t1, -μ₁ * (C.refAct z i s - xs) +
      γ₁ * (C.refCoordinate z (.inl (i, j)) s - ws) - ex ≤ C.refDrift z s (.inr (.inl i)))
    (P4w : ∀ s ∈ Icc t0 t1, γ₂ * (C.refAct z i s - xs) -
      μ₂ * (C.refCoordinate z (.inl (i, j)) s - ws) - ew ≤ C.refDrift z s (.inl (i, j)))
    (P5start : C.refAct z i t0 - xs = s0 * growthDirection μ₁ μ₂ γ₁ γ₂ ∧
      C.refCoordinate z (.inl (i, j)) t0 - ws = s0) :
    s0 * Real.exp (growthRate μ₁ μ₂ γ₁ γ₂ * (t1 - t0)) * growthDirection μ₁ μ₂ γ₁ γ₂ -
        ∫ τ in (0:ℝ)..(t1 - t0), (coopExp11 μ₁ μ₂ γ₁ γ₂ τ * ex + coopExp12 μ₁ μ₂ γ₁ γ₂ τ * ew) ≤
      C.refAct z i t1 - xs ∧
    s0 * Real.exp (growthRate μ₁ μ₂ γ₁ γ₂ * (t1 - t0)) -
        ∫ τ in (0:ℝ)..(t1 - t0), (coopExp21 μ₁ μ₂ γ₁ γ₂ τ * ex + coopExp22 μ₁ μ₂ γ₁ γ₂ τ * ew) ≤
      C.refCoordinate z (.inl (i, j)) t1 - ws := by
  have hg := learningRun_growth C z i j h0 h01 h1 hγ₁ hγ₂ P4x P4w
  have he := coopExp_eigen (μ₁ := μ₁) (μ₂ := μ₂) hγ₁ hγ₂ (t1 - t0)
  rw [P5start.1, P5start.2] at hg
  constructor
  · have : coopExp11 μ₁ μ₂ γ₁ γ₂ (t1 - t0) * (s0 * growthDirection μ₁ μ₂ γ₁ γ₂) +
        coopExp12 μ₁ μ₂ γ₁ γ₂ (t1 - t0) * s0 =
        s0 * Real.exp (growthRate μ₁ μ₂ γ₁ γ₂ * (t1 - t0)) * growthDirection μ₁ μ₂ γ₁ γ₂ := by
      linear_combination s0 * he.1
    linarith [hg.1]
  · have : coopExp21 μ₁ μ₂ γ₁ γ₂ (t1 - t0) * (s0 * growthDirection μ₁ μ₂ γ₁ γ₂) +
        coopExp22 μ₁ μ₂ γ₁ γ₂ (t1 - t0) * s0 =
        s0 * Real.exp (growthRate μ₁ μ₂ γ₁ γ₂ * (t1 - t0)) := by
      linear_combination s0 * he.2
    linarith [hg.2]

open Classical in
/-- 04.24 (P1)–(P2), 04.33 (TC1): the complete drift of coordinate k on the reference of draw z
at time t with content i's activity set to x and relation (i,j) set to w, every other coordinate
as on the reference: the drift on a coordinate section of the rectangle. -/
def LearningRun.refDriftAt (C : LearningRun Ω N n T Λ J 𝒩) (z : Ω) (t : ℝ) (i j : Fin N)
    (x w : ℝ) (k : CoordinateIndex (Fin N) n T Λ) : ℝ :=
  assembledDrift C.data.toPhysicalNoiseData.data ((C.reference z).input t)
    ((C.reference z).mode t)
    (Function.update (Function.update (C.refState z t) (.inr (.inl i)) x) (.inl (i, j)) w) k

open Classical in
/-- 04.24 (P1)–(P2): at the reference's own activity and relation the section drift is the
reference drift. -/
theorem LearningRun.refDriftAt_self (C : LearningRun Ω N n T Λ J 𝒩) (z : Ω) (t : ℝ)
    (i j : Fin N) (k : CoordinateIndex (Fin N) n T Λ) :
    C.refDriftAt z t i j (C.refAct z i t) (C.refCoordinate z (.inl (i, j)) t) k =
      C.refDrift z t k := by
  have h1 : C.refAct z i t = C.refState z t (.inr (.inl i)) := rfl
  have h2 : C.refCoordinate z (.inl (i, j)) t = C.refState z t (.inl (i, j)) := rfl
  simp only [LearningRun.refDriftAt, LearningRun.refDrift, h1, h2, Function.update_eq_self]

/-- 04.24 (P4): integrating the coordinate derivatives along the two sides of a rectangle. If
on [x*,x₊]×[w*,w₊] the section x↦g(x,w) has derivative at least a_x and w↦g(x,w) at least
a_w, then g(x,w)≥g(x*,w*)+a_x(x-x*)+a_w(w-w*) there. -/
theorem rectangle_lower {g : ℝ → ℝ → ℝ} {xs ws xm wm ax aw x w : ℝ}
    (dx : ∀ x' ∈ Icc xs xm, ∀ w' ∈ Icc ws wm,
      DifferentiableAt ℝ (fun y ↦ g y w') x' ∧ ax ≤ deriv (fun y ↦ g y w') x')
    (dw : ∀ x' ∈ Icc xs xm, ∀ w' ∈ Icc ws wm,
      DifferentiableAt ℝ (fun y ↦ g x' y) w' ∧ aw ≤ deriv (fun y ↦ g x' y) w')
    (hx : x ∈ Icc xs xm) (hw : w ∈ Icc ws wm) :
    g xs ws + ax * (x - xs) + aw * (w - ws) ≤ g x w := by
  have hxs : xs ∈ Icc xs xm := ⟨le_rfl, hx.1.trans hx.2⟩
  have leg1 := (convex_Icc ws w).mul_sub_le_image_sub_of_le_deriv (f := fun y ↦ g xs y)
    (fun y hy ↦ (dw xs hxs y ⟨hy.1, hy.2.trans hw.2⟩).1.continuousAt.continuousWithinAt)
    (fun y hy ↦ by
      rw [interior_Icc] at hy
      exact (dw xs hxs y ⟨hy.1.le, hy.2.le.trans hw.2⟩).1.differentiableWithinAt)
    (fun y hy ↦ by
      rw [interior_Icc] at hy
      exact (dw xs hxs y ⟨hy.1.le, hy.2.le.trans hw.2⟩).2)
    ws ⟨le_rfl, hw.1⟩ w ⟨hw.1, le_rfl⟩ hw.1
  have leg2 := (convex_Icc xs x).mul_sub_le_image_sub_of_le_deriv (f := fun y ↦ g y w)
    (fun y hy ↦ (dx y ⟨hy.1, hy.2.trans hx.2⟩ w hw).1.continuousAt.continuousWithinAt)
    (fun y hy ↦ by
      rw [interior_Icc] at hy
      exact (dx y ⟨hy.1.le, hy.2.le.trans hx.2⟩ w hw).1.differentiableWithinAt)
    (fun y hy ↦ by
      rw [interior_Icc] at hy
      exact (dx y ⟨hy.1.le, hy.2.le.trans hx.2⟩ w hw).2)
    xs ⟨le_rfl, hx.1⟩ x ⟨hx.1, le_rfl⟩ hx.1
  linarith

/-- 04.24 (P1)–(P2), 04.33 (TC1): the growth rectangle on [t₀,t₁] for content i and its cue
link (i,j) on the reference of draw z. On the rectangle [x*,x₊]×[w*,w₊], including its
coordinate sections, at every time: i's complete I drift has x-derivative at least -μ₁ and
w-derivative at least γ₁; the link's complete II drift has x-derivative at least γ₂ and
w-derivative at least -μ₂ (P1); at the corner (x*,w*) the two drifts are at least -εx and -εw
(P2), all other coordinates and the focus mode as they move on the reference; and the reference
stays below the rectangle's upper sides x₊, w₊ (the enclosure's other exit margins). -/
structure GrowthRectangle (C : LearningRun Ω N n T Λ J 𝒩) (z : Ω) (i j : Fin N)
    (t0 t1 xs ws xm wm μ₁ μ₂ γ₁ γ₂ ex ew : ℝ) : Prop where
  activity_x : ∀ s ∈ Icc t0 t1, ∀ x ∈ Icc xs xm, ∀ w ∈ Icc ws wm,
    DifferentiableAt ℝ (fun y ↦ C.refDriftAt z s i j y w (.inr (.inl i))) x ∧
      -μ₁ ≤ deriv (fun y ↦ C.refDriftAt z s i j y w (.inr (.inl i))) x
  activity_w : ∀ s ∈ Icc t0 t1, ∀ x ∈ Icc xs xm, ∀ w ∈ Icc ws wm,
    DifferentiableAt ℝ (fun y ↦ C.refDriftAt z s i j x y (.inr (.inl i))) w ∧
      γ₁ ≤ deriv (fun y ↦ C.refDriftAt z s i j x y (.inr (.inl i))) w
  link_x : ∀ s ∈ Icc t0 t1, ∀ x ∈ Icc xs xm, ∀ w ∈ Icc ws wm,
    DifferentiableAt ℝ (fun y ↦ C.refDriftAt z s i j y w (.inl (i, j))) x ∧
      γ₂ ≤ deriv (fun y ↦ C.refDriftAt z s i j y w (.inl (i, j))) x
  link_w : ∀ s ∈ Icc t0 t1, ∀ x ∈ Icc xs xm, ∀ w ∈ Icc ws wm,
    DifferentiableAt ℝ (fun y ↦ C.refDriftAt z s i j x y (.inl (i, j))) w ∧
      -μ₂ ≤ deriv (fun y ↦ C.refDriftAt z s i j x y (.inl (i, j))) w
  activity_base : ∀ s ∈ Icc t0 t1, -ex ≤ C.refDriftAt z s i j xs ws (.inr (.inl i))
  link_base : ∀ s ∈ Icc t0 t1, -ew ≤ C.refDriftAt z s i j xs ws (.inl (i, j))
  activity_cap : ∀ s ∈ Icc t0 t1, C.refAct z i s ≤ xm
  link_cap : ∀ s ∈ Icc t0 t1, C.refCoordinate z (.inl (i, j)) s ≤ wm

/-- 04.24 (P4), 04.33 (TC1): inside the rectangle the two complete drifts obey the linear
comparison, derived from (P1)–(P2) by integrating along the rectangle's sides. -/
theorem GrowthRectangle.drifts {C : LearningRun Ω N n T Λ J 𝒩} {z : Ω} {i j : Fin N}
    {t0 t1 xs ws xm wm μ₁ μ₂ γ₁ γ₂ ex ew : ℝ}
    (R : GrowthRectangle C z i j t0 t1 xs ws xm wm μ₁ μ₂ γ₁ γ₂ ex ew) {s : ℝ}
    (hs : s ∈ Icc t0 t1) (hx : xs ≤ C.refAct z i s)
    (hw : ws ≤ C.refCoordinate z (.inl (i, j)) s) :
    -μ₁ * (C.refAct z i s - xs) + γ₁ * (C.refCoordinate z (.inl (i, j)) s - ws) - ex ≤
      C.refDrift z s (.inr (.inl i)) ∧
    γ₂ * (C.refAct z i s - xs) - μ₂ * (C.refCoordinate z (.inl (i, j)) s - ws) - ew ≤
      C.refDrift z s (.inl (i, j)) := by
  have hX : C.refAct z i s ∈ Icc xs xm := ⟨hx, R.activity_cap s hs⟩
  have hW : C.refCoordinate z (.inl (i, j)) s ∈ Icc ws wm := ⟨hw, R.link_cap s hs⟩
  have r1 := rectangle_lower (g := fun x w ↦ C.refDriftAt z s i j x w (.inr (.inl i)))
    (R.activity_x s hs) (R.activity_w s hs) hX hW
  have r2 := rectangle_lower (g := fun x w ↦ C.refDriftAt z s i j x w (.inl (i, j)))
    (R.link_x s hs) (R.link_w s hs) hX hW
  simp only [LearningRun.refDriftAt_self] at r1 r2
  constructor
  · linarith [R.activity_base s hs]
  · linarith [R.link_base s hs]

/-- 04.24 (P4)–(P5), 04.33 (TC1)–(TC2): the positive-mode growth with the drift comparison
derived. From the positive-mode start s₀(v,1) at t₀ and a growth rectangle on [t₀,t₁], if the
comparison's lower right-hand side s₀e^{λ₊τ}(v,1)-D(τ) stays positive in both coordinates for
τ∈[0,t₁-t₀], the reference never leaves the rectangle's lower sides (a first exit would contradict
the comparison at the exit time), so (P4) holds throughout and
X(t₁)≥s₀e^{λ₊(t₁-t₀)}v-D₁, U(t₁)≥s₀e^{λ₊(t₁-t₀)}-D₂. -/
theorem learningRun_positive_mode_derived (C : LearningRun Ω N n T Λ J 𝒩) (z : Ω) (i j : Fin N)
    {t0 t1 xs ws xm wm s0 μ₁ μ₂ γ₁ γ₂ ex ew : ℝ} (h0 : 0 ≤ t0) (h01 : t0 ≤ t1)
    (h1 : t1 ≤ C.horizon) (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂)
    (P1P2 : GrowthRectangle C z i j t0 t1 xs ws xm wm μ₁ μ₂ γ₁ γ₂ ex ew)
    (P5start : C.refAct z i t0 - xs = s0 * growthDirection μ₁ μ₂ γ₁ γ₂ ∧
      C.refCoordinate z (.inl (i, j)) t0 - ws = s0)
    (P4pos : ∀ τ ∈ Icc 0 (t1 - t0),
      (∫ u in (0:ℝ)..τ, (coopExp11 μ₁ μ₂ γ₁ γ₂ u * ex + coopExp12 μ₁ μ₂ γ₁ γ₂ u * ew)) <
        s0 * Real.exp (growthRate μ₁ μ₂ γ₁ γ₂ * τ) * growthDirection μ₁ μ₂ γ₁ γ₂ ∧
      (∫ u in (0:ℝ)..τ, (coopExp21 μ₁ μ₂ γ₁ γ₂ u * ex + coopExp22 μ₁ μ₂ γ₁ γ₂ u * ew)) <
        s0 * Real.exp (growthRate μ₁ μ₂ γ₁ γ₂ * τ)) :
    s0 * Real.exp (growthRate μ₁ μ₂ γ₁ γ₂ * (t1 - t0)) * growthDirection μ₁ μ₂ γ₁ γ₂ -
        ∫ τ in (0:ℝ)..(t1 - t0), (coopExp11 μ₁ μ₂ γ₁ γ₂ τ * ex + coopExp12 μ₁ μ₂ γ₁ γ₂ τ * ew) ≤
      C.refAct z i t1 - xs ∧
    s0 * Real.exp (growthRate μ₁ μ₂ γ₁ γ₂ * (t1 - t0)) -
        ∫ τ in (0:ℝ)..(t1 - t0), (coopExp21 μ₁ μ₂ γ₁ γ₂ τ * ex + coopExp22 μ₁ μ₂ γ₁ γ₂ τ * ew) ≤
      C.refCoordinate z (.inl (i, j)) t1 - ws := by
  have hc (k : CoordinateIndex (Fin N) n T Λ) : Continuous (fun s ↦ C.refCoordinate z k s) :=
    (continuous_apply k).comp ((C.reference z).path.IccExtend C.horizon.coe_nonneg).continuous
  have hXc : Continuous (fun s ↦ C.refAct z i s - xs) := (hc (.inr (.inl i))).sub continuous_const
  have hUc : Continuous (fun s ↦ C.refCoordinate z (.inl (i, j)) s - ws) :=
    (hc (.inl (i, j))).sub continuous_const
  have hstart := P4pos 0 ⟨le_rfl, by linarith⟩
  simp only [intervalIntegral.integral_same, mul_zero, Real.exp_zero, mul_one] at hstart
  -- the reference stays inside the rectangle's lower sides on [t₀,t₁]
  have hpos : ∀ s ∈ Icc t0 t1, 0 < C.refAct z i s - xs ∧
      0 < C.refCoordinate z (.inl (i, j)) s - ws := by
    by_contra hneg
    simp only [not_forall, not_and_or, not_lt] at hneg
    obtain ⟨s1, hs1, hbad1⟩ := hneg
    let bad := Icc t0 t1 ∩ ({s | C.refAct z i s - xs ≤ 0} ∪
      {s | C.refCoordinate z (.inl (i, j)) s - ws ≤ 0})
    have hbadc : IsClosed bad := isClosed_Icc.inter
      ((isClosed_le hXc continuous_const).union (isClosed_le hUc continuous_const))
    have hne : bad.Nonempty := ⟨s1, hs1, hbad1⟩
    have hbdd : BddBelow bad := ⟨t0, fun s hs ↦ hs.1.1⟩
    have hτ := hbadc.csInf_mem hne hbdd
    have hmin : ∀ s ∈ bad, sInf bad ≤ s := fun s hs ↦ csInf_le hbdd hs
    have hτ0 : t0 < sInf bad := by
      rcases eq_or_lt_of_le hτ.1.1 with h | h
      · rcases hτ.2 with h' | h'
        · simp only [mem_ofPred_eq, ← h] at h'
          linarith [P5start.1, hstart.1]
        · simp only [mem_ofPred_eq, ← h] at h'
          linarith [P5start.2, hstart.2]
      · exact h
    have hbefore : ∀ s ∈ Ico t0 (sInf bad), 0 < C.refAct z i s - xs ∧
        0 < C.refCoordinate z (.inl (i, j)) s - ws := by
      intro s hs
      by_contra hn
      simp only [not_and_or, not_lt] at hn
      have := hmin s ⟨⟨hs.1, hs.2.le.trans hτ.1.2⟩, hn⟩
      linarith [hs.2]
    have hclX : Icc t0 (sInf bad) ⊆ {s | 0 ≤ C.refAct z i s - xs} := by
      rw [← closure_Ico hτ0.ne]
      exact (isClosed_le continuous_const hXc).closure_subset_iff.mpr
        fun s hs ↦ (hbefore s hs).1.le
    have hclU : Icc t0 (sInf bad) ⊆ {s | 0 ≤ C.refCoordinate z (.inl (i, j)) s - ws} := by
      rw [← closure_Ico hτ0.ne]
      exact (isClosed_le continuous_const hUc).closure_subset_iff.mpr
        fun s hs ↦ (hbefore s hs).2.le
    have hin : ∀ s ∈ Icc t0 (sInf bad), s ∈ Icc t0 t1 := fun s hs ↦ ⟨hs.1, hs.2.trans hτ.1.2⟩
    have hm := learningRun_positive_mode C z i j h0 hτ.1.1 (hτ.1.2.trans h1) hγ₁ hγ₂
      (fun s hs ↦ (P1P2.drifts (hin s hs) (by linarith [mem_ofPred.mp (hclX hs)])
        (by linarith [mem_ofPred.mp (hclU hs)])).1)
      (fun s hs ↦ (P1P2.drifts (hin s hs) (by linarith [mem_ofPred.mp (hclX hs)])
        (by linarith [mem_ofPred.mp (hclU hs)])).2) P5start
    have hp := P4pos (sInf bad - t0) ⟨by linarith, by linarith [hτ.1.2]⟩
    rcases hτ.2 with h | h
    · simp only [mem_ofPred_eq] at h
      linarith [hm.1, hp.1]
    · simp only [mem_ofPred_eq] at h
      linarith [hm.2, hp.2]
  exact learningRun_positive_mode C z i j h0 h01 h1 hγ₁ hγ₂
    (fun s hs ↦ (P1P2.drifts hs (by linarith [(hpos s hs).1])
      (by linarith [(hpos s hs).2])).1)
    (fun s hs ↦ (P1P2.drifts hs (by linarith [(hpos s hs).1])
      (by linarith [(hpos s hs).2])).2) P5start

/-- 04.24 (P4a): the comparison allowance from t₀ to t when the intervening modes on M cost κ:
the first row of ∫_{t₀}^t e^{H(t-s)}(ε+1_M(s)κ)ds. -/
def modeAllowanceX (μ₁ μ₂ γ₁ γ₂ ex ew κx κw : ℝ) (M : Set ℝ) (t0 t : ℝ) : ℝ :=
  ∫ s in t0..t, (coopExp11 μ₁ μ₂ γ₁ γ₂ (t - s) * (ex + M.indicator (fun _ ↦ κx) s) +
    coopExp12 μ₁ μ₂ γ₁ γ₂ (t - s) * (ew + M.indicator (fun _ ↦ κw) s))

/-- 04.24 (P4a): the second row of the allowance with intervening modes. -/
def modeAllowanceW (μ₁ μ₂ γ₁ γ₂ ex ew κx κw : ℝ) (M : Set ℝ) (t0 t : ℝ) : ℝ :=
  ∫ s in t0..t, (coopExp21 μ₁ μ₂ γ₁ γ₂ (t - s) * (ex + M.indicator (fun _ ↦ κx) s) +
    coopExp22 μ₁ μ₂ γ₁ γ₂ (t - s) * (ew + M.indicator (fun _ ↦ κw) s))

/-- 04.24 (P1)–(P2) with intervening modes: the growth rectangle on [t₀,t₁] for content i and
its cue link (i,j) on the reference of draw z, except on a measurable set M of times (the
intervening modes). Off M, on [x*,x₊]×[w*,w₊]: i's complete I drift has x-derivative at least
-μ₁ and w-derivative at least γ₁, the link's complete II drift x-derivative at least γ₂ and
w-derivative at least -μ₂ (P1), and at the corner the drifts are at least -εx and -εw (P2). On M
those bounds may fail; there the complete drifts are only at least -cx and -cw. Throughout, the
reference stays below the rectangle's upper sides x₊, w₊. -/
structure GrowthModes (C : LearningRun Ω N n T Λ J 𝒩) (z : Ω) (i j : Fin N) (M : Set ℝ)
    (t0 t1 xs ws xm wm μ₁ μ₂ γ₁ γ₂ ex ew cx cw : ℝ) : Prop where
  activity_x : ∀ s ∈ Icc t0 t1, s ∉ M → ∀ x ∈ Icc xs xm, ∀ w ∈ Icc ws wm,
    DifferentiableAt ℝ (fun y ↦ C.refDriftAt z s i j y w (.inr (.inl i))) x ∧
      -μ₁ ≤ deriv (fun y ↦ C.refDriftAt z s i j y w (.inr (.inl i))) x
  activity_w : ∀ s ∈ Icc t0 t1, s ∉ M → ∀ x ∈ Icc xs xm, ∀ w ∈ Icc ws wm,
    DifferentiableAt ℝ (fun y ↦ C.refDriftAt z s i j x y (.inr (.inl i))) w ∧
      γ₁ ≤ deriv (fun y ↦ C.refDriftAt z s i j x y (.inr (.inl i))) w
  link_x : ∀ s ∈ Icc t0 t1, s ∉ M → ∀ x ∈ Icc xs xm, ∀ w ∈ Icc ws wm,
    DifferentiableAt ℝ (fun y ↦ C.refDriftAt z s i j y w (.inl (i, j))) x ∧
      γ₂ ≤ deriv (fun y ↦ C.refDriftAt z s i j y w (.inl (i, j))) x
  link_w : ∀ s ∈ Icc t0 t1, s ∉ M → ∀ x ∈ Icc xs xm, ∀ w ∈ Icc ws wm,
    DifferentiableAt ℝ (fun y ↦ C.refDriftAt z s i j x y (.inl (i, j))) w ∧
      -μ₂ ≤ deriv (fun y ↦ C.refDriftAt z s i j x y (.inl (i, j))) w
  activity_base : ∀ s ∈ Icc t0 t1, s ∉ M → -ex ≤ C.refDriftAt z s i j xs ws (.inr (.inl i))
  link_base : ∀ s ∈ Icc t0 t1, s ∉ M → -ew ≤ C.refDriftAt z s i j xs ws (.inl (i, j))
  activity_mode : ∀ s ∈ Icc t0 t1, s ∈ M → -cx ≤ C.refDrift z s (.inr (.inl i))
  link_mode : ∀ s ∈ Icc t0 t1, s ∈ M → -cw ≤ C.refDrift z s (.inl (i, j))
  activity_cap : ∀ s ∈ Icc t0 t1, C.refAct z i s ≤ xm
  link_cap : ∀ s ∈ Icc t0 t1, C.refCoordinate z (.inl (i, j)) s ≤ wm

/-- 04.24 (P4) with intervening modes: inside the rectangle the two complete drifts obey the
linear comparison with the base costs, plus on M the modes' complete drift costs
κx=cx+γ₁(w₊-w*) and κw=cw+γ₂(x₊-x*), which also cancel the cross-feed the comparison would claim
there. -/
theorem GrowthModes.drifts {C : LearningRun Ω N n T Λ J 𝒩} {z : Ω} {i j : Fin N} {M : Set ℝ}
    {t0 t1 xs ws xm wm μ₁ μ₂ γ₁ γ₂ ex ew cx cw : ℝ}
    (R : GrowthModes C z i j M t0 t1 xs ws xm wm μ₁ μ₂ γ₁ γ₂ ex ew cx cw)
    (hμ₁ : 0 ≤ μ₁) (hμ₂ : 0 ≤ μ₂) (hγ₁ : 0 ≤ γ₁) (hγ₂ : 0 ≤ γ₂) (hex : 0 ≤ ex) (hew : 0 ≤ ew)
    {s : ℝ} (hs : s ∈ Icc t0 t1) (hx : xs ≤ C.refAct z i s)
    (hw : ws ≤ C.refCoordinate z (.inl (i, j)) s) :
    -μ₁ * (C.refAct z i s - xs) + γ₁ * (C.refCoordinate z (.inl (i, j)) s - ws) -
        (ex + M.indicator (fun _ ↦ cx + γ₁ * (wm - ws)) s) ≤ C.refDrift z s (.inr (.inl i)) ∧
    γ₂ * (C.refAct z i s - xs) - μ₂ * (C.refCoordinate z (.inl (i, j)) s - ws) -
        (ew + M.indicator (fun _ ↦ cw + γ₂ * (xm - xs)) s) ≤ C.refDrift z s (.inl (i, j)) := by
  have hxm := R.activity_cap s hs
  have hwm := R.link_cap s hs
  by_cases hM : s ∈ M
  · rw [indicator_of_mem hM, indicator_of_mem hM]
    have m1 := R.activity_mode s hs hM
    have m2 := R.link_mode s hs hM
    have a1 := mul_le_mul_of_nonneg_left (sub_nonneg.mpr hx) hμ₁
    have a2 := mul_le_mul_of_nonneg_left (sub_le_sub_right hwm ws) hγ₁
    have a3 := mul_le_mul_of_nonneg_left (sub_nonneg.mpr hw) hμ₂
    have a4 := mul_le_mul_of_nonneg_left (sub_le_sub_right hxm xs) hγ₂
    constructor <;> nlinarith
  · rw [indicator_of_notMem hM, indicator_of_notMem hM, add_zero, add_zero]
    have hX : C.refAct z i s ∈ Icc xs xm := ⟨hx, hxm⟩
    have hW : C.refCoordinate z (.inl (i, j)) s ∈ Icc ws wm := ⟨hw, hwm⟩
    have r1 := rectangle_lower (g := fun x w ↦ C.refDriftAt z s i j x w (.inr (.inl i)))
      (R.activity_x s hs hM) (R.activity_w s hs hM) hX hW
    have r2 := rectangle_lower (g := fun x w ↦ C.refDriftAt z s i j x w (.inl (i, j)))
      (R.link_x s hs hM) (R.link_w s hs hM) hX hW
    simp only [LearningRun.refDriftAt_self] at r1 r2
    constructor
    · linarith [R.activity_base s hs hM]
    · linarith [R.link_base s hs hM]

/-- 04.24 (P4)–(P5): a growth rectangle with intervening modes on [t₀,t₁] is one on every
subinterval. -/
theorem GrowthModes.mono {C : LearningRun Ω N n T Λ J 𝒩} {z : Ω} {i j : Fin N} {M : Set ℝ}
    {t0 t1 t0' t1' xs ws xm wm μ₁ μ₂ γ₁ γ₂ ex ew cx cw : ℝ}
    (R : GrowthModes C z i j M t0 t1 xs ws xm wm μ₁ μ₂ γ₁ γ₂ ex ew cx cw) (h0 : t0 ≤ t0')
    (h1 : t1' ≤ t1) : GrowthModes C z i j M t0' t1' xs ws xm wm μ₁ μ₂ γ₁ γ₂ ex ew cx cw where
  activity_x s hs := R.activity_x s ⟨h0.trans hs.1, hs.2.trans h1⟩
  activity_w s hs := R.activity_w s ⟨h0.trans hs.1, hs.2.trans h1⟩
  link_x s hs := R.link_x s ⟨h0.trans hs.1, hs.2.trans h1⟩
  link_w s hs := R.link_w s ⟨h0.trans hs.1, hs.2.trans h1⟩
  activity_base s hs := R.activity_base s ⟨h0.trans hs.1, hs.2.trans h1⟩
  link_base s hs := R.link_base s ⟨h0.trans hs.1, hs.2.trans h1⟩
  activity_mode s hs := R.activity_mode s ⟨h0.trans hs.1, hs.2.trans h1⟩
  link_mode s hs := R.link_mode s ⟨h0.trans hs.1, hs.2.trans h1⟩
  activity_cap s hs := R.activity_cap s ⟨h0.trans hs.1, hs.2.trans h1⟩
  link_cap s hs := R.link_cap s ⟨h0.trans hs.1, hs.2.trans h1⟩

/-- 04.24 (P4a): a constant on a measurable set, zero off it, is interval integrable. -/
theorem indicator_const_intervalIntegrable {M : Set ℝ} (hM : MeasurableSet M) (κ a b : ℝ) :
    IntervalIntegrable (M.indicator (fun _ ↦ κ)) volume a b := by
  rw [intervalIntegrable_iff]
  refine IntegrableOn.indicator (integrableOn_const ?_) hM
  rw [uIoc, Real.volume_Ioc]
  exact ENNReal.ofReal_ne_top

/-- 04.24 (P4)–(P5) with intervening modes: from the positive-mode start s₀(v,1) at t₀ and a
growth rectangle with intervening modes on [t₀,t₁], if the comparison's lower right-hand side
s₀e^{λ₊(t-t₀)}(v,1)-D_M(t) stays positive in both coordinates for t∈[t₀,t₁], D_M the allowance
with the modes' costs, the reference never leaves the rectangle's lower sides and
X(t₁)≥s₀e^{λ₊(t₁-t₀)}v-D_{M,1}(t₁), U(t₁)≥s₀e^{λ₊(t₁-t₀)}-D_{M,2}(t₁). -/
theorem learningRun_positive_mode_modes (C : LearningRun Ω N n T Λ J 𝒩) (z : Ω) (i j : Fin N)
    {M : Set ℝ} {t0 t1 xs ws xm wm s0 μ₁ μ₂ γ₁ γ₂ ex ew cx cw : ℝ} (h0 : 0 ≤ t0)
    (h01 : t0 ≤ t1) (h1 : t1 ≤ C.horizon) (hM : MeasurableSet M) (hμ₁ : 0 ≤ μ₁) (hμ₂ : 0 ≤ μ₂)
    (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂) (hex : 0 ≤ ex) (hew : 0 ≤ ew)
    (P1P2 : GrowthModes C z i j M t0 t1 xs ws xm wm μ₁ μ₂ γ₁ γ₂ ex ew cx cw)
    (P5start : C.refAct z i t0 - xs = s0 * growthDirection μ₁ μ₂ γ₁ γ₂ ∧
      C.refCoordinate z (.inl (i, j)) t0 - ws = s0)
    (P4pos : ∀ t ∈ Icc t0 t1,
      modeAllowanceX μ₁ μ₂ γ₁ γ₂ ex ew (cx + γ₁ * (wm - ws)) (cw + γ₂ * (xm - xs)) M t0 t <
        s0 * Real.exp (growthRate μ₁ μ₂ γ₁ γ₂ * (t - t0)) * growthDirection μ₁ μ₂ γ₁ γ₂ ∧
      modeAllowanceW μ₁ μ₂ γ₁ γ₂ ex ew (cx + γ₁ * (wm - ws)) (cw + γ₂ * (xm - xs)) M t0 t <
        s0 * Real.exp (growthRate μ₁ μ₂ γ₁ γ₂ * (t - t0))) :
    s0 * Real.exp (growthRate μ₁ μ₂ γ₁ γ₂ * (t1 - t0)) * growthDirection μ₁ μ₂ γ₁ γ₂ -
        modeAllowanceX μ₁ μ₂ γ₁ γ₂ ex ew (cx + γ₁ * (wm - ws)) (cw + γ₂ * (xm - xs)) M t0 t1 ≤
      C.refAct z i t1 - xs ∧
    s0 * Real.exp (growthRate μ₁ μ₂ γ₁ γ₂ * (t1 - t0)) -
        modeAllowanceW μ₁ μ₂ γ₁ γ₂ ex ew (cx + γ₁ * (wm - ws)) (cw + γ₂ * (xm - xs)) M t0 t1 ≤
      C.refCoordinate z (.inl (i, j)) t1 - ws := by
  set κx := cx + γ₁ * (wm - ws)
  set κw := cw + γ₂ * (xm - xs)
  have hc (k : CoordinateIndex (Fin N) n T Λ) : Continuous (fun s ↦ C.refCoordinate z k s) :=
    (continuous_apply k).comp ((C.reference z).path.IccExtend C.horizon.coe_nonneg).continuous
  have hXc : Continuous (fun s ↦ C.refAct z i s - xs) := (hc (.inr (.inl i))).sub continuous_const
  have hUc : Continuous (fun s ↦ C.refCoordinate z (.inl (i, j)) s - ws) :=
    (hc (.inl (i, j))).sub continuous_const
  have hH := C.horizon.coe_nonneg
  -- the comparison on any [t₀,τ]⊆[t₀,t₁] on which the reference stays in the rectangle
  have comp : ∀ τ ∈ Icc t0 t1, (∀ s ∈ Icc t0 τ, xs ≤ C.refAct z i s ∧
      ws ≤ C.refCoordinate z (.inl (i, j)) s) →
      s0 * Real.exp (growthRate μ₁ μ₂ γ₁ γ₂ * (τ - t0)) * growthDirection μ₁ μ₂ γ₁ γ₂ -
          modeAllowanceX μ₁ μ₂ γ₁ γ₂ ex ew κx κw M t0 τ ≤ C.refAct z i τ - xs ∧
        s0 * Real.exp (growthRate μ₁ μ₂ γ₁ γ₂ * (τ - t0)) -
          modeAllowanceW μ₁ μ₂ γ₁ γ₂ ex ew κx κw M t0 τ ≤
          C.refCoordinate z (.inl (i, j)) τ - ws := by
    intro τ hτ hin
    have hsub : uIcc t0 τ ⊆ uIcc 0 (C.horizon : ℝ) := by
      rw [uIcc_of_le hτ.1, uIcc_of_le hH]; exact Icc_subset_Icc h0 (hτ.2.trans h1)
    let projx : MindState (Fin N) n T Λ →L[ℝ] ℝ := ContinuousLinearMap.proj (.inr (.inl i))
    let projw : MindState (Fin N) n T Λ →L[ℝ] ℝ := ContinuousLinearMap.proj (.inl (i, j))
    have hDX : IntervalIntegrable (fun s ↦ C.refDrift z s (.inr (.inl i))) volume t0 τ :=
      (show IntervalIntegrable (fun s ↦ C.refDrift z s (.inr (.inl i))) volume 0 C.horizon from
        ⟨projx.integrable_comp (C.reference z).integrable.1,
          projx.integrable_comp (C.reference z).integrable.2⟩).mono_set hsub
    have hDU : IntervalIntegrable (fun s ↦ C.refDrift z s (.inl (i, j))) volume t0 τ :=
      (show IntervalIntegrable (fun s ↦ C.refDrift z s (.inl (i, j))) volume 0 C.horizon from
        ⟨projw.integrable_comp (C.reference z).integrable.1,
          projw.integrable_comp (C.reference z).integrable.2⟩).mono_set hsub
    have hg := cooperative_comparison_var (X0 := C.refAct z i t0 - xs)
      (U0 := C.refCoordinate z (.inl (i, j)) t0 - ws) hγ₁ hγ₂ hτ.1 (fun s ↦ C.refAct z i s - xs)
      (fun s ↦ C.refCoordinate z (.inl (i, j)) s - ws) _ _
      (fun s ↦ ex + M.indicator (fun _ ↦ κx) s) (fun s ↦ ew + M.indicator (fun _ ↦ κw) s)
      (intervalIntegrable_const.add (indicator_const_intervalIntegrable hM κx t0 τ))
      (intervalIntegrable_const.add (indicator_const_intervalIntegrable hM κw t0 τ)) hDX hDU
      (fun s hs ↦ by
        rw [learningRun_activity_change C z i h0 hs.1 (hs.2.trans (hτ.2.trans h1))]; ring)
      (fun s hs ↦ by
        have := learningRun_relation_change C z i j h0 hs.1 (hs.2.trans (hτ.2.trans h1))
        linarith)
      (fun s hs ↦ (P1P2.drifts hμ₁ hμ₂ hγ₁.le hγ₂.le hex hew ⟨hs.1, hs.2.trans hτ.2⟩
        (hin s hs).1 (hin s hs).2).1)
      (fun s hs ↦ (P1P2.drifts hμ₁ hμ₂ hγ₁.le hγ₂.le hex hew ⟨hs.1, hs.2.trans hτ.2⟩
        (hin s hs).1 (hin s hs).2).2)
    have he := coopExp_eigen (μ₁ := μ₁) (μ₂ := μ₂) hγ₁ hγ₂ (τ - t0)
    rw [P5start.1, P5start.2] at hg
    unfold modeAllowanceX modeAllowanceW
    constructor
    · have : coopExp11 μ₁ μ₂ γ₁ γ₂ (τ - t0) * (s0 * growthDirection μ₁ μ₂ γ₁ γ₂) +
          coopExp12 μ₁ μ₂ γ₁ γ₂ (τ - t0) * s0 =
          s0 * Real.exp (growthRate μ₁ μ₂ γ₁ γ₂ * (τ - t0)) * growthDirection μ₁ μ₂ γ₁ γ₂ := by
        linear_combination s0 * he.1
      linarith [hg.1]
    · have : coopExp21 μ₁ μ₂ γ₁ γ₂ (τ - t0) * (s0 * growthDirection μ₁ μ₂ γ₁ γ₂) +
          coopExp22 μ₁ μ₂ γ₁ γ₂ (τ - t0) * s0 =
            s0 * Real.exp (growthRate μ₁ μ₂ γ₁ γ₂ * (τ - t0)) := by
        linear_combination s0 * he.2
      linarith [hg.2]
  have hstart := P4pos t0 ⟨le_rfl, h01⟩
  simp only [modeAllowanceX, modeAllowanceW, intervalIntegral.integral_same, sub_self, mul_zero,
    Real.exp_zero, mul_one] at hstart
  -- the reference stays inside the rectangle's lower sides on [t₀,t₁]
  have hpos : ∀ s ∈ Icc t0 t1, 0 < C.refAct z i s - xs ∧
      0 < C.refCoordinate z (.inl (i, j)) s - ws := by
    by_contra hneg
    simp only [not_forall, not_and_or, not_lt] at hneg
    obtain ⟨s1, hs1, hbad1⟩ := hneg
    let bad := Icc t0 t1 ∩ ({s | C.refAct z i s - xs ≤ 0} ∪
      {s | C.refCoordinate z (.inl (i, j)) s - ws ≤ 0})
    have hbadc : IsClosed bad := isClosed_Icc.inter
      ((isClosed_le hXc continuous_const).union (isClosed_le hUc continuous_const))
    have hne : bad.Nonempty := ⟨s1, hs1, hbad1⟩
    have hbdd : BddBelow bad := ⟨t0, fun s hs ↦ hs.1.1⟩
    have hτ := hbadc.csInf_mem hne hbdd
    have hmin : ∀ s ∈ bad, sInf bad ≤ s := fun s hs ↦ csInf_le hbdd hs
    have hτ0 : t0 < sInf bad := by
      rcases eq_or_lt_of_le hτ.1.1 with h | h
      · rcases hτ.2 with h' | h'
        · simp only [mem_ofPred_eq, ← h] at h'
          linarith [P5start.1, hstart.1]
        · simp only [mem_ofPred_eq, ← h] at h'
          linarith [P5start.2, hstart.2]
      · exact h
    have hbefore : ∀ s ∈ Ico t0 (sInf bad), 0 < C.refAct z i s - xs ∧
        0 < C.refCoordinate z (.inl (i, j)) s - ws := by
      intro s hs
      by_contra hn
      simp only [not_and_or, not_lt] at hn
      have := hmin s ⟨⟨hs.1, hs.2.le.trans hτ.1.2⟩, hn⟩
      linarith [hs.2]
    have hclX : Icc t0 (sInf bad) ⊆ {s | 0 ≤ C.refAct z i s - xs} := by
      rw [← closure_Ico hτ0.ne]
      exact (isClosed_le continuous_const hXc).closure_subset_iff.mpr
        fun s hs ↦ (hbefore s hs).1.le
    have hclU : Icc t0 (sInf bad) ⊆ {s | 0 ≤ C.refCoordinate z (.inl (i, j)) s - ws} := by
      rw [← closure_Ico hτ0.ne]
      exact (isClosed_le continuous_const hUc).closure_subset_iff.mpr
        fun s hs ↦ (hbefore s hs).2.le
    have hm := comp (sInf bad) hτ.1 fun s hs ↦
      ⟨by linarith [mem_ofPred.mp (hclX hs)], by linarith [mem_ofPred.mp (hclU hs)]⟩
    have hp := P4pos (sInf bad) hτ.1
    rcases hτ.2 with h | h
    · simp only [mem_ofPred_eq] at h
      linarith [hm.1, hp.1]
    · simp only [mem_ofPred_eq] at h
      linarith [hm.2, hp.2]
  exact comp t1 ⟨h01, le_rfl⟩ fun s hs ↦
    ⟨by linarith [(hpos s hs).1], by linarith [(hpos s hs).2]⟩

/-- For any case of noise. At the constant case this theorem is
`result_04_24_clause_1`. -/
theorem result_04_24_clause_1_general (C : NoiseLearning Ω N n T Λ J 𝒩) (i j r : Fin N)
    (M : Set ℝ)
    {t0 t1 xs ws xm wm s0 μ₁ μ₂ γ₁ γ₂ ex ew cx cw Bx Bw : ℝ} (h0 : 0 ≤ t0) (h01 : t0 ≤ t1)
    (h1 : t1 ≤ C.run.horizon) (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂) (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂)
    (hfeed : μ₁ * μ₂ < γ₁ * γ₂) (hM : MeasurableSet M) (hex : 0 ≤ ex) (hew : 0 ≤ ew)
    (P1P2 : ∀ z ∈ C.run.good,
      GrowthModes C.run z i j M t0 t1 xs ws xm wm μ₁ μ₂ γ₁ γ₂ ex ew cx cw)
    (P4pos : ∀ t ∈ Icc t0 t1,
      modeAllowanceX μ₁ μ₂ γ₁ γ₂ ex ew (cx + γ₁ * (wm - ws)) (cw + γ₂ * (xm - xs)) M t0 t <
        s0 * Real.exp (growthRate μ₁ μ₂ γ₁ γ₂ * (t - t0)) * growthDirection μ₁ μ₂ γ₁ γ₂ ∧
      modeAllowanceW μ₁ μ₂ γ₁ γ₂ ex ew (cx + γ₁ * (wm - ws)) (cw + γ₂ * (xm - xs)) M t0 t <
        s0 * Real.exp (growthRate μ₁ μ₂ γ₁ γ₂ * (t - t0)))
    (P5start : ∀ z ∈ C.run.good, C.run.refAct z i t0 - xs = s0 * growthDirection μ₁ μ₂ γ₁ γ₂ ∧
      C.run.refCoordinate z (.inl (i, j)) t0 - ws = s0)
    (rivalBudget : ∀ z ∈ C.run.good, C.run.refAct z r t1 - C.run.refAct z r t0 ≤ Bx ∧
      C.run.refCoordinate z (.inl (r, j)) t1 - C.run.refCoordinate z (.inl (r, j)) t0 ≤ Bw)
    (P5a : 4 * C.run.control.error < s0 * (Real.exp (growthRate μ₁ μ₂ γ₁ γ₂ * (t1 - t0)) - 1) *
        growthDirection μ₁ μ₂ γ₁ γ₂ -
          modeAllowanceX μ₁ μ₂ γ₁ γ₂ ex ew
            (cx + γ₁ * (wm - ws)) (cw + γ₂ * (xm - xs)) M t0 t1 - Bx ∧
      4 * C.run.control.error < s0 * (Real.exp (growthRate μ₁ μ₂ γ₁ γ₂ * (t1 - t0)) - 1) -
        modeAllowanceW μ₁ μ₂ γ₁ γ₂ ex ew (cx + γ₁ * (wm - ws)) (cw + γ₂ * (xm - xs)) M t0 t1 - Bw) :
    0 < growthRate μ₁ μ₂ γ₁ γ₂ ∧
    1 - C.run.control.failure ≤ C.run.data.μ.real {z |
      C.run.coordinate z (.inr (.inl i)) t0 - C.run.coordinate z (.inr (.inl r)) t0 <
        C.run.coordinate z (.inr (.inl i)) t1 - C.run.coordinate z (.inr (.inl r)) t1 ∧
      C.run.coordinate z (.inl (i, j)) t0 - C.run.coordinate z (.inl (r, j)) t0 <
        C.run.coordinate z (.inl (i, j)) t1 - C.run.coordinate z (.inl (r, j)) t1} := by
  refine ⟨(growthRate_pos_iff hμ₁ hμ₂ hγ₁ hγ₂).2 hfeed, ?_⟩
  have hs : t0 ∈ Icc 0 (C.run.horizon : ℝ) := ⟨h0, h01.trans h1⟩
  have ht : t1 ∈ Icc 0 (C.run.horizon : ℝ) := ⟨h0.trans h01, h1⟩
  have hm := fun z hz ↦ learningRun_positive_mode_modes C.run z i j h0 h01 h1 hM hμ₁.le hμ₂.le
    hγ₁ hγ₂ hex hew (P1P2 z hz) (P5start z hz) P4pos
  have hexp1 : s0 * (Real.exp (growthRate μ₁ μ₂ γ₁ γ₂ * (t1 - t0)) - 1) *
      growthDirection μ₁ μ₂ γ₁ γ₂ = s0 * Real.exp (growthRate μ₁ μ₂ γ₁ γ₂ * (t1 - t0)) *
        growthDirection μ₁ μ₂ γ₁ γ₂ - s0 * growthDirection μ₁ μ₂ γ₁ γ₂ := by ring
  have hx := learningRun_lead_growth C.run (.inr (.inl i)) (.inr (.inl r)) hs ht fun z hz ↦ by
    obtain ⟨m1, -⟩ := hm z hz
    obtain ⟨s1, -⟩ := P5start z hz
    obtain ⟨b1, -⟩ := rivalBudget z hz
    unfold LearningRun.refAct at m1 s1 b1
    linarith [P5a.1]
  have hw := learningRun_lead_growth C.run (.inl (i, j)) (.inl (r, j)) hs ht fun z hz ↦ by
    obtain ⟨-, m2⟩ := hm z hz
    obtain ⟨-, s2⟩ := P5start z hz
    obtain ⟨-, b2⟩ := rivalBudget z hz
    linarith [P5a.2]
  exact (learningRun_good_spec C.run).2.1.trans (measureReal_mono fun z hz ↦ ⟨hx z hz, hw z hz⟩)

/-- 04.24 (P5b): a product of two quantities each within E of nonnegative reference values
x,y lies within E(x+y)+E² of xy. -/
theorem product_error {x y X Y E : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hX : |X - x| ≤ E)
    (hY : |Y - y| ≤ E) :
    x * y - E * (x + y) - E ^ 2 ≤ X * Y ∧ X * Y ≤ x * y + E * (x + y) + E ^ 2 := by
  have hE : 0 ≤ E := (abs_nonneg _).trans hX
  have hab : |(X - x) * (Y - y)| ≤ E ^ 2 := by
    rw [abs_mul, sq]; exact mul_le_mul hX hY (abs_nonneg _) hE
  have h1 := abs_le.mp hab
  have hX' := abs_le.mp hX
  have hY' := abs_le.mp hY
  have e : X * Y = x * y + x * (Y - y) + y * (X - x) + (X - x) * (Y - y) := by ring
  have b1 := mul_le_mul_of_nonneg_left hY'.1 hx
  have b2 := mul_le_mul_of_nonneg_left hY'.2 hx
  have b3 := mul_le_mul_of_nonneg_left hX'.1 hy
  have b4 := mul_le_mul_of_nonneg_left hX'.2 hy
  constructor <;> nlinarith

/-- For any case of noise. At the constant case this theorem is
`result_04_24_clause_2`. -/
theorem result_04_24_clause_2_general (C : NoiseLearning Ω N n T Λ J 𝒩) (i j : Fin N)
    (M : Set ℝ)
    {t0 t1 xs ws xm wm s0 μ₁ μ₂ γ₁ γ₂ ex ew cx cw zm Bj Xc : ℝ} (h0 : 0 ≤ t0) (h01 : t0 ≤ t1)
    (h1 : t1 ≤ C.run.horizon) (hμ₁ : 0 ≤ μ₁) (hμ₂ : 0 ≤ μ₂) (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂)
    (hM : MeasurableSet M) (hex : 0 ≤ ex) (hew : 0 ≤ ew)
    (P1P2 : ∀ z ∈ C.run.good,
      GrowthModes C.run z i j M t0 t1 xs ws xm wm μ₁ μ₂ γ₁ γ₂ ex ew cx cw)
    (P4pos : ∀ t ∈ Icc t0 t1,
      modeAllowanceX μ₁ μ₂ γ₁ γ₂ ex ew (cx + γ₁ * (wm - ws)) (cw + γ₂ * (xm - xs)) M t0 t <
        s0 * Real.exp (growthRate μ₁ μ₂ γ₁ γ₂ * (t - t0)) * growthDirection μ₁ μ₂ γ₁ γ₂ ∧
      modeAllowanceW μ₁ μ₂ γ₁ γ₂ ex ew (cx + γ₁ * (wm - ws)) (cw + γ₂ * (xm - xs)) M t0 t <
        s0 * Real.exp (growthRate μ₁ μ₂ γ₁ γ₂ * (t - t0)))
    (P5start : ∀ z ∈ C.run.good, C.run.refAct z i t0 - xs = s0 * growthDirection μ₁ μ₂ γ₁ γ₂ ∧
      C.run.refCoordinate z (.inl (i, j)) t0 - ws = s0)
    (cueFloor : ∀ z ∈ C.run.good, zm ≤ C.run.refAct z j t1)
    (cueLoss : ∀ z ∈ C.run.good, C.run.refAct z j t0 - C.run.refAct z j t1 ≤ Bj)
    (activityCap : ∀ z ∈ C.run.good, C.run.refAct z i t0 ≤ Xc ∧ C.run.refAct z i t1 ≤ Xc ∧
      C.run.refAct z j t0 ≤ Xc ∧ C.run.refAct z j t1 ≤ Xc)
    (hzm : 0 ≤ zm)
    (P5b : 4 * C.run.control.error * Xc + 2 * C.run.control.error ^ 2 <
      zm * (s0 * (Real.exp (growthRate μ₁ μ₂ γ₁ γ₂ * (t1 - t0)) - 1) *
        growthDirection μ₁ μ₂ γ₁ γ₂ -
          modeAllowanceX μ₁ μ₂ γ₁ γ₂ ex ew (cx + γ₁ * (wm - ws)) (cw + γ₂ * (xm - xs)) M t0 t1) -
        (xs + s0 * growthDirection μ₁ μ₂ γ₁ γ₂) * Bj)
    (hGx : 0 ≤ s0 * (Real.exp (growthRate μ₁ μ₂ γ₁ γ₂ * (t1 - t0)) - 1) *
        growthDirection μ₁ μ₂ γ₁ γ₂ -
          modeAllowanceX μ₁ μ₂ γ₁ γ₂ ex ew (cx + γ₁ * (wm - ws)) (cw + γ₂ * (xm - xs)) M t0 t1) :
    1 - C.run.control.failure ≤ C.run.data.μ.real {z |
      s0 * Real.exp (growthRate μ₁ μ₂ γ₁ γ₂ * (t1 - t0)) -
          modeAllowanceW μ₁ μ₂ γ₁ γ₂ ex ew (cx + γ₁ * (wm - ws)) (cw + γ₂ * (xm - xs)) M t0 t1 -
          C.run.control.error ≤ C.run.coordinate z (.inl (i, j)) t1 - ws ∧
      C.run.coordinate z (.inr (.inl i)) t0 * C.run.coordinate z (.inr (.inl j)) t0 <
        C.run.coordinate z (.inr (.inl i)) t1 * C.run.coordinate z (.inr (.inl j)) t1} := by
  refine (learningRun_good_spec C.run).2.1.trans (measureReal_mono ?_)
  intro z hz
  have hs : t0 ∈ Icc 0 (C.run.horizon : ℝ) := ⟨h0, h01.trans h1⟩
  have ht : t1 ∈ Icc 0 (C.run.horizon : ℝ) := ⟨h0.trans h01, h1⟩
  obtain ⟨m1, m2⟩ := learningRun_positive_mode_modes C.run z i j h0 h01 h1 hM hμ₁ hμ₂ hγ₁ hγ₂
    hex hew (P1P2 z hz) (P5start z hz) P4pos
  obtain ⟨s1, -⟩ := P5start z hz
  obtain ⟨c1, c2, c3, c4⟩ := activityCap z hz
  have hw := abs_le.mp (learningRun_coordinate_distance C.run z hz (.inl (i, j)) t1 ht)
  have di0' := learningRun_coordinate_distance C.run z hz (.inr (.inl i)) t0 hs
  have di1' := learningRun_coordinate_distance C.run z hz (.inr (.inl i)) t1 ht
  have dj0' := learningRun_coordinate_distance C.run z hz (.inr (.inl j)) t0 hs
  have dj1' := learningRun_coordinate_distance C.run z hz (.inr (.inl j)) t1 ht
  have hE : 0 ≤ C.run.control.error := (abs_nonneg _).trans
    (learningRun_coordinate_distance C.run z hz (.inr (.inl i)) t0 hs)
  refine ⟨by linarith [hw.1], ?_⟩
  have nn (k : Fin N) (t : ℝ) : 0 ≤ C.run.refAct z k t := learningRun_refAct_nonneg C.run z k t
  have hexp1 : s0 * (Real.exp (growthRate μ₁ μ₂ γ₁ γ₂ * (t1 - t0)) - 1) *
      growthDirection μ₁ μ₂ γ₁ γ₂ = s0 * Real.exp (growthRate μ₁ μ₂ γ₁ γ₂ * (t1 - t0)) *
        growthDirection μ₁ μ₂ γ₁ γ₂ - s0 * growthDirection μ₁ μ₂ γ₁ γ₂ := by ring
  have hgx : s0 * (Real.exp (growthRate μ₁ μ₂ γ₁ γ₂ * (t1 - t0)) - 1) *
      growthDirection μ₁ μ₂ γ₁ γ₂ -
        modeAllowanceX μ₁ μ₂ γ₁ γ₂ ex ew (cx + γ₁ * (wm - ws)) (cw + γ₂ * (xm - xs)) M t0 t1 ≤
      C.run.refAct z i t1 - C.run.refAct z i t0 := by linarith
  have hlj := cueLoss z hz
  have hfl := cueFloor z hz
  have href : zm * (s0 * (Real.exp (growthRate μ₁ μ₂ γ₁ γ₂ * (t1 - t0)) - 1) *
      growthDirection μ₁ μ₂ γ₁ γ₂ -
        modeAllowanceX μ₁ μ₂ γ₁ γ₂ ex ew (cx + γ₁ * (wm - ws)) (cw + γ₂ * (xm - xs)) M t0 t1) -
      (xs + s0 * growthDirection μ₁ μ₂ γ₁ γ₂) * Bj ≤
      C.run.refAct z i t1 * C.run.refAct z j t1 - C.run.refAct z i t0 * C.run.refAct z j t0 := by
    have hx0 : C.run.refAct z i t0 = xs + s0 * growthDirection μ₁ μ₂ γ₁ γ₂ := by linarith
    have e1 : C.run.refAct z i t1 * C.run.refAct z j t1 -
        C.run.refAct z i t0 * C.run.refAct z j t0 =
        (C.run.refAct z i t1 - C.run.refAct z i t0) * C.run.refAct z j t1 +
          C.run.refAct z i t0 * (C.run.refAct z j t1 - C.run.refAct z j t0) := by ring
    rw [e1, ← hx0]
    have m := mul_le_mul hgx hfl hzm (by linarith [hgx, hGx])
    have m' := mul_le_mul_of_nonneg_left hlj (nn i t0)
    nlinarith
  have pr1 := (product_error (nn i t1) (nn j t1) di1' dj1').1
  have pr0 := (product_error (nn i t0) (nn j t0) di0' dj0').2
  have q1 : C.run.control.error * (C.run.refAct z i t1 + C.run.refAct z j t1) ≤
      C.run.control.error * (2 * Xc) := mul_le_mul_of_nonneg_left (by linarith) hE
  have q0 : C.run.control.error * (C.run.refAct z i t0 + C.run.refAct z j t0) ≤
      C.run.control.error * (2 * Xc) := mul_le_mul_of_nonneg_left (by linarith) hE
  linarith

/-- For any case of noise. At the constant case this theorem is
`result_04_24_clause_4`. -/
theorem result_04_24_clause_4_general (C : NoiseLearning Ω N n T Λ J 𝒩) (i j : Fin N)
    (M : Set ℝ) {t1 xs ws xm wm s0 μ₁ μ₂ γ₁ γ₂ ex ew cx cw Dstar : ℝ} (h1 : t1 ≤ C.run.horizon)
    (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂) (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂) (hfeed : μ₁ * μ₂ < γ₁ * γ₂)
    (hs0 : 0 < s0) (hM : MeasurableSet M) (hex : 0 ≤ ex) (hew : 0 ≤ ew)
    (P1P2 : ∀ z ∈ C.run.good,
      GrowthModes C.run z i j M 0 t1 xs ws xm wm μ₁ μ₂ γ₁ γ₂ ex ew cx cw)
    (P5start : ∀ z ∈ C.run.good, C.run.refAct z i 0 - xs = s0 * growthDirection μ₁ μ₂ γ₁ γ₂ ∧
      C.run.refCoordinate z (.inl (i, j)) 0 - ws = s0)
    (P4pos : ∀ t ∈ Icc 0 t1,
      modeAllowanceX μ₁ μ₂ γ₁ γ₂ ex ew (cx + γ₁ * (wm - ws)) (cw + γ₂ * (xm - xs)) M 0 t <
        s0 * Real.exp (growthRate μ₁ μ₂ γ₁ γ₂ * t) * growthDirection μ₁ μ₂ γ₁ γ₂ ∧
      modeAllowanceW μ₁ μ₂ γ₁ γ₂ ex ew (cx + γ₁ * (wm - ws)) (cw + γ₂ * (xm - xs)) M 0 t <
        s0 * Real.exp (growthRate μ₁ μ₂ γ₁ γ₂ * t))
    (Dbound : ∀ t ∈ Icc 0 t1,
      modeAllowanceX μ₁ μ₂ γ₁ γ₂ ex ew (cx + γ₁ * (wm - ws)) (cw + γ₂ * (xm - xs)) M 0 t ≤ Dstar ∧
      modeAllowanceW μ₁ μ₂ γ₁ γ₂ ex ew (cx + γ₁ * (wm - ws)) (cw + γ₂ * (xm - xs)) M 0 t ≤ Dstar) :
    1 - C.run.control.failure ≤ C.run.data.μ.real {z | ∀ k t,
      ((C.run.focus z).search k).event = some (t, i) → t ≤ t1 →
        s0 * Real.exp (growthRate μ₁ μ₂ γ₁ γ₂ * t) * growthDirection μ₁ μ₂ γ₁ γ₂ - Dstar -
            C.run.control.error ≤ C.run.coordinate z (.inr (.inl i)) t - xs ∧
        s0 * Real.exp (growthRate μ₁ μ₂ γ₁ γ₂ * t) - Dstar - C.run.control.error ≤
          C.run.coordinate z (.inl (i, j)) t - ws ∧
        (k : ℝ) * C.run.data.pause true ≤ t ∧
        growthRate μ₁ μ₂ γ₁ γ₂ * t ≤
          Real.log ((xm - xs + Dstar) / (s0 * growthDirection μ₁ μ₂ γ₁ γ₂)) ∧
        growthRate μ₁ μ₂ γ₁ γ₂ * t ≤ Real.log ((wm - ws + Dstar) / s0)} := by
  have hv := (growthDirection_eigen hμ₁ hμ₂ hγ₁ hγ₂ hfeed).1
  refine (learningRun_good_spec C.run).2.1.trans (measureReal_mono ?_)
  intro z hz k t he ht1
  have hρ : 0 < C.run.data.pause true := (C.run.focus z).positive_pause
  have hkt : (k : ℝ) * C.run.data.pause true ≤ t :=
    nativeSchedule_slot_time (C.run.focus z) k t i he
  have ht0 : 0 ≤ t := (mul_nonneg (Nat.cast_nonneg k) hρ.le).trans hkt
  obtain ⟨m1, m2⟩ := learningRun_positive_mode_modes C.run z i j le_rfl ht0 (ht1.trans h1) hM
    hμ₁.le hμ₂.le hγ₁ hγ₂ hex hew ((P1P2 z hz).mono le_rfl ht1) (P5start z hz)
    (fun u hu ↦ by rw [sub_zero]; exact P4pos u ⟨hu.1, hu.2.trans ht1⟩)
  rw [sub_zero] at m1 m2
  obtain ⟨D1, D2⟩ := Dbound t ⟨ht0, ht1⟩
  have htm : t ∈ Icc 0 (C.run.horizon : ℝ) := ⟨ht0, ht1.trans h1⟩
  have dx := abs_le.mp (learningRun_coordinate_distance C.run z hz (.inr (.inl i)) t htm)
  have dw := abs_le.mp (learningRun_coordinate_distance C.run z hz (.inl (i, j)) t htm)
  have cx := (P1P2 z hz).activity_cap t ⟨ht0, ht1⟩
  have cw := (P1P2 z hz).link_cap t ⟨ht0, ht1⟩
  unfold LearningRun.refAct at m1 cx
  have hsv : 0 < s0 * growthDirection μ₁ μ₂ γ₁ γ₂ := mul_pos hs0 hv
  have e1 : Real.exp (growthRate μ₁ μ₂ γ₁ γ₂ * t) ≤
      (xm - xs + Dstar) / (s0 * growthDirection μ₁ μ₂ γ₁ γ₂) := by
    rw [le_div_iff₀ hsv]; nlinarith
  have e2 : Real.exp (growthRate μ₁ μ₂ γ₁ γ₂ * t) ≤ (wm - ws + Dstar) / s0 := by
    rw [le_div_iff₀ hs0]; nlinarith
  refine ⟨by linarith [dx.1], by linarith [dw.1], hkt, ?_, ?_⟩
  · have := Real.log_le_log (Real.exp_pos _) e1
    rwa [Real.log_exp] at this
  · have := Real.log_le_log (Real.exp_pos _) e2
    rwa [Real.log_exp] at this

/-- For any case of noise. At the constant case this theorem is
`result_04_33_clause_1`. -/
theorem result_04_33_clause_1_general (C : NoiseLearning Ω N n T Λ J 𝒩) (k : ℕ)
    (wrong cue : Fin N) {tex p U xs ws xm wm s0 μ₁ μ₂ γ₁ γ₂ ex ew F ellW Wneed acue : ℝ}
    (htex : 0 ≤ tex) (htp : tex ≤ p) (hUH : U ≤ C.run.horizon)
    (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂) (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂) (hfeed : μ₁ * μ₂ < γ₁ * γ₂)
    (hs0 : 0 < s0)
    (TC1 : ∀ z ∈ C.run.good,
      GrowthRectangle C.run z wrong cue 0 tex xs ws xm wm μ₁ μ₂ γ₁ γ₂ ex ew)
    (TC1pos : ∀ τ ∈ Icc 0 tex,
      (∫ u in (0:ℝ)..τ, (coopExp11 μ₁ μ₂ γ₁ γ₂ u * ex + coopExp12 μ₁ μ₂ γ₁ γ₂ u * ew)) <
        s0 * Real.exp (growthRate μ₁ μ₂ γ₁ γ₂ * τ) * growthDirection μ₁ μ₂ γ₁ γ₂ ∧
      (∫ u in (0:ℝ)..τ, (coopExp21 μ₁ μ₂ γ₁ γ₂ u * ex + coopExp22 μ₁ μ₂ γ₁ γ₂ u * ew)) <
        s0 * Real.exp (growthRate μ₁ μ₂ γ₁ γ₂ * τ))
    (TC2start : ∀ z ∈ C.run.good,
      C.run.refAct z wrong 0 - xs = s0 * growthDirection μ₁ μ₂ γ₁ γ₂ ∧
      C.run.refCoordinate z (.inl (wrong, cue)) 0 - ws = s0)
    (hF : 0 ≤ F) (TC4retention : ∀ z ∈ C.run.good, ∀ s ∈ Icc tex U,
      -F ≤ C.run.refDrift z s (.inl (wrong, cue)))
    (TC4allowance : (∫ τ in (0:ℝ)..tex,
      (coopExp21 μ₁ μ₂ γ₁ γ₂ τ * ex + coopExp22 μ₁ μ₂ γ₁ γ₂ τ * ew)) + F * (U - tex) ≤ ellW)
    (TC5 : 1 / growthRate μ₁ μ₂ γ₁ γ₂ * Real.log (max 1 ((Wneed + ellW - ws) / s0)) < tex)
    (readCue : ∀ z ∈ C.run.good, ∀ s ∈ Ioc p U, acue ≤ C.run.refAct z cue s)
    (TC3 : ∀ z ∈ C.run.good, LinkedWindow C.run z wrong cue p U Wneed acue)
    (TC6release : ∀ z ∈ C.run.good,
      p ≤ (C.run.schedule z).release k ∧ (C.run.schedule z).release k ≤ U) :
    1 - C.run.control.failure ≤ C.run.data.μ.real (C.run.act k wrong p U) := by
  have hlam := (growthRate_pos_iff hμ₁ hμ₂ hγ₁ hγ₂).2 hfeed
  have hlog : Real.log (max 1 ((Wneed + ellW - ws) / s0)) <
      growthRate μ₁ μ₂ γ₁ γ₂ * tex := by
    have h := mul_lt_mul_of_pos_left TC5 hlam
    rwa [← mul_assoc, mul_one_div_cancel hlam.ne', one_mul] at h
  have hexp : (Wneed + ellW - ws) / s0 < Real.exp (growthRate μ₁ μ₂ γ₁ γ₂ * tex) :=
    lt_of_le_of_lt (le_max_right 1 _)
      ((Real.log_lt_iff_lt_exp (lt_of_lt_of_le one_pos (le_max_left _ _))).mp hlog)
  have hneed : Wneed + ellW - ws < s0 * Real.exp (growthRate μ₁ μ₂ γ₁ γ₂ * tex) := by
    rw [div_lt_iff₀ hs0] at hexp; linarith
  refine (learningRun_good_spec C.run).2.1.trans (measureReal_mono ?_)
  intro z hz
  have hpU := (TC3 z hz).phase_le
  obtain ⟨-, m2⟩ := learningRun_positive_mode_derived C.run z wrong cue le_rfl htex
    (htp.trans (hpU.trans hUH)) hγ₁ hγ₂ (TC1 z hz) (TC2start z hz)
    fun τ hτ ↦ TC1pos τ (by simpa using hτ)
  rw [sub_zero] at m2
  have hlink : ∀ s ∈ Ioc p U, Wneed ≤ C.run.refCoordinate z (.inl (wrong, cue)) s := by
    intro s hs
    have hr := learningRun_relation_lower C.run z wrong cue htex (htp.trans hs.1.le)
      (hs.2.trans hUH) fun u hu ↦ TC4retention z hz u ⟨hu.1, hu.2.trans hs.2⟩
    nlinarith [hs.1, hs.2]
  exact learningRun_window_at C.run z hz k wrong ((TC3 z hz).toWindow hlink (readCue z hz)).margins
    (TC6release z hz)

/-- For any case of noise. At the constant case this theorem is
`result_04_32_clause_2`. -/
theorem result_04_32_clause_2_general (C : NoiseLearning Ω N n T Λ J 𝒩) (c : Fin N)
    (neutral money : Finset (Fin N)) (b : Fin n) (a : T) {TF S Ac Bc A0 B0 Lc L0 bv : ℝ}
    (hTF : 0 ≤ TF) (hS : TF ≤ S) (hSH : S ≤ C.run.horizon)
    (identityResponse : ∀ δ : Fin n → ℝ, C.run.data.toPhysicalNoiseData.data.response δ = δ)
    (unvalued : ∀ z ∈ C.run.good, C.run.coordinate z (.inr (.inr (.inl (c, b, a)))) 0 = 0 ∧
      ∀ k ∈ neutral, C.run.coordinate z (.inr (.inr (.inl (k, b, a)))) 0 = 0)
    (C1money : ∀ z ∈ C.run.good, Ac ≤ ∫ s in (0:ℝ)..TF,
      actualPresence (C.run.data.toPhysicalNoiseData.globalData z) c s *
        C.run.actForecast z money a b s)
    (C1rest : ∀ z ∈ C.run.good, ∫ s in (0:ℝ)..TF,
      actualPresence (C.run.data.toPhysicalNoiseData.globalData z) c s *
        max (-(C.run.actSurprise z a b s - C.run.actForecast z money a b s)) 0 ≤ Bc)
    (C2money : ∀ z ∈ C.run.good, ∀ k ∈ neutral, |∫ s in (0:ℝ)..TF,
      actualPresence (C.run.data.toPhysicalNoiseData.globalData z) k s *
        C.run.actForecast z money a b s| ≤ A0)
    (C2rest : ∀ z ∈ C.run.good, ∀ k ∈ neutral, ∫ s in (0:ℝ)..TF,
      actualPresence (C.run.data.toPhysicalNoiseData.globalData z) k s *
        |C.run.actSurprise z a b s - C.run.actForecast z money a b s| ≤ B0)
    (trainingNoise : C.run.noiseAllowance (.inr (.inr (.inl (c, b, a)))) ≤ bv ∧
      ∀ k ∈ neutral, C.run.noiseAllowance (.inr (.inr (.inl (k, b, a)))) ≤ bv)
    (laterChanges : ∀ z ∈ C.run.good,
      C.run.data.toPhysicalNoiseData.data.η b * (∫ s in TF..S,
        |actualPresence (C.run.data.toPhysicalNoiseData.globalData z) c s *
          C.run.actSurprise z a b s|) +
        2 * C.run.noiseAllowance (.inr (.inr (.inl (c, b, a)))) ≤ Lc ∧
      ∀ k ∈ neutral, C.run.data.toPhysicalNoiseData.data.η b * (∫ s in TF..S,
        |actualPresence (C.run.data.toPhysicalNoiseData.globalData z) k s *
          C.run.actSurprise z a b s|) +
        2 * C.run.noiseAllowance (.inr (.inr (.inl (k, b, a)))) ≤ L0)
    (C3 : C.run.data.toPhysicalNoiseData.data.η b * (A0 + B0) + bv + L0 <
      C.run.data.toPhysicalNoiseData.data.η b * (Ac - Bc) - bv - Lc) :
    1 - C.run.control.failure ≤ C.run.data.μ.real {z | ∀ t ∈ Icc TF S,
      C.run.data.toPhysicalNoiseData.data.η b * (Ac - Bc) - bv - Lc ≤
        C.run.coordinate z (.inr (.inr (.inl (c, b, a)))) t ∧
      ∀ k ∈ neutral, |C.run.coordinate z (.inr (.inr (.inl (k, b, a)))) t| ≤
          C.run.data.toPhysicalNoiseData.data.η b * (A0 + B0) + bv + L0 ∧
        |C.run.coordinate z (.inr (.inr (.inl (k, b, a)))) t| <
          C.run.coordinate z (.inr (.inr (.inl (c, b, a)))) t} := by
  have hη := C.experiment.admission.learning_positive b
  have hpres (z : Ω) (k : Fin N) (s : ℝ) :
      0 ≤ actualPresence (C.run.data.toPhysicalNoiseData.globalData z) k s :=
    C.experiment.admission.presence_nonnegative _
      (fun l ↦ ((C.run.data.toPhysicalNoiseData.globalData z).realPath s).property.2 k l)
  refine (learningRun_good_spec C.run).2.1.trans (measureReal_mono ?_)
  intro z hz t ht
  set η := C.run.data.toPhysicalNoiseData.data.η b with hηdef
  set G := C.run.data.toPhysicalNoiseData.globalData z with hG
  have hη' : 0 < η := hη
  have htH : t ≤ C.run.horizon := ht.2.trans hSH
  have hTFH : TF ≤ C.run.horizon := ht.1.trans htH
  -- each colour's value: trained part at T_F, then later changes
  have hcolour (k : Fin N) (h0 : C.run.coordinate z (.inr (.inr (.inl (k, b, a)))) 0 = 0)
      (L : ℝ) (hL : η * (∫ s in TF..S, |actualPresence G k s * C.run.actSurprise z a b s|) +
        2 * C.run.noiseAllowance (.inr (.inr (.inl (k, b, a)))) ≤ L) :
      |C.run.coordinate z (.inr (.inr (.inl (k, b, a)))) t -
        η * ((∫ s in (0:ℝ)..TF, actualPresence G k s * C.run.actForecast z money a b s) +
          ∫ s in (0:ℝ)..TF, actualPresence G k s *
            (C.run.actSurprise z a b s - C.run.actForecast z money a b s))| ≤
        C.run.noiseAllowance (.inr (.inr (.inl (k, b, a)))) + L := by
    obtain ⟨hPSt, -, hTFv, hinc⟩ := learningRun_actual_trained_value C.run identityResponse z k
      money b a hη hTF ht.1 h0
    have hPS : IntervalIntegrable (fun s ↦ actualPresence G k s * C.run.actSurprise z a b s)
        volume TF S := by
      obtain ⟨hPSS, -⟩ := learningRun_actual_trained_value C.run identityResponse z k money b a hη
        hTF hS h0
      have hsub : uIcc TF S ⊆ uIcc 0 S := by
        rw [uIcc_of_le hS, uIcc_of_le (hTF.trans hS)]
        exact Icc_subset_Icc hTF le_rfl
      exact hPSS.mono_set hsub
    have hmono : |∫ s in TF..t, actualPresence G k s * C.run.actSurprise z a b s| ≤
        ∫ s in TF..S, |actualPresence G k s * C.run.actSurprise z a b s| :=
      (intervalIntegral.abs_integral_le_integral_abs ht.1).trans
        (intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2
          (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _) hPS.abs)
    have hd1 := learningRun_driver_bound C.run hz (.inr (.inr (.inl (k, b, a)))) hTFH
    have hd2 := learningRun_driver_bound C.run hz (.inr (.inr (.inl (k, b, a)))) htH
    rw [show C.run.coordinate z (.inr (.inr (.inl (k, b, a)))) t =
      C.run.coordinate z (.inr (.inr (.inl (k, b, a)))) TF +
        (C.run.coordinate z (.inr (.inr (.inl (k, b, a)))) t -
          C.run.coordinate z (.inr (.inr (.inl (k, b, a)))) TF) by ring, hinc, hTFv]
    have hm2 := mul_le_mul_of_nonneg_left hmono hη'.le
    have habs0 : |η * ∫ s in TF..t, actualPresence G k s * C.run.actSurprise z a b s| ≤
        η * ∫ s in TF..S, |actualPresence G k s * C.run.actSurprise z a b s| := by
      rw [abs_mul, abs_of_pos hη']; exact hm2
    have habs := abs_le.mp habs0
    rw [abs_le] at hd1 hd2 ⊢
    constructor <;> linarith [habs.1, habs.2]
  -- the trained colour: its forecast and rest parts
  obtain ⟨-, hPF, -, -⟩ := learningRun_actual_trained_value C.run identityResponse z c money b a hη
    hTF le_rfl (unvalued z hz).1
  obtain ⟨hPS, -, -, -⟩ := learningRun_actual_trained_value C.run identityResponse z c money b a hη
    hTF le_rfl (unvalued z hz).1
  have hrest : -Bc ≤ ∫ s in (0:ℝ)..TF, actualPresence G c s *
      (C.run.actSurprise z a b s - C.run.actForecast z money a b s) := by
    have hPSF : IntervalIntegrable (fun s ↦ actualPresence G c s *
        (C.run.actSurprise z a b s - C.run.actForecast z money a b s)) volume 0 TF :=
      (hPS.sub hPF).congr (fun s _ ↦ by ring)
    have hneg : IntervalIntegrable (fun s ↦ actualPresence G c s *
        max (-(C.run.actSurprise z a b s - C.run.actForecast z money a b s)) 0) volume 0 TF := by
      refine ((hPSF.neg.abs.add hPSF.neg).div_const 2).congr (fun s _ ↦ ?_)
      have hp := hpres z c s
      simp only [Pi.neg_apply]
      rcases le_total 0 (-(C.run.actSurprise z a b s - C.run.actForecast z money a b s)) with
        h1 | h1
      · rw [max_eq_left h1, abs_of_nonneg (by nlinarith)]; ring
      · rw [max_eq_right h1, abs_of_nonpos (by nlinarith)]; ring
    have hmono := intervalIntegral.integral_mono_on (f := fun s ↦ -(actualPresence G c s *
        max (-(C.run.actSurprise z a b s - C.run.actForecast z money a b s)) 0)) hTF
      hneg.neg hPSF (by
        intro s _
        have hp := hpres z c s
        have := le_max_left (-(C.run.actSurprise z a b s - C.run.actForecast z money a b s)) 0
        nlinarith)
    rw [intervalIntegral.integral_neg] at hmono
    linarith [C1rest z hz]
  have hcv := hcolour c (unvalued z hz).1 Lc (laterChanges z hz).1
  have hcLow : η * (Ac - Bc) - bv - Lc ≤ C.run.coordinate z (.inr (.inr (.inl (c, b, a)))) t := by
    have h1 := (abs_le.mp hcv).1
    have h2 := C1money z hz
    have h3 : η * (Ac - Bc) ≤ η * ((∫ s in (0:ℝ)..TF, actualPresence G c s *
        C.run.actForecast z money a b s) + ∫ s in (0:ℝ)..TF, actualPresence G c s *
          (C.run.actSurprise z a b s - C.run.actForecast z money a b s)) :=
      mul_le_mul_of_nonneg_left (by linarith) hη'.le
    linarith [trainingNoise.1]
  refine ⟨hcLow, fun k hk ↦ ?_⟩
  -- a neutral colour
  have hkv := hcolour k ((unvalued z hz).2 k hk) L0 ((laterChanges z hz).2 k hk)
  have hrestk : |∫ s in (0:ℝ)..TF, actualPresence G k s *
      (C.run.actSurprise z a b s - C.run.actForecast z money a b s)| ≤ B0 := by
    refine (intervalIntegral.abs_integral_le_integral_abs hTF).trans (le_of_eq_of_le ?_
      (C2rest z hz k hk))
    apply intervalIntegral.integral_congr
    intro s _
    have hpk : 0 ≤ actualPresence G k s := hpres z k s
    simp only [abs_mul, abs_of_nonneg hpk]
    rfl
  have hmk := C2money z hz k hk
  have hsum : |η * ((∫ s in (0:ℝ)..TF, actualPresence G k s * C.run.actForecast z money a b s) +
      ∫ s in (0:ℝ)..TF, actualPresence G k s *
        (C.run.actSurprise z a b s - C.run.actForecast z money a b s))| ≤ η * (A0 + B0) := by
    rw [abs_mul, abs_of_pos hη']
    exact mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add hmk hrestk)) hη'.le
  have hkb : |C.run.coordinate z (.inr (.inr (.inl (k, b, a)))) t| ≤ η * (A0 + B0) + bv + L0 := by
    have := abs_sub_abs_le_abs_sub (C.run.coordinate z (.inr (.inr (.inl (k, b, a)))) t)
      (η * ((∫ s in (0:ℝ)..TF, actualPresence G k s * C.run.actForecast z money a b s) +
        ∫ s in (0:ℝ)..TF, actualPresence G k s *
          (C.run.actSurprise z a b s - C.run.actForecast z money a b s)))
    linarith [trainingNoise.2 k hk]
  exact ⟨hkb, by linarith⟩

/-- 04.23 (F5): the actual rating Σ_b ℓ_b v_i(b) differs from the reference rating by at most
(Σ_b|ℓ_b|)E on the corridor event. -/
theorem learningRun_rating_distance (C : LearningRun Ω N n T Λ J 𝒩) {z : Ω} (hz : z ∈ C.good)
    (ℓ : Fin n → ℝ) (i : Fin N) (a : T) {t : ℝ} (ht : t ∈ Icc 0 (C.horizon : ℝ)) :
    |(∑ b, ℓ b * C.coordinate z (.inr (.inr (.inl (i, b, a)))) t) - C.refRating z ℓ i a t| ≤
      (∑ b, |ℓ b|) * C.control.error := by
  unfold LearningRun.refRating LearningRun.refValue
  rw [← Finset.sum_sub_distrib, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ ↦ ?_)
  rw [← mul_sub, abs_mul]
  exact mul_le_mul_of_nonneg_left
    (learningRun_coordinate_distance C z hz (.inr (.inr (.inl (i, b, a)))) t ht) (abs_nonneg _)

/-- For any case of noise. At the constant case this theorem is
`result_04_23_clause_4`. -/
theorem result_04_23_clause_4_general (CH CL : NoiseLearning Ω N n T Λ J 𝒩) (lH lL : Fin N)
    (ℓ : Fin n → ℝ) (a : T) (ρ : ℝ → ℝ) {t0 t1 Tr R0H R0L pH zH pL zL BH BL qH qL B : ℝ}
    (h0 : 0 ≤ t0) (h01 : t0 ≤ t1) (h1 : t1 ≤ Tr) (hTH : Tr ≤ CH.run.horizon)
    (hTL : Tr ≤ CL.run.horizon)
    (startH : ∀ z ∈ CH.run.good, R0H ≤ CH.run.refRating z ℓ lH a 0)
    (startL : ∀ z ∈ CL.run.good, CL.run.refRating z ℓ lL a 0 ≤ R0L)
    (hzH : 0 ≤ zH) (hzL : 0 ≤ zL)
    (F5H : ∀ z ∈ CH.run.good, ∀ s ∈ Icc t0 t1,
      pH ≤ CH.run.refPresence z lH s ∧ zH ≤ CH.run.refRatingRate z ℓ a s)
    (F5L : ∀ z ∈ CL.run.good, ∀ s ∈ Icc t0 t1,
      CL.run.refPresence z lL s ≤ pL ∧ CL.run.refRatingRate z ℓ a s ≤ zL)
    (otherH : ∀ z ∈ CH.run.good,
      (∫ s in (0:ℝ)..t0, |CH.run.refPresence z lH s * CH.run.refRatingRate z ℓ a s|) +
        (∫ s in t1..Tr, |CH.run.refPresence z lH s * CH.run.refRatingRate z ℓ a s|) ≤ BH)
    (otherL : ∀ z ∈ CL.run.good,
      (∫ s in (0:ℝ)..t0, |CL.run.refPresence z lL s * CL.run.refRatingRate z ℓ a s|) +
        (∫ s in t1..Tr, |CL.run.refPresence z lL s * CL.run.refRatingRate z ℓ a s|) ≤ BL)
    (scale : ∀ x, 0 ≤ ρ x ∧ ρ x ≤ B) (hqH : 0 ≤ qH) (hqL : qL ≤ B)
    (binH : ∀ x, R0H + pH * zH * (t1 - t0) - BH - (∑ b, |ℓ b|) * CH.run.control.error ≤ x →
      qH ≤ ρ x)
    (binL : ∀ x, x ≤ R0L + pL * zL * (t1 - t0) + BL + (∑ b, |ℓ b|) * CL.run.control.error →
      ρ x ≤ qL)
    (scoredH : Integrable (fun z ↦ ρ (∑ b, ℓ b * CH.run.coordinate z (.inr (.inr (.inl (lH, b, a))))
      Tr)) CH.run.data.μ)
    (scoredL : Integrable (fun z ↦ ρ (∑ b, ℓ b * CL.run.coordinate z (.inr (.inr (.inl (lL, b, a))))
      Tr)) CL.run.data.μ) :
    qH * (1 - CH.run.control.failure) - qL - (B - qL) * CL.run.control.failure ≤
      (∫ z, ρ (∑ b, ℓ b * CH.run.coordinate z (.inr (.inr (.inl (lH, b, a)))) Tr)
        ∂CH.run.data.μ) -
      ∫ z, ρ (∑ b, ℓ b * CL.run.coordinate z (.inr (.inr (.inl (lL, b, a)))) Tr)
        ∂CL.run.data.μ := by
  have hpresH : ∀ z s, 0 ≤ CH.run.refPresence z lH s := fun z s ↦
    CH.experiment.admission.presence_nonnegative _ (fun l ↦ by
      simp only [LearningRun.refState, mindTrace, ContinuousMap.coe_IccExtend]
      exact ((CH.run.reference z).physical _).2 lH l)
  have hpresL : ∀ z s, 0 ≤ CL.run.refPresence z lL s := fun z s ↦
    CL.experiment.admission.presence_nonnegative _ (fun l ↦ by
      simp only [LearningRun.refState, mindTrace, ContinuousMap.coe_IccExtend]
      exact ((CL.run.reference z).physical _).2 lL l)
  -- the rating after imagery, three pieces of one integral
  have pieces : ∀ (C : LearningRun Ω N n T Λ J 𝒩) (l : Fin N) (z : Ω),
      Tr ≤ C.horizon →
      C.refRating z ℓ l a Tr - C.refRating z ℓ l a 0 =
        (∫ s in (0:ℝ)..t0, C.refPresence z l s * C.refRatingRate z ℓ a s) +
        (∫ s in t0..t1, C.refPresence z l s * C.refRatingRate z ℓ a s) +
        ∫ s in t1..Tr, C.refPresence z l s * C.refRatingRate z ℓ a s := by
    intro C l z hT
    have a1 := learningRun_rating_change C z ℓ l a le_rfl h0 (h01.trans (h1.trans hT))
    have a2 := learningRun_rating_change C z ℓ l a h0 h01 (h1.trans hT)
    have a3 := learningRun_rating_change C z ℓ l a (h0.trans h01) h1 hT
    linarith [a1.2, a2.2, a3.2]
  have hH : CH.run.good ⊆ {z | qH ≤ ρ (∑ b, ℓ b * CH.run.coordinate z
      (.inr (.inr (.inl (lH, b, a)))) Tr)} := by
    intro z hz
    apply binH
    have hp := pieces CH.run lH z hTH
    have i2 := (learningRun_rating_change CH.run z ℓ lH a h0 h01 (h1.trans hTH)).1
    have hmid := intervalIntegral.integral_mono_on h01 intervalIntegrable_const i2 (fun s hs ↦
      mul_le_mul (F5H z hz s hs).1 (F5H z hz s hs).2 hzH (hpresH z s))
    rw [intervalIntegral.integral_const, smul_eq_mul] at hmid
    have o1 := neg_abs_le (∫ s in (0:ℝ)..t0, CH.run.refPresence z lH s *
      CH.run.refRatingRate z ℓ a s)
    have o1' := intervalIntegral.abs_integral_le_integral_abs (μ := volume) h0
      (f := fun s ↦ CH.run.refPresence z lH s * CH.run.refRatingRate z ℓ a s)
    have o2 := neg_abs_le (∫ s in t1..Tr, CH.run.refPresence z lH s *
      CH.run.refRatingRate z ℓ a s)
    have o2' := intervalIntegral.abs_integral_le_integral_abs (μ := volume) h1
      (f := fun s ↦ CH.run.refPresence z lH s * CH.run.refRatingRate z ℓ a s)
    have hd := abs_le.mp (learningRun_rating_distance CH.run hz ℓ lH a
      ⟨h0.trans (h01.trans h1), hTH⟩)
    have := otherH z hz
    have := startH z hz
    nlinarith
  have hL : CL.run.good ⊆ {z | ρ (∑ b, ℓ b * CL.run.coordinate z
      (.inr (.inr (.inl (lL, b, a)))) Tr) ≤ qL} := by
    intro z hz
    apply binL
    have hp := pieces CL.run lL z hTL
    have i2 := (learningRun_rating_change CL.run z ℓ lL a h0 h01 (h1.trans hTL)).1
    have hmid := intervalIntegral.integral_mono_on h01 i2 intervalIntegrable_const (fun s hs ↦
      (mul_le_mul_of_nonneg_left (F5L z hz s hs).2 (hpresL z s)).trans
        (mul_le_mul_of_nonneg_right (F5L z hz s hs).1 hzL))
    rw [intervalIntegral.integral_const, smul_eq_mul] at hmid
    have o1 := le_abs_self (∫ s in (0:ℝ)..t0, CL.run.refPresence z lL s *
      CL.run.refRatingRate z ℓ a s)
    have o1' := intervalIntegral.abs_integral_le_integral_abs (μ := volume) h0
      (f := fun s ↦ CL.run.refPresence z lL s * CL.run.refRatingRate z ℓ a s)
    have o2 := le_abs_self (∫ s in t1..Tr, CL.run.refPresence z lL s *
      CL.run.refRatingRate z ℓ a s)
    have o2' := intervalIntegral.abs_integral_le_integral_abs (μ := volume) h1
      (f := fun s ↦ CL.run.refPresence z lL s * CL.run.refRatingRate z ℓ a s)
    have hd := abs_le.mp (learningRun_rating_distance CL.run hz ℓ lL a
      ⟨h0.trans (h01.trans h1), hTL⟩)
    have := otherL z hz
    have := startL z hz
    nlinarith
  have eH := bounded_read_gap CH.run.data.μ CH.run.good (learningRun_good_spec CH.run).1 _ scoredH
    hqH le_rfl (learningRun_good_spec CH.run).2.2 (fun z hz ↦ hH hz) (fun z _ ↦ by
      have := (scale (∑ b, ℓ b * CH.run.coordinate z (.inr (.inr (.inl (lH, b, a)))) Tr)).1
      linarith)
  have eL := bounded_read_gap CL.run.data.μ CL.run.good (learningRun_good_spec CL.run).1
    (fun z ↦ B - ρ (∑ b, ℓ b * CL.run.coordinate z (.inr (.inr (.inl (lL, b, a)))) Tr))
    ((integrable_const B).sub scoredL) (sub_nonneg.mpr hqL) le_rfl
    (learningRun_good_spec CL.run).2.2 (fun z hz ↦ by
      have := hL hz
      simp only [mem_ofPred_eq] at this ⊢
      linarith)
    (fun z _ ↦ by
      have := (scale (∑ b, ℓ b * CL.run.coordinate z (.inr (.inr (.inl (lL, b, a)))) Tr)).2
      linarith)
  rw [integral_sub (integrable_const B) scoredL, integral_const, probReal_univ, one_smul] at eL
  linarith

/-- For any case of noise. At the constant case this theorem is
`result_04_26_clause_2`. -/
theorem result_04_26_clause_2_general (C : NoiseLearning Ω N n T Λ J 𝒩) (i : Fin N)
    (b : Fin n) (a : T) {pp bN : ℝ}
    (identityResponse : ∀ δ : Fin n → ℝ, C.run.data.toPhysicalNoiseData.data.response δ = δ)
    (noDelivery : ∀ z ∈ C.run.good, ∀ s ∈ Icc 0 (C.run.horizon : ℝ),
      C.run.data.toPhysicalNoiseData.data.reward
        ((C.run.data.toPhysicalNoiseData.globalData z).input s) b = 0)
    (oneThought : ∀ z ∈ C.run.good, ∀ s ∈ Icc 0 (C.run.horizon : ℝ),
      C.run.actForecast z (Finset.univ.erase i) a b s = 0)
    (presenceCap : ∀ z ∈ C.run.good, ∀ s ∈ Icc 0 (C.run.horizon : ℝ),
      actualPresence (C.run.data.toPhysicalNoiseData.globalData z) i s ≤ pp) :
    1 - C.run.control.failure - C.run.data.μ.real {z | z ∈ C.run.good ∧
        z ∉ {z | ∀ t ∈ Icc 0 (C.run.horizon : ℝ), |C.run.valueNoise z i b a t| ≤ bN}} ≤
      C.run.data.μ.real {z | ∀ t ∈ Icc 0 (C.run.horizon : ℝ),
        |C.run.coordinate z (.inr (.inr (.inl (i, b, a)))) t| ≤
          Real.exp (C.run.data.toPhysicalNoiseData.data.η b *
              (pp ^ 2 - actualPresence (C.run.data.toPhysicalNoiseData.globalData z) i 0 ^ 2) / 2) *
            |C.run.coordinate z (.inr (.inr (.inl (i, b, a)))) 0| *
            Real.exp (-(C.run.data.toPhysicalNoiseData.data.η b /
              C.run.data.toPhysicalNoiseData.data.τ a) * ∫ s in (0:ℝ)..t,
                actualPresence (C.run.data.toPhysicalNoiseData.globalData z) i s ^ 2) +
          2 * Real.exp (C.run.data.toPhysicalNoiseData.data.η b * pp ^ 2 / 2) * bN} ∧
    ∀ z ∈ C.run.good, ∀ t ∈ Icc 0 (C.run.horizon : ℝ),
      |C.run.valueNoise z i b a t| ≤ C.run.noiseAllowance (.inr (.inr (.inl (i, b, a)))) *
        (1 + C.run.data.toPhysicalNoiseData.data.η b * ∫ s in (0:ℝ)..t,
          actualPresence (C.run.data.toPhysicalNoiseData.globalData z) i s *
            |assembledPresenceRate C.run.data.toPhysicalNoiseData.data
              ((C.run.data.toPhysicalNoiseData.globalData z).state s) i|) := by
  have hc : ∀ r : Λ → ℝ, 0 ≤ r → HasFDerivWithinAt C.run.data.toPhysicalNoiseData.data.presence
      (presenceDifferential C.run.data.toPhysicalNoiseData.data r) {r | 0 ≤ r} r :=
    fun r hr ↦ canonicalPresence_hasFDeriv C.experiment.data.data
      C.experiment.data.presence_differentiable r hr
  have hpres := C.experiment.admission.presence_nonnegative
  have hη := C.experiment.admission.learning_positive b
  refine ⟨(good_split_mass _ _ (learningRun_good_spec C.run).2.1).trans (measureReal_mono ?_),
    fun z hz t ht ↦ learningRun_valueNoise_bound C.run hpres hη hz i ht.1 ht.2⟩
  intro z hz t ht
  exact learningRun_actual_value_bound C.run identityResponse hc hpres hη
    (C.experiment.admission.horizon_positive a) z i ht.1
    (fun s hs ↦ noDelivery z hz.1 s ⟨hs.1, hs.2.trans ht.2⟩)
    (fun s hs ↦ oneThought z hz.1 s ⟨hs.1, hs.2.trans ht.2⟩)
    (fun s hs ↦ presenceCap z hz.1 s ⟨hs.1, hs.2.trans ht.2⟩)
    (fun s hs ↦ hz.2 s ⟨hs.1, hs.2.trans ht.2⟩)

/-- 04.33 (TC8)–(TC10), 04.26 (R2)–(R6): under the ending certificate, on every draw of the
corridor event the reference attention score of i is below the attention bar minus the score
error from t_end=-(1/2λ)log(1-2λQ/C₀²) through H. -/
theorem ending_reference (C : NoiseLearning Ω N n T Λ J 𝒩) (i : Fin N)
    (b : Fin n) (a : T) (l : Λ) {ζ xp pp C0 V0 Om Q γ : ℝ}
    (identityResponse : ∀ δ : Fin n → ℝ, C.run.data.toPhysicalNoiseData.data.response δ = δ)
    (noDelivery : ∀ z ∈ C.run.good, ∀ s ∈ Icc 0 (C.run.horizon : ℝ),
      C.run.data.toPhysicalNoiseData.data.reward ((C.run.reference z).input s) b = 0)
    (hlr : 0 < C.run.data.toPhysicalNoiseData.data.rate l)
    (presenceTrace : ∀ z ∈ C.run.good, ∀ s ∈ Icc 0 (C.run.horizon : ℝ),
      C.run.refPresence z i s = C.run.refCoordinate z (.inr (.inr (.inr (i, l)))) s)
    (attentionRead : ∀ z ∈ C.run.good, ∀ s ∈ Icc 0 (C.run.horizon : ℝ),
      C.run.refAttention z i s = C.run.refAct z i s + ζ * C.run.refValue z i b a s)
    (activityCap : ∀ z ∈ C.run.good, ∀ s ∈ Icc 0 (C.run.horizon : ℝ), C.run.refAct z i s ≤ xp)
    (presenceCap : ∀ z ∈ C.run.good, ∀ s ∈ Icc 0 (C.run.horizon : ℝ),
      C.run.refPresence z i s ≤ pp)
    (hC0 : 0 ≤ C0) (presenceStart : ∀ z ∈ C.run.good, C0 ≤ C.run.refPresence z i 0)
    (valueStart : ∀ z ∈ C.run.good, |C.run.refValue z i b a 0| ≤ V0)
    (TC9other : ∀ z ∈ C.run.good, ∀ s ∈ Icc 0 (C.run.horizon : ℝ),
      |C.run.refForecast z (Finset.univ.erase i) a b s| ≤ Om)
    (hQ : 0 < Q) (hQC : Q < C0 ^ 2 / (2 * C.run.data.toPhysicalNoiseData.data.rate l))
    (TC10 : |ζ| * Real.exp (C.run.data.toPhysicalNoiseData.data.η b * (pp ^ 2 - C0 ^ 2) / 2) *
        V0 * Real.exp (-(C.run.data.toPhysicalNoiseData.data.η b /
          C.run.data.toPhysicalNoiseData.data.τ a) * Q) + xp +
        |ζ| * (Real.exp (C.run.data.toPhysicalNoiseData.data.η b * pp ^ 2 / 2) *
          (C.run.data.toPhysicalNoiseData.data.η b * pp * Om * C.run.horizon)) ≤
        C.run.data.reads.attentionBar - γ)
    (attentionMargin : C.run.control.scoreError _ C.experiment.admission.attention_lipschitz < γ) :
    ∀ z ∈ C.run.good, ∀ t ∈ Icc (-(1 / (2 * C.run.data.toPhysicalNoiseData.data.rate l)) *
      Real.log (1 - 2 * C.run.data.toPhysicalNoiseData.data.rate l * Q / C0 ^ 2))
      (C.run.horizon : ℝ), C.run.refAttention z i t < C.run.data.reads.attentionBar -
        C.run.control.scoreError _ C.experiment.admission.attention_lipschitz := by
  intro z hz t ht
  have hpres : ∀ s, 0 ≤ C.run.refPresence z i s := fun s ↦
    C.experiment.admission.presence_nonnegative _ (fun l' ↦ by
      simp only [LearningRun.refState, mindTrace, ContinuousMap.coe_IccExtend]
      exact ((C.run.reference z).physical _).2 i l')
  have h := learningRun_attention_end C.run identityResponse
    (fun r hr ↦ canonicalPresence_hasFDeriv C.experiment.data.data
      C.experiment.data.presence_differentiable r hr)
    (C.experiment.admission.learning_positive b) (C.experiment.admission.horizon_positive a)
    z i l hpres hlr hC0 (noDelivery z hz) (presenceTrace z hz) (attentionRead z hz)
    (activityCap z hz) (presenceCap z hz) (presenceStart z hz) (valueStart z hz)
    (TC9other z hz) hQ hQC TC10 t ht
  linarith

/-- For any case of noise. At the constant case this theorem is
`result_04_33_clause_6`. -/
theorem result_04_33_clause_6_general (C : NoiseLearning Ω N n T Λ J 𝒩) (i : Fin N)
    (b : Fin n) (a : T) (l : Λ) {ζ xp pp C0 V0 Om Q γ : ℝ}
    (identityResponse : ∀ δ : Fin n → ℝ, C.run.data.toPhysicalNoiseData.data.response δ = δ)
    (noDelivery : ∀ z ∈ C.run.good, ∀ s ∈ Icc 0 (C.run.horizon : ℝ),
      C.run.data.toPhysicalNoiseData.data.reward ((C.run.reference z).input s) b = 0)
    (hlr : 0 < C.run.data.toPhysicalNoiseData.data.rate l)
    (presenceTrace : ∀ z ∈ C.run.good, ∀ s ∈ Icc 0 (C.run.horizon : ℝ),
      C.run.refPresence z i s = C.run.refCoordinate z (.inr (.inr (.inr (i, l)))) s)
    (attentionRead : ∀ z ∈ C.run.good, ∀ s ∈ Icc 0 (C.run.horizon : ℝ),
      C.run.refAttention z i s = C.run.refAct z i s + ζ * C.run.refValue z i b a s)
    (activityCap : ∀ z ∈ C.run.good, ∀ s ∈ Icc 0 (C.run.horizon : ℝ), C.run.refAct z i s ≤ xp)
    (presenceCap : ∀ z ∈ C.run.good, ∀ s ∈ Icc 0 (C.run.horizon : ℝ),
      C.run.refPresence z i s ≤ pp)
    (hC0 : 0 ≤ C0) (presenceStart : ∀ z ∈ C.run.good, C0 ≤ C.run.refPresence z i 0)
    (valueStart : ∀ z ∈ C.run.good, |C.run.refValue z i b a 0| ≤ V0)
    (TC9other : ∀ z ∈ C.run.good, ∀ s ∈ Icc 0 (C.run.horizon : ℝ),
      |C.run.refForecast z (Finset.univ.erase i) a b s| ≤ Om)
    (hQ : 0 < Q) (hQC : Q < C0 ^ 2 / (2 * C.run.data.toPhysicalNoiseData.data.rate l))
    (TC10 : |ζ| * Real.exp (C.run.data.toPhysicalNoiseData.data.η b * (pp ^ 2 - C0 ^ 2) / 2) *
        V0 * Real.exp (-(C.run.data.toPhysicalNoiseData.data.η b /
          C.run.data.toPhysicalNoiseData.data.τ a) * Q) + xp +
        |ζ| * (Real.exp (C.run.data.toPhysicalNoiseData.data.η b * pp ^ 2 / 2) *
          (C.run.data.toPhysicalNoiseData.data.η b * pp * Om * C.run.horizon)) ≤
        C.run.data.reads.attentionBar - γ)
    (attentionMargin : C.run.control.scoreError _ C.experiment.admission.attention_lipschitz < γ) :
    1 - C.run.control.failure ≤ C.run.data.μ.real {z |
      (∀ k t, -(1 / (2 * C.run.data.toPhysicalNoiseData.data.rate l)) *
          Real.log (1 - 2 * C.run.data.toPhysicalNoiseData.data.rate l * Q / C0 ^ 2) ≤ t →
        ((C.run.focus z).search k).event ≠ some (t, i)) ∧
      ∀ t ∈ Icc 0 (C.run.horizon : ℝ), -(1 / (2 * C.run.data.toPhysicalNoiseData.data.rate l)) *
          Real.log (1 - 2 * C.run.data.toPhysicalNoiseData.data.rate l * Q / C0 ^ 2) +
          C.run.data.pause true ≤ t →
        (C.run.data.toPhysicalNoiseData.globalData z).pulse t i = 0} := by
  have hend := ending_reference C i b a l identityResponse noDelivery hlr presenceTrace
    attentionRead activityCap presenceCap hC0 presenceStart valueStart TC9other hQ hQC TC10
    attentionMargin
  refine (learningRun_good_spec C.run).2.1.trans (measureReal_mono ?_)
  intro z hz
  exact ⟨learningRun_focus_excluded C.run _ i hend z hz,
    learningRun_focus_pulse_end C.run _ i hend z hz⟩

/-- For any case of noise. At the constant case this theorem is
`result_04_26_clause_3`. -/
theorem result_04_26_clause_3_general (C : NoiseLearning Ω N n T Λ J 𝒩) (i : Fin N)
    (b : Fin n) (a : T) (l : Λ) {ζ xp pp C0 V0 Q γ bN : ℝ}
    (identityResponse : ∀ δ : Fin n → ℝ, C.run.data.toPhysicalNoiseData.data.response δ = δ)
    (noDelivery : ∀ z ∈ C.run.good, ∀ s ∈ Icc 0 (C.run.horizon : ℝ),
      C.run.data.toPhysicalNoiseData.data.reward
        ((C.run.data.toPhysicalNoiseData.globalData z).input s) b = 0)
    (hlr : 0 < C.run.data.toPhysicalNoiseData.data.rate l)
    (presenceTrace : ∀ z ∈ C.run.good, ∀ s ∈ Icc 0 (C.run.horizon : ℝ),
      actualPresence (C.run.data.toPhysicalNoiseData.globalData z) i s =
        mindTrace ((C.run.data.toPhysicalNoiseData.globalData z).state s) i l)
    (attentionRead : ∀ z ∈ C.run.good, ∀ s ∈ Icc 0 (C.run.horizon : ℝ),
      learningScoreActual C.run.data.toPhysicalNoiseData C.run.data.reads.attention z i s =
        C.run.coordinate z (.inr (.inl i)) s +
          ζ * C.run.coordinate z (.inr (.inr (.inl (i, b, a)))) s)
    (activityCap : ∀ z ∈ C.run.good, ∀ s ∈ Icc 0 (C.run.horizon : ℝ),
      C.run.coordinate z (.inr (.inl i)) s ≤ xp)
    (presenceCap : ∀ z ∈ C.run.good, ∀ s ∈ Icc 0 (C.run.horizon : ℝ),
      actualPresence (C.run.data.toPhysicalNoiseData.globalData z) i s ≤ pp)
    (hC0 : 0 ≤ C0)
    (presenceStart : ∀ z ∈ C.run.good,
      C0 ≤ actualPresence (C.run.data.toPhysicalNoiseData.globalData z) i 0)
    (valueStart : ∀ z ∈ C.run.good, |C.run.coordinate z (.inr (.inr (.inl (i, b, a)))) 0| ≤ V0)
    (oneThought : ∀ z ∈ C.run.good, ∀ s ∈ Icc 0 (C.run.horizon : ℝ),
      C.run.actForecast z (Finset.univ.erase i) a b s = 0)
    (R6 : 0 < Q ∧ Q < C0 ^ 2 / (2 * C.run.data.toPhysicalNoiseData.data.rate l))
    (R4 : |ζ| * Real.exp (C.run.data.toPhysicalNoiseData.data.η b * (pp ^ 2 - C0 ^ 2) / 2) * V0 *
        Real.exp (-(C.run.data.toPhysicalNoiseData.data.η b /
          C.run.data.toPhysicalNoiseData.data.τ a) * Q) + xp +
        |ζ| * (2 * Real.exp (C.run.data.toPhysicalNoiseData.data.η b * pp ^ 2 / 2) * bN) ≤
          C.run.data.reads.attentionBar - γ)
    (hγ : 0 < γ) :
    1 - C.run.control.failure - C.run.data.μ.real {z | z ∈ C.run.good ∧
        z ∉ {z | ∀ t ∈ Icc 0 (C.run.horizon : ℝ), |C.run.valueNoise z i b a t| ≤ bN}} ≤
      C.run.data.μ.real {z |
        (∀ k t, -(1 / (2 * C.run.data.toPhysicalNoiseData.data.rate l)) *
            Real.log (1 - 2 * C.run.data.toPhysicalNoiseData.data.rate l * Q / C0 ^ 2) ≤ t →
          ((C.run.focus z).search k).event ≠ some (t, i)) ∧
        ∀ t ∈ Icc 0 (C.run.horizon : ℝ), -(1 / (2 * C.run.data.toPhysicalNoiseData.data.rate l)) *
            Real.log (1 - 2 * C.run.data.toPhysicalNoiseData.data.rate l * Q / C0 ^ 2) +
            C.run.data.pause true ≤ t →
          (C.run.data.toPhysicalNoiseData.globalData z).pulse t i = 0} := by
  have hc : ∀ r : Λ → ℝ, 0 ≤ r → HasFDerivWithinAt C.run.data.toPhysicalNoiseData.data.presence
      (presenceDifferential C.run.data.toPhysicalNoiseData.data r) {r | 0 ≤ r} r :=
    fun r hr ↦ canonicalPresence_hasFDeriv C.experiment.data.data
      C.experiment.data.presence_differentiable r hr
  set A := C.run.good ∩ {z | ∀ t ∈ Icc 0 (C.run.horizon : ℝ), |C.run.valueNoise z i b a t| ≤ bN}
    with hA
  have hend : ∀ z ∈ A, ∀ t ∈ Icc (-(1 / (2 * C.run.data.toPhysicalNoiseData.data.rate l)) *
      Real.log (1 - 2 * C.run.data.toPhysicalNoiseData.data.rate l * Q / C0 ^ 2))
        (C.run.horizon : ℝ),
      learningScoreActual C.run.data.toPhysicalNoiseData C.run.data.reads.attention z i t <
        C.run.data.reads.attentionBar := by
    intro z hz t ht
    have h := learningRun_actual_attention_end C.run identityResponse hc
      C.experiment.admission.presence_nonnegative (C.experiment.admission.learning_positive b)
      (C.experiment.admission.horizon_positive a) z i l hlr hC0 (noDelivery z hz.1)
      (presenceTrace z hz.1) (attentionRead z hz.1) (activityCap z hz.1) (presenceCap z hz.1)
      (presenceStart z hz.1) (valueStart z hz.1) (oneThought z hz.1) hz.2 R6.1 R6.2 R4 t ht
    linarith
  refine (good_split_mass _ _ (learningRun_good_spec C.run).2.1).trans (measureReal_mono ?_)
  intro z hz
  exact ⟨learningRun_focus_excluded_actual C.run A i hend z hz,
    learningRun_focus_pulse_end_actual C.run A i hend z hz⟩

/-- For any case of noise. At the constant case this theorem is
`result_04_33_clause_4`. -/
theorem result_04_33_clause_4_general (C : NoiseLearning Ω N n T Λ J 𝒩) (i cue : Fin N)
    (b : Fin n) (a : T) (l : Λ)
    {ζ xp pp C0 V0 Om Q γ t2 t1 xs ws xm wm s1 μ₁ μ₂ γ₁ γ₂ ex ew : ℝ}
    (identityResponse : ∀ δ : Fin n → ℝ, C.run.data.toPhysicalNoiseData.data.response δ = δ)
    (noDelivery : ∀ z ∈ C.run.good, ∀ s ∈ Icc 0 (C.run.horizon : ℝ),
      C.run.data.toPhysicalNoiseData.data.reward ((C.run.reference z).input s) b = 0)
    (hlr : 0 < C.run.data.toPhysicalNoiseData.data.rate l)
    (presenceTrace : ∀ z ∈ C.run.good, ∀ s ∈ Icc 0 (C.run.horizon : ℝ),
      C.run.refPresence z i s = C.run.refCoordinate z (.inr (.inr (.inr (i, l)))) s)
    (attentionRead : ∀ z ∈ C.run.good, ∀ s ∈ Icc 0 (C.run.horizon : ℝ),
      C.run.refAttention z i s = C.run.refAct z i s + ζ * C.run.refValue z i b a s)
    (activityCap : ∀ z ∈ C.run.good, ∀ s ∈ Icc 0 (C.run.horizon : ℝ), C.run.refAct z i s ≤ xp)
    (presenceCap : ∀ z ∈ C.run.good, ∀ s ∈ Icc 0 (C.run.horizon : ℝ),
      C.run.refPresence z i s ≤ pp)
    (hC0 : 0 ≤ C0) (presenceStart : ∀ z ∈ C.run.good, C0 ≤ C.run.refPresence z i 0)
    (valueStart : ∀ z ∈ C.run.good, |C.run.refValue z i b a 0| ≤ V0)
    (TC9other : ∀ z ∈ C.run.good, ∀ s ∈ Icc 0 (C.run.horizon : ℝ),
      |C.run.refForecast z (Finset.univ.erase i) a b s| ≤ Om)
    (hQ : 0 < Q) (hQC : Q < C0 ^ 2 / (2 * C.run.data.toPhysicalNoiseData.data.rate l))
    (TC10 : |ζ| * Real.exp (C.run.data.toPhysicalNoiseData.data.η b * (pp ^ 2 - C0 ^ 2) / 2) *
        V0 * Real.exp (-(C.run.data.toPhysicalNoiseData.data.η b /
          C.run.data.toPhysicalNoiseData.data.τ a) * Q) + xp +
        |ζ| * (Real.exp (C.run.data.toPhysicalNoiseData.data.η b * pp ^ 2 / 2) *
          (C.run.data.toPhysicalNoiseData.data.η b * pp * Om * C.run.horizon)) ≤
        C.run.data.reads.attentionBar - γ)
    (attentionMargin : C.run.control.scoreError _ C.experiment.admission.attention_lipschitz < γ)
    (h2 : 0 ≤ t2) (h21 : t2 ≤ t1) (h1 : t1 ≤ C.run.horizon) (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂)
    (afterEnding : -(1 / (2 * C.run.data.toPhysicalNoiseData.data.rate l)) *
      Real.log (1 - 2 * C.run.data.toPhysicalNoiseData.data.rate l * Q / C0 ^ 2) ≤ t2)
    (TC1 : ∀ z ∈ C.run.good, GrowthRectangle C.run z i cue t2 t1 xs ws xm wm μ₁ μ₂ γ₁ γ₂ ex ew)
    (TC1pos : ∀ τ ∈ Icc 0 (t1 - t2),
      (∫ u in (0:ℝ)..τ, (coopExp11 μ₁ μ₂ γ₁ γ₂ u * ex + coopExp12 μ₁ μ₂ γ₁ γ₂ u * ew)) <
        s1 * Real.exp (growthRate μ₁ μ₂ γ₁ γ₂ * τ) * growthDirection μ₁ μ₂ γ₁ γ₂ ∧
      (∫ u in (0:ℝ)..τ, (coopExp21 μ₁ μ₂ γ₁ γ₂ u * ex + coopExp22 μ₁ μ₂ γ₁ γ₂ u * ew)) <
        s1 * Real.exp (growthRate μ₁ μ₂ γ₁ γ₂ * τ))
    (TC2start : ∀ z ∈ C.run.good, C.run.refAct z i t2 - xs = s1 * growthDirection μ₁ μ₂ γ₁ γ₂ ∧
      C.run.refCoordinate z (.inl (i, cue)) t2 - ws = s1)
    (growthMargin : 2 * C.run.control.error <
        s1 * (Real.exp (growthRate μ₁ μ₂ γ₁ γ₂ * (t1 - t2)) - 1) * growthDirection μ₁ μ₂ γ₁ γ₂ -
          (∫ τ in (0:ℝ)..(t1 - t2),
            (coopExp11 μ₁ μ₂ γ₁ γ₂ τ * ex + coopExp12 μ₁ μ₂ γ₁ γ₂ τ * ew)) ∧
      2 * C.run.control.error < s1 * (Real.exp (growthRate μ₁ μ₂ γ₁ γ₂ * (t1 - t2)) - 1) -
          (∫ τ in (0:ℝ)..(t1 - t2),
            (coopExp21 μ₁ μ₂ γ₁ γ₂ τ * ex + coopExp22 μ₁ μ₂ γ₁ γ₂ τ * ew))) :
    1 - C.run.control.failure ≤ C.run.data.μ.real {z |
      (∀ k t, -(1 / (2 * C.run.data.toPhysicalNoiseData.data.rate l)) *
          Real.log (1 - 2 * C.run.data.toPhysicalNoiseData.data.rate l * Q / C0 ^ 2) ≤ t →
        ((C.run.focus z).search k).event ≠ some (t, i)) ∧
      (∀ k t, t ∈ Icc t2 t1 → ((C.run.focus z).search k).event ≠ some (t, i)) ∧
      C.run.coordinate z (.inr (.inl i)) t2 < C.run.coordinate z (.inr (.inl i)) t1 ∧
      C.run.coordinate z (.inl (i, cue)) t2 < C.run.coordinate z (.inl (i, cue)) t1} := by
  have hend := ending_reference C i b a l identityResponse noDelivery hlr presenceTrace
    attentionRead activityCap presenceCap hC0 presenceStart valueStart TC9other hQ hQC TC10
    attentionMargin
  have hgrow : C.run.good ⊆ {z |
      C.run.coordinate z (.inr (.inl i)) t2 < C.run.coordinate z (.inr (.inl i)) t1 ∧
      C.run.coordinate z (.inl (i, cue)) t2 < C.run.coordinate z (.inl (i, cue)) t1} := by
    intro z hz
    obtain ⟨m1, m2⟩ := learningRun_positive_mode_derived C.run z i cue h2 h21 h1 hγ₁ hγ₂
      (TC1 z hz) (TC2start z hz) TC1pos
    obtain ⟨s1x, s1w⟩ := TC2start z hz
    have hs : t2 ∈ Icc 0 (C.run.horizon : ℝ) := ⟨h2, h21.trans h1⟩
    have ht : t1 ∈ Icc 0 (C.run.horizon : ℝ) := ⟨h2.trans h21, h1⟩
    have dx2 := abs_le.mp (learningRun_coordinate_distance C.run z hz (.inr (.inl i)) t2 hs)
    have dx1 := abs_le.mp (learningRun_coordinate_distance C.run z hz (.inr (.inl i)) t1 ht)
    have dw2 := abs_le.mp (learningRun_coordinate_distance C.run z hz (.inl (i, cue)) t2 hs)
    have dw1 := abs_le.mp (learningRun_coordinate_distance C.run z hz (.inl (i, cue)) t1 ht)
    have hexp1 : s1 * (Real.exp (growthRate μ₁ μ₂ γ₁ γ₂ * (t1 - t2)) - 1) *
        growthDirection μ₁ μ₂ γ₁ γ₂ = s1 * Real.exp (growthRate μ₁ μ₂ γ₁ γ₂ * (t1 - t2)) *
          growthDirection μ₁ μ₂ γ₁ γ₂ - s1 * growthDirection μ₁ μ₂ γ₁ γ₂ := by ring
    unfold LearningRun.refAct at m1 s1x
    exact ⟨by linarith [growthMargin.1], by linarith [growthMargin.2]⟩
  refine (learningRun_good_spec C.run).2.1.trans (measureReal_mono ?_)
  intro z hz
  have hex := learningRun_focus_excluded C.run _ i hend z hz
  exact ⟨hex, fun k t ht ↦ hex k t (afterEnding.trans ht.1), (hgrow hz).1, (hgrow hz).2⟩

/-- For any case of noise. At the constant case this theorem is
`result_04_23_clause_3`. -/
theorem result_04_23_clause_3_general (Dn Dk : NoiseLearning Ω N n T Λ J 𝒩) (i j old did : Fin N)
    (k0 k1 cn ck : ℕ) (en ek gn gk : ℕ → ℝ) (ΘOn ΘDn ΘOk ΘDk : Ω → ℝ)
    {h p0 U0 p1 U1 ap fm am fp w0 w0' Bret Bret' wlo whi zOlo zDlo zOhi zDhi Flo Fhi : ℝ}
    (hh : 0 ≤ h)
    (hsn : ∀ m < cn, 0 ≤ en (m + 1) - h ∧ en (m + 1) ≤ Dn.run.horizon)
    (hsk : ∀ m < ck, 0 ≤ ek (m + 1) - h ∧ ek (m + 1) ≤ Dk.run.horizon)
    (hap : 0 < ap) (hfm : 0 ≤ fm) (ham : 0 < am) (hfp : 0 ≤ fp) (hw0 : 0 ≤ w0)
    (hgn : ∀ m, 0 ≤ gn m) (hgk : ∀ m, 0 ≤ gk m)
    (F2start : ∀ z ∈ Dn.run.good, w0 ≤ Dn.run.refCoordinate z (.inl (i, j)) (en 0))
    (F2n : ∀ z ∈ Dn.run.good, ∀ m < cn, ∀ s ∈ Icc (en (m + 1) - h) (en (m + 1)),
      Dn.run.refLoss z i j s ≤ ap ∧ fm ≤ Dn.run.refForcing z i j s)
    (F2gapn : ∀ z ∈ Dn.run.good, ∀ m < cn,
      Dn.run.refCoordinate z (.inl (i, j)) (en m) - gn m ≤
        Dn.run.refCoordinate z (.inl (i, j)) (en (m + 1) - h))
    (F3n : ∀ z ∈ Dn.run.good, ∀ s ∈ Icc p0 U1,
      Dn.run.refCoordinate z (.inl (i, j)) (en cn) - Bret ≤
        Dn.run.refCoordinate z (.inl (i, j)) s)
    (F2start' : ∀ z ∈ Dk.run.good, Dk.run.refCoordinate z (.inl (i, j)) (ek 0) ≤ w0')
    (F2k : ∀ z ∈ Dk.run.good, ∀ m < ck, ∀ s ∈ Icc (ek (m + 1) - h) (ek (m + 1)),
      am ≤ Dk.run.refLoss z i j s ∧ Dk.run.refForcing z i j s ≤ fp)
    (F2gapk : ∀ z ∈ Dk.run.good, ∀ m < ck,
      Dk.run.refCoordinate z (.inl (i, j)) (ek (m + 1) - h) ≤
        Dk.run.refCoordinate z (.inl (i, j)) (ek m) + gk m)
    (F3k : ∀ z ∈ Dk.run.good, ∀ s ∈ Icc p0 U1,
      Dk.run.refCoordinate z (.inl (i, j)) s ≤
        Dk.run.refCoordinate z (.inl (i, j)) (ek ck) + Bret')
    (F3margins : wlo ≤ w0 * Real.exp (-ap * (cn * h)) + fm / ap * (1 - Real.exp (-ap * (cn * h))) -
        ∑ m ∈ Finset.range cn, gn m - Bret ∧
      max w0' 0 * Real.exp (-am * (ck * h)) + fp / am * (1 - Real.exp (-am * (ck * h))) +
        ∑ m ∈ Finset.range ck, gk m + Bret' ≤ whi)
    (criterionLaw : Dn.run.data.μ.real {z | ΘOn z ≤ zOlo ∧ ΘDn z ≤ zDlo} = Flo ∧
      Dk.run.data.μ.real {z | ΘOk z ≤ zOhi ∧ ΘDk z ≤ zDhi} = Fhi)
    (F4lower : ∀ z ∈ Dn.run.good, ΘOn z ≤ zOlo → ΘDn z ≤ zDlo →
      (∀ s ∈ Icc p0 U1, wlo ≤ Dn.run.refCoordinate z (.inl (i, j)) s) →
      LearningTargetWindow Dn.run z old p0 U0 × LearningTargetWindow Dn.run z did p1 U1)
    (F4lowerRelease : ∀ z ∈ Dn.run.good,
      (p0 ≤ (Dn.run.schedule z).release k0 ∧ (Dn.run.schedule z).release k0 ≤ U0) ∧
      (p1 ≤ (Dn.run.schedule z).release k1 ∧ (Dn.run.schedule z).release k1 ≤ U1))
    (F4upper : ∀ z ∈ Dk.run.good, ¬(ΘOk z ≤ zOhi ∧ ΘDk z ≤ zDhi) →
      (∀ s ∈ Icc p0 U1, Dk.run.refCoordinate z (.inl (i, j)) s ≤ whi) →
      LearningExclusion Dk.run z old p0 U0 ⊕ LearningExclusion Dk.run z did p1 U1) :
    Flo - Dn.run.control.failure ≤ Dn.run.data.μ.real
      {z | z ∈ Dn.run.act k0 old p0 U0 ∧ z ∈ Dn.run.act k1 did p1 U1} ∧
    Dk.run.data.μ.real {z | z ∈ Dk.run.act k0 old p0 U0 ∧ z ∈ Dk.run.act k1 did p1 U1} ≤
      Fhi + Dk.run.control.failure ∧
    Flo - Fhi - Dn.run.control.failure - Dk.run.control.failure ≤
      Dn.run.data.μ.real {z | z ∈ Dn.run.act k0 old p0 U0 ∧ z ∈ Dn.run.act k1 did p1 U1} -
        Dk.run.data.μ.real {z | z ∈ Dk.run.act k0 old p0 U0 ∧ z ∈ Dk.run.act k1 did p1 U1} := by
  -- dose n: the episode envelope less the gaps and the retention keeps the link at least wlo
  have hlinkN : ∀ z ∈ Dn.run.good, ∀ s ∈ Icc p0 U1,
      wlo ≤ Dn.run.refCoordinate z (.inl (i, j)) s := by
    intro z hz s hs
    have he := learningRun_episodes_lower Dn.run z i j en gn cn hh hap hfm hw0 hsn hgn
      (fun m hm t ht ↦ ⟨noiseLearning_refLoss_nonneg Dn z i j t, (F2n z hz m hm t ht).1,
        (F2n z hz m hm t ht).2⟩) (F2start z hz) (F2gapn z hz)
    linarith [F3margins.1, F3n z hz s hs]
  -- dose k: the episode envelope plus the gaps and the retention keeps the link at most whi
  have hlinkK : ∀ z ∈ Dk.run.good, ∀ s ∈ Icc p0 U1,
      Dk.run.refCoordinate z (.inl (i, j)) s ≤ whi := by
    intro z hz s hs
    have he := learningRun_episodes_upper Dk.run z i j ek gk ck hh ham hfp hsk hgk
      (fun m hm t ht ↦ ⟨noiseLearning_refLoss_nonneg Dk z i j t, (F2k z hz m hm t ht).1,
        (F2k z hz m hm t ht).2⟩) (F2start' z hz) (F2gapk z hz)
    linarith [F3margins.2, F3k z hz s hs]
  -- the lower sandwich for dose n
  have hsubN : {z | ΘOn z ≤ zOlo ∧ ΘDn z ≤ zDlo} ⊆
      {z | z ∈ Dn.run.act k0 old p0 U0 ∧ z ∈ Dn.run.act k1 did p1 U1} ∪ Dn.run.goodᶜ := by
    intro z hz
    by_cases hg : z ∈ Dn.run.good
    · left
      let W := F4lower z hg hz.1 hz.2 (hlinkN z hg)
      exact ⟨learningRun_window_at Dn.run z hg k0 old W.1.margins (F4lowerRelease z hg).1,
        learningRun_window_at Dn.run z hg k1 did W.2.margins (F4lowerRelease z hg).2⟩
    · right; exact hg
  have hN := (measureReal_mono (μ := Dn.run.data.μ) hsubN).trans (measureReal_union_le _ _)
  have hNc := (learningRun_good_spec Dn.run).2.2
  -- the upper sandwich for dose k
  have hsubK : {z | z ∈ Dk.run.act k0 old p0 U0 ∧ z ∈ Dk.run.act k1 did p1 U1} ⊆
      {z | ΘOk z ≤ zOhi ∧ ΘDk z ≤ zDhi} ∪ Dk.run.goodᶜ := by
    intro z hz
    by_cases hg : z ∈ Dk.run.good
    · left
      by_contra hn
      cases F4upper z hg hn (hlinkK z hg) with
      | inl E => exact learningRun_no_act Dk.run hg old E.lower_nonneg E.within E.below k0 hz.1
      | inr E => exact learningRun_no_act Dk.run hg did E.lower_nonneg E.within E.below k1 hz.2
    · right; exact hg
  have hK := (measureReal_mono (μ := Dk.run.data.μ) hsubK).trans (measureReal_union_le _ _)
  have hKc := (learningRun_good_spec Dk.run).2.2
  rw [criterionLaw.1] at hN
  rw [criterionLaw.2] at hK
  refine ⟨by linarith, by linarith, by linarith⟩

/-- For any case of noise. At the constant case this theorem is
`result_04_21_clause_1`. -/
theorem result_04_21_clause_1_general (S E : NoiseLearning Ω N n T Λ J 𝒩) (b w : Fin N)
    {Ls Us rs ts ds Le Ue te de : ℝ} (hLs : 0 ≤ Ls) (hUs : Us ≤ S.run.horizon)
    (hrs : 0 ≤ rs) (hrsts : rs ≤ ts) (hds : S.run.data.pause false ≤ ds)
    (hUe : Ue ≤ E.run.horizon) (hLeUe : Le ≤ Ue) (hte : 0 ≤ te)
    (output : S.run.data.reads.outputs b = true)
    (pendingS : ∀ z ∈ S.run.good, ∀ t ∈ Ico (Ls + rs - S.run.data.pause false) Ls, 0 ≤ t →
      ∀ j, S.run.data.reads.outputs j = true →
        S.run.score z j t < S.run.data.reads.actionBar - S.run.error)
    (firstS : ∀ z ∈ S.run.good, Ls + ts ≤ Us → ReportReturnLower S.run z b Ls ts)
    (priorRenewalS : ∀ z ∈ S.run.good, ∀ k τ, S.run.record k z = (τ, .inl b) → τ < Ls →
      ReportRenewal S.run z b w τ)
    (cycleS : ∀ z ∈ S.run.good, ∀ k τ, S.run.record k z = (τ, .inl b) → τ ∈ Icc Ls Us →
      τ + ds ≤ Us → ReportReturnLower S.run z b τ ds)
    (cycleRenewalS : ∀ z ∈ S.run.good, ∀ k τ, S.run.record k z = (τ, .inl b) →
      τ ∈ Icc Ls Us → τ + ds ≤ Us → ReportRenewal S.run z b w τ)
    (rivalsS : ∀ z ∈ S.run.good, ∀ j, j ≠ b → S.run.data.reads.outputs j = true →
      ∀ t ∈ Icc Ls Us, S.run.score z j t < S.run.data.reads.actionBar - S.run.error)
    (firstE : ∀ z ∈ E.run.good, ReportHeld E.run z b Le te)
    (cycleE : ∀ z ∈ E.run.good, ∀ k τ, E.run.record k z = (τ, .inl b) → τ ∈ Icc Le Ue →
      ReportReturnUpper E.run z b τ de) :
    let ns : ℝ := (1 + ⌊(Us - Ls - ts) / ds⌋).toNat
    let ne : ℝ := (1 + ⌊(Ue - Le - te) / max (E.run.data.pause false) de⌋).toNat
    let B : ℝ := (1 + ⌊(Ue - Le) / E.run.data.pause false⌋).toNat
    ns - ne - ns * S.run.control.failure - (B - ne) * E.run.control.failure ≤
      (∫ z, S.run.renewedCount b w Ls Us z ∂S.run.data.μ) -
        ∫ z, E.run.renewedCount b w Le Ue z ∂E.run.data.μ :=
  learningRun_count_separation S.run E.run b w hLs hUs hrs hrsts hds hUe hLeUe hte output
    pendingS firstS priorRenewalS cycleS cycleRenewalS rivalsS firstE cycleE

/-- For any case of noise. At the constant case this theorem is
`result_04_21_clause_2`. -/
theorem result_04_21_clause_2_general (S E : NoiseLearning Ω N n T Λ J 𝒩) (b w : Fin N)
    {Le Ue re te de Lq Uq tq dq : ℝ} (hLe : 0 ≤ Le) (hUe : Ue ≤ E.run.horizon)
    (hre : 0 ≤ re) (hrete : re ≤ te) (hde : E.run.data.pause false ≤ de)
    (hUq : Uq ≤ S.run.horizon) (hLqUq : Lq ≤ Uq) (htq : 0 ≤ tq)
    (output : E.run.data.reads.outputs b = true)
    (pendingE : ∀ z ∈ E.run.good, ∀ t ∈ Ico (Le + re - E.run.data.pause false) Le, 0 ≤ t →
      ∀ j, E.run.data.reads.outputs j = true →
        E.run.score z j t < E.run.data.reads.actionBar - E.run.error)
    (firstE : ∀ z ∈ E.run.good, Le + te ≤ Ue → ReportReturnLower E.run z b Le te)
    (priorRenewalE : ∀ z ∈ E.run.good, ∀ k τ, E.run.record k z = (τ, .inl b) → τ < Le →
      ReportRenewal E.run z b w τ)
    (cycleE : ∀ z ∈ E.run.good, ∀ k τ, E.run.record k z = (τ, .inl b) → τ ∈ Icc Le Ue →
      τ + de ≤ Ue → ReportReturnLower E.run z b τ de)
    (cycleRenewalE : ∀ z ∈ E.run.good, ∀ k τ, E.run.record k z = (τ, .inl b) →
      τ ∈ Icc Le Ue → τ + de ≤ Ue → ReportRenewal E.run z b w τ)
    (rivalsE : ∀ z ∈ E.run.good, ∀ j, j ≠ b → E.run.data.reads.outputs j = true →
      ∀ t ∈ Icc Le Ue, E.run.score z j t < E.run.data.reads.actionBar - E.run.error)
    (firstS : ∀ z ∈ S.run.good, ReportHeld S.run z b Lq tq)
    (cycleS : ∀ z ∈ S.run.good, ∀ k τ, S.run.record k z = (τ, .inl b) → τ ∈ Icc Lq Uq →
      ReportReturnUpper S.run z b τ dq) :
    let ne : ℝ := (1 + ⌊(Ue - Le - te) / de⌋).toNat
    let nq : ℝ := (1 + ⌊(Uq - Lq - tq) / max (S.run.data.pause false) dq⌋).toNat
    let B : ℝ := (1 + ⌊(Uq - Lq) / S.run.data.pause false⌋).toNat
    ne - nq - ne * E.run.control.failure - (B - nq) * S.run.control.failure ≤
      (∫ z, E.run.renewedCount b w Le Ue z ∂E.run.data.μ) -
        ∫ z, S.run.renewedCount b w Lq Uq z ∂S.run.data.μ :=
  learningRun_count_separation E.run S.run b w hLe hUe hre hrete hde hUq hLqUq htq output
    pendingE firstE priorRenewalE cycleE cycleRenewalE rivalsE firstS cycleS

end
end MindFormal
