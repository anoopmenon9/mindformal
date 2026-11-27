import MindFormal.Chapters.Ch07.PracticeCounts
import MindFormal.Chapters.Ch04.ReportCounts
set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false

/-! A complete finite native pattern, including its possible deferral tail.
The existing window theorem constructs its acts and releases. The quiet tail
constructs absence; counts and means are then derived, never supplied. -/
namespace MindFormal.CompletePracticeCounts
noncomputable section
open Set MeasureTheory Filter
open scoped BigOperators NNReal
attribute [local instance] Classical.decEq Classical.propDecidable
variable {Ω A : Type*} [MeasurableSpace Ω] [Fintype A]
  {N n : ℕ} {T Λ J : Type*} [Fintype T] [Fintype Λ] [Fintype J]

def cap (C : StateLearning Ω N n T Λ J) : ℕ :=
  1+Nat.floor ((C.horizon:ℝ)/C.run.data.pause false)

def number (length : ℕ) (label : ℕ → Fin N) (i : Fin N) : ℝ :=
  ∑ q ∈ Finset.range length, if label q=i then 1 else 0

def quietStart (C : StateLearning Ω N n T Λ J) (length : ℕ)
    (center radius : ℕ → ℝ) : ℝ :=
  if length=0 then 0 else center (length-1)-radius (length-1)+C.run.data.pause false

theorem pattern (C : StateLearning Ω N n T Λ J) {z : Ω} (hz : z ∈ C.run.good)
    (length : ℕ) (label : ℕ → Fin N) (center radius phase : ℕ → ℝ)
    (hcap : length ≤ cap C)
    (hr : ∀ q<length, 0 ≤ radius q) (hp : ∀ q<length, 0 ≤ phase q) (hl : ∀ q<length, 0 ≤ center q-radius q)
    (hH : ∀ q<length, center q+radius q ≤ C.horizon)
    (hout : ∀ q<length, C.run.data.reads.outputs (label q)=true)
    (before : ∀ q<length, ∀ j, C.run.data.reads.outputs j=true →
      ∀ t ∈ Ico (phase q) (center q-radius q), C.run.score z j t+C.run.error<C.run.data.reads.actionBar)
    (winner : ∀ q<length, C.run.data.reads.actionBar+C.run.error ≤ C.run.score z (label q) (center q+radius q))
    (rivals : ∀ q<length, ∀ j, j≠label q → C.run.data.reads.outputs j=true →
      ∀ t ∈ Icc (center q-radius q) (center q+radius q),
      C.run.score z j t+C.run.error<C.run.score z (label q) t-C.run.error)
    (initial : 0<length → phase 0 ≤ 0)
    (next : ∀ q, q+1<length → phase (q+1) ≤ center q-radius q+C.run.data.pause false ∧
      center q+radius q+C.run.data.pause false ≤ center (q+1)+radius (q+1))
    (quiet : ∀ t ∈ Icc (quietStart C length center radius) (C.horizon:ℝ), ∀ j,
      C.run.data.reads.outputs j=true → C.run.score z j t+C.run.error<C.run.data.reads.actionBar) :
    (∀ q<length, ∃ t, ((C.run.schedule z).search q).event=some (t,label q) ∧
      |t-center q| ≤ radius q) ∧
    (∀ q, length ≤ q → ((C.run.schedule z).search q).event=none) ∧
    (∀ i, C.run.reportCount i 0 C.horizon z=number length label i) := by
  let G := C.run.data.toPhysicalNoiseData.globalData z
  have score_error i t (ht : t ∈ Icc 0 (C.horizon:ℝ)) :=
    abs_le.mp (learning_score_distance C.run.control _ C.run.output_regular z hz i t ht)
  have events : ∀ q : Fin length, ∃ t, ((C.run.schedule z).search q.val).event=some (t,label q) ∧
      |t-center q| ≤ radius q := PracticeSequence.windows G C.horizon
    (fun q : Fin length ↦ label q) (fun q ↦ center q) (fun q ↦ radius q) (fun q ↦ phase q)
    (fun q ↦ hr q q.isLt) (fun q ↦ hl q q.isLt) (fun q ↦ hH q q.isLt) (fun q ↦ hout q q.isLt)
    (by
      intro q t hphase ht j ho
      have ht0 : 0 ≤ t := (hp q q.isLt).trans hphase
      have he := (score_error j t ⟨ht0,(ht.le.trans (by linarith [hr q q.isLt,hH q q.isLt]))⟩).2
      have hb := before q q.isLt j ho t ⟨hphase,ht⟩
      change PracticeSequence.score G t j- C.run.score z j t ≤ C.run.error at he
      change PracticeSequence.score G t j < C.run.data.reads.actionBar
      linarith)
    (by
      intro q
      have he := (score_error (label q) (center q+radius q)
        ⟨by linarith [hr q q.isLt,hl q q.isLt],hH q q.isLt⟩).1
      have hw := winner q q.isLt
      change -C.run.error ≤ PracticeSequence.score G (center q+radius q) (label q)-C.run.score z (label q) (center q+radius q) at he
      change C.run.data.reads.actionBar ≤ PracticeSequence.score G (center q+radius q) (label q)
      linarith)
    (by
      intro q t ht j hji ho _
      have ht0 : t ∈ Icc 0 (C.horizon:ℝ) := ⟨(hl q q.isLt).trans ht.1,ht.2.trans (hH q q.isLt)⟩
      have hej := (score_error j t ht0).2
      have hei := (score_error (label q) t ht0).1
      have h := rivals q q.isLt j hji ho t ht
      change PracticeSequence.score G t j-C.run.score z j t ≤ C.run.error at hej
      change -C.run.error ≤ PracticeSequence.score G t (label q)-C.run.score z (label q) t at hei
      refine ⟨by linarith,?_⟩
      intro heq
      exfalso
      linarith)
    (by intro h;exact initial h) (by intro q h;exact next q h)
  have tail0 : ((C.run.schedule z).search length).event=none := by
    apply (native_none_iff _).mpr
    intro t ht j
    have hstart : quietStart C length center radius ≤ (C.run.schedule z).release length := by
      by_cases h0 : length=0
      · subst length
        simp only [quietStart,ite_true,(C.run.schedule z).initial_release]
        exact le_rfl
      · have hp : length-1<length := by omega
        obtain ⟨s,he,hs⟩ := events ⟨length-1,hp⟩
        have hrel := (C.run.schedule z).next_release (length-1) s (label (length-1)) he
        have hidx : length-1+1=length := by omega
        rw [hidx] at hrel
        change (C.run.schedule z).release length=s+C.run.data.pause false at hrel
        rw [quietStart,ite_eq_right h0,hrel]
        have ht := (abs_le.mp hs).1
        linarith
    have ht0 : 0 ≤ t := by
      have hq0 : 0 ≤ quietStart C length center radius := by
        unfold quietStart
        split_ifs with h0
        · exact le_rfl
        · have hl' := hl (length-1) (by omega)
          have hp' : 0<C.run.data.pause false := (C.run.schedule z).positive_pause
          linarith
      exact hq0.trans (hstart.trans ht.1)
    have he := (score_error j t ⟨ht0,ht.2⟩).2
    rw [PracticeSequence.guard_eq]
    split_ifs with ho
    · have hq := quiet t ⟨hstart.trans ht.1,ht.2⟩ j ho
      change PracticeSequence.score G t j-C.run.score z j t ≤ C.run.error at he
      change PracticeSequence.score G t j-C.run.data.reads.actionBar<0
      linarith
    · norm_num
  have tail : ∀ q, length ≤ q → ((C.run.schedule z).search q).event=none := by
    intro q hq
    induction q,hq using Nat.le_induction with
    | base => exact tail0
    | succ q hq ih => exact (C.run.schedule z).terminal q ih
  refine ⟨fun q hq ↦ events ⟨q,hq⟩,tail,fun i ↦ ?_⟩
  unfold LearningRun.reportCount number
  rw [slot_indicator_sum]
  have hmem q : z ∈ C.run.act q i 0 C.horizon ↔ q<length ∧ label q=i := by
    constructor
    · intro h
      obtain ⟨t,he,ht⟩ := (learningRun_act_iff C.run q i 0 C.horizon z).mp h
      have hq : q<length := by
        by_contra hn
        rw [tail q (le_of_not_gt hn)] at he
        contradiction
      obtain ⟨s,hs,hw⟩ := events ⟨q,hq⟩
      rw [hs] at he
      exact ⟨hq,((Prod.mk.inj (Option.some.inj he)).2)⟩
    · rintro ⟨hq,hlabel⟩
      obtain ⟨t,he,ht⟩ := events ⟨q,hq⟩
      have ha := ((C.run.schedule z).search q).attained t (label q) he
      apply (learningRun_act_iff C.run q i 0 C.horizon z).mpr
      have hlo := native_event_time_lower (C.run.schedule z) q t (label q) he
      have hzero : 0 ≤ t := (mul_nonneg (Nat.cast_nonneg _) (C.run.schedule z).positive_pause.le).trans hlo
      exact ⟨t,hlabel ▸ he,hzero,ha.2.1⟩
  have heq : ((Finset.range (cap C)).filter fun q ↦ z ∈ C.run.act q i 0 C.horizon)=
      ((Finset.range length).filter fun q ↦ label q=i) := by
    ext q
    simp only [Finset.mem_filter,Finset.mem_range,hmem]
    omega
  change (((Finset.range (cap C)).filter _).card:ℝ)=_
  rw [heq]
  simp only [Finset.sum_boole]

theorem finite (C : A → StateLearning Ω N n T Λ J)
    (hC : ∀ a, (C a).Contained) (hu : ∀ a, (C a).control.εu=0)
    (mu : Measure Ω) [IsProbabilityMeasure mu] (hmu : ∀ a, (C a).run.data.μ=mu)
    (length : A → Ω → ℕ) (label : A → Ω → ℕ → Fin N)
    (center radius phase : A → Ω → ℕ → ℝ) (output : A → Fin N) (reference : A → ℝ)
    (hcap : ∀ a z, length a z ≤ cap (C a))
    (hr : ∀ a z q, q<length a z → 0 ≤ radius a z q)
    (hp : ∀ a z q, q<length a z → 0 ≤ phase a z q)
    (hl : ∀ a z q, q<length a z → 0 ≤ center a z q-radius a z q)
    (hH : ∀ a z q, q<length a z → center a z q+radius a z q ≤ (C a).horizon)
    (hout : ∀ a z q, q<length a z → (C a).run.data.reads.outputs (label a z q)=true)
    (before : ∀ a, ∀ z ∈ (C a).run.good, ∀ q<length a z, ∀ j,
      (C a).run.data.reads.outputs j=true → ∀ t ∈ Ico (phase a z q) (center a z q-radius a z q),
      (C a).run.score z j t+(C a).run.error<(C a).run.data.reads.actionBar)
    (winner : ∀ a, ∀ z ∈ (C a).run.good, ∀ q<length a z,
      (C a).run.data.reads.actionBar+(C a).run.error ≤
        (C a).run.score z (label a z q) (center a z q+radius a z q))
    (rivals : ∀ a, ∀ z ∈ (C a).run.good, ∀ q<length a z, ∀ j, j≠label a z q →
      (C a).run.data.reads.outputs j=true → ∀ t ∈ Icc (center a z q-radius a z q) (center a z q+radius a z q),
      (C a).run.score z j t+(C a).run.error<(C a).run.score z (label a z q) t-(C a).run.error)
    (initial : ∀ a z, 0<length a z → phase a z 0 ≤ 0)
    (next : ∀ a z q, q+1<length a z →
      phase a z (q+1) ≤ center a z q-radius a z q+(C a).run.data.pause false ∧
      center a z q+radius a z q+(C a).run.data.pause false ≤ center a z (q+1)+radius a z (q+1))
    (quiet : ∀ a, ∀ z ∈ (C a).run.good,
      ∀ t ∈ Icc (quietStart (C a) (length a z) (center a z) (radius a z)) ((C a).horizon:ℝ), ∀ j,
      (C a).run.data.reads.outputs j=true → (C a).run.score z j t+(C a).run.error<(C a).run.data.reads.actionBar)
    (calibrate : ∀ a z, number (length a z) (label a z) (output a)=reference a) :
    let good := ⋂ a, (C a).run.good
    let read := fun a z ↦ (C a).run.reportCount (output a) 0 (C a).horizon z
    let bill := fun a ↦ (cap (C a):ℝ)*(C a).run.control.failure
    MeasurableSet good ∧ 1-(∑ a, (C a).run.control.failure) ≤ mu.real good ∧
    (∀ a, ∀ᵐ z ∂mu, z ∈ (C a).run.good → (C a).experiment.OnOwnNoise z (C a).horizon) ∧
    (∀ z ∈ good, ∀ a, read a z=reference a) ∧
    (∀ a, |(∫ z, read a z ∂mu)-reference a| ≤ bill a) ∧
    (∀ a, reference a*(1-(C a).run.control.failure) ≤ ∫ z, read a z ∂mu) ∧
    (∀ a b, |((∫ z, read a z ∂mu)-(∫ z, read b z ∂mu))-(reference a-reference b)| ≤ bill a+bill b) ∧
    (∀ a b, reference a*(1-(C a).run.control.failure)-(reference b+bill b) ≤
      (∫ z, read a z ∂mu)-(∫ z, read b z ∂mu)) ∧
    (∀ a b, 0<reference b → bill b<reference b →
      0<(∫ z, read b z ∂mu) ∧
      |(1-(∫ z, read a z ∂mu)/(∫ z, read b z ∂mu))-(1-reference a/reference b)| ≤
        bill a/(reference b-bill b)+reference a*bill b/(reference b*(reference b-bill b))) := by
  intro good read bill
  have own a := (C a).own_tube (hC a) (hu a)
  have joint := SavingsRead.joint mu (fun a ↦ (C a).run.good) (fun a ↦ (own a).1)
    (fun a ↦ (C a).run.control.failure) (fun a ↦ by simpa only [hmu a] using (own a).2.1)
  have distance a z (hz : z ∈ (C a).run.good) : read a z=reference a := by
    have h := pattern (C a) hz (length a z) (label a z) (center a z) (radius a z) (phase a z)
      (hcap a z) (hr a z) (hp a z) (hl a z) (hH a z) (hout a z)
      (before a z hz) (winner a z hz) (rivals a z hz) (initial a z) (next a z) (quiet a z hz)
    exact (h.2.2 (output a)).trans (calibrate a z)
  have range a z : read a z ∈ Icc 0 (cap (C a):ℝ) := by
    unfold read LearningRun.reportCount
    refine ⟨Finset.sum_nonneg (fun q hq ↦ indicator_nonneg (fun _ _ ↦ zero_le_one) z),?_⟩
    calc
      _ ≤ (∑ q ∈ Finset.range (cap (C a)), (1:ℝ)) := by
        apply Finset.sum_le_sum
        intro q hq
        by_cases hz : z ∈ (C a).run.act q (output a) 0 (C a).horizon <;> simp [hz]
      _ = (cap (C a):ℝ) := by simp
  have meas a : Measurable (read a) := by
    unfold read LearningRun.reportCount
    exact Finset.measurable_sum _ (fun q hq ↦ measurable_const.indicator
      (learningRun_act_measurable (C a).run q (output a) 0 (C a).horizon))
  have ref_range a : reference a ∈ Icc 0 (cap (C a):ℝ) := by
    obtain ⟨z⟩ := nonempty_of_isProbabilityMeasure mu
    rw [← calibrate a z]
    unfold number
    refine ⟨Finset.sum_nonneg (fun q hq ↦ by split_ifs <;> norm_num),?_⟩
    calc
      _ ≤ (∑ q ∈ Finset.range (length a z), (1:ℝ)) := by
        apply Finset.sum_le_sum
        intro q hq
        split_ifs <;> norm_num
      _ = (length a z:ℝ) := by simp
      _ ≤ _ := Nat.cast_le.mpr (hcap a z)
  have mean a : |(∫ z, read a z ∂mu)-reference a| ≤ bill a :=
    PracticeCounts.bounded_mean mu _ (own a).1 (read a) (meas a)
      (by unfold cap; positivity) (range a) (ref_range a)
      (by simpa only [hmu a] using (learningRun_good_spec (C a).run).2.2) (distance a)
  have lower a : reference a*(1-(C a).run.control.failure) ≤ ∫ z, read a z ∂mu :=
    PracticeCounts.bounded_lower mu _ (own a).1 (read a) (meas a) (range a) (ref_range a).1
      (by simpa only [hmu a] using (learningRun_good_spec (C a).run).2.2) (distance a)
  refine ⟨joint.1,joint.2,fun a ↦ ?_,fun z hz a ↦ distance a z (mem_iInter.mp hz a),mean,lower,?_,?_,?_⟩
  · simpa only [hmu a] using (own a).2.2.1
  · intro a b
    calc
      _ ≤ |(∫ z, read a z ∂mu)-reference a|+|(∫ z, read b z ∂mu)-reference b| := by
        rw [show ((∫ z, read a z ∂mu)-(∫ z, read b z ∂mu))-(reference a-reference b)=
          ((∫ z, read a z ∂mu)-reference a)-((∫ z, read b z ∂mu)-reference b) by ring]
        exact abs_sub _ _
      _ ≤ _ := add_le_add (mean a) (mean b)
  · intro a b
    have hb := (abs_le.mp (mean b)).2
    linarith [lower a]
  · intro a b hb hs
    exact PracticeCounts.ratio hb hs (ref_range a).1 (mean a) (mean b)

end
end MindFormal.CompletePracticeCounts
