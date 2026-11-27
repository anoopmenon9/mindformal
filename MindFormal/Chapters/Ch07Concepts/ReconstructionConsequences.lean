import MindFormal.Chapters.Ch07Concepts.FiniteIllustrations
import MindFormal.Chapters.Ch07Concepts.VerificationNative
set_option linter.style.header false
set_option linter.style.whitespace false

/-! Untimed reconstruction reads the original global history. A missed
finite certificate is charged to the failure mass, not assigned a poor
completed board. The scoring map reads the first completed board. -/
namespace MindFormal.Concepts
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators
attribute [local instance] Classical.propDecidable
variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]

/-- Measurability of the existing uncensored output labels. No new record
space or native process is constructed. -/
theorem global_labels_measurable (E : StateExperiment Ω N n T Λ J) :
    Measurable (fun z k ↦ ((E.supportHistory z).event false k).elim
      (Sum.inr () : Fin N ⊕ Unit) (fun p ↦ Sum.inl p.2)) := by
  apply Measurable.of_eval
  intro k
  let f := fun z ↦ ((E.supportHistory z).event false k).elim
    (Sum.inr () : Fin N ⊕ Unit) (fun p ↦ Sum.inl p.2)
  have present i : {z | f z=Sum.inl i}=
      ⋃ m : ℕ,{z | (E.supportRecord (m:ℝ≥0) false k z).2=Sum.inl i} := by
    ext z
    constructor
    · intro hz
      cases he : (E.supportHistory z).event false k with
      | none => simp [f,he] at hz
      | some p =>
        have hi : p.2=i := by simpa [f,he] using hz
        obtain ⟨m,hm⟩ := exists_nat_ge p.1
        apply mem_iUnion.mpr
        refine ⟨m,?_⟩
        change (E.supportRecord (m:ℝ≥0) false k z).2=Sum.inl i
        rw [E.support_record_eq,physicalGlobal_native_event,physicalGlobal_event_eq,he]
        simp [censorNativeEvent,hm,hi]
    · intro hz
      obtain ⟨m,hm⟩ := mem_iUnion.mp hz
      change (E.supportRecord (m:ℝ≥0) false k z).2=Sum.inl i at hm
      rw [E.support_record_eq,physicalGlobal_native_event,physicalGlobal_event_eq] at hm
      cases he : (E.supportHistory z).event false k with
      | none => simp [he,emptyActionSlot,censorNativeEvent] at hm
      | some p =>
        by_cases hp : p.1≤(m:ℝ)
        · have hi : p.2=i := by simpa [he,censorNativeEvent,hp] using hm
          simp [f,he,hi]
        · simp [he,censorNativeEvent,hp,emptyActionSlot] at hm
  have fiber : ∀ a,MeasurableSet {z | f z=a} := by
    intro a
    cases a with
    | inl i =>
      rw [present]
      exact MeasurableSet.iUnion fun m ↦
        (measurable_snd.comp (E.support_record_measurable _ _ _))
          (measurableSet_singleton (Sum.inl i))
    | inr u =>
      cases u
      have he : {z | f z=Sum.inr ()}=(⋃ i : Fin N,{z | f z=Sum.inl i})ᶜ := by
        ext z
        cases hf : f z with
        | inl i => simp [hf]
        | inr u => cases u; simp [hf]
      rw [he]
      apply MeasurableSet.compl
      apply MeasurableSet.iUnion
      intro i
      rw [present]
      exact MeasurableSet.iUnion fun m ↦
        (measurable_snd.comp (E.support_record_measurable _ _ _))
          (measurableSet_singleton (Sum.inl i))
  intro s hs
  have he : f ⁻¹' s=⋃ a∈s,{z | f z=a} := by ext z; simp
  rw [he]
  exact MeasurableSet.biUnion (Set.to_countable s) fun a _ ↦ fiber a

/-- Full finite source windows determine the corresponding prefix of the
same global history almost surely. Later events are left uncensored. -/
theorem global_prefix_agreement (C : StateLearning Ω N n T Λ J)
    (contained : C.Contained) (input : C.control.εu=0) {K : ℕ}
    (label : Ω → Fin K → Fin N) (lo hi : Ω → Fin K → ℝ)
    (w : ∀ z∈C.run.good,∀ q,
      LearningWindowMargins C.run z (label z q) (lo z q) (hi z q))
    (initial : ∀ z (hz : z∈C.run.good) (h : 0<K),(w z hz ⟨0,h⟩).phase≤0)
    (next : ∀ z (hz : z∈C.run.good) (q : Fin K) (h : q.val+1<K),
      (w z hz ⟨q.val+1,h⟩).phase≤lo z q+C.run.data.pause false ∧
      hi z q+C.run.data.pause false≤hi z ⟨q.val+1,h⟩) :
    ∀ᵐ z∂C.run.data.μ,z∈C.run.good → ∀ q : Fin K,
      ((C.experiment.supportHistory z).event false q.val).elim
        (Sum.inr () : Fin N ⊕ Unit) (fun p ↦ Sum.inl p.2)=Sum.inl (label z q) := by
  have margins := consecutivePlan_margins C.run label lo hi w initial next
  filter_upwards [Logic.own_event_transfer C contained input] with z ho hz q
  have hw := margins z hz q
  change ∃ m : LearningWindowMargins C.run z (label z q) (lo z q) (hi z q),
    m.phase≤(C.run.schedule z).release q.val ∧
      (C.run.schedule z).release q.val≤hi z q at hw
  obtain ⟨m,hm⟩ := hw
  have act := learningRun_window_at C.run z hz q.val (label z q) m hm
  obtain ⟨t,he,_⟩ := (learningRun_act_iff C.run q.val (label z q) (lo z q) (hi z q) z).mp act
  rw [global_of_finite_event _ _ (ho hz q.val t (label z q) he)]
  rfl

/-- The bounded first-completed-board score can depend on every native
slot. Universal scoring locality says a certified completed prefix fixes
that board; it is an instrument identity on arbitrary vectors. -/
theorem untimed_reconstruction_mean (C : StateLearning Ω N n T Λ J)
    (contained : C.Contained) (input : C.control.εu=0) {K : ℕ}
    (label : Ω → Fin K → Fin N) (lo hi : Ω → Fin K → ℝ)
    (w : ∀ z∈C.run.good,∀ q,
      LearningWindowMargins C.run z (label z q) (lo z q) (hi z q))
    (initial : ∀ z (hz : z∈C.run.good) (h : 0<K),(w z hz ⟨0,h⟩).phase≤0)
    (next : ∀ z (hz : z∈C.run.good) (q : Fin K) (h : q.val+1<K),
      (w z hz ⟨q.val+1,h⟩).phase≤lo z q+C.run.data.pause false ∧
      hi z q+C.run.data.pause false≤hi z ⟨q.val+1,h⟩)
    (code : Ω → (ℕ → Fin N ⊕ Unit) → ℝ) (reference : Ω → ℝ)
    (meas : Measurable (Function.uncurry code)) (refMeas : Measurable reference)
    {pieces : ℝ} (hpieces : 0≤pieces)
    (range : ∀ z v,code z v∈Icc 0 pieces)
    (refRange : ∀ z,reference z∈Icc 0 pieces)
    (locality : ∀ z v,(∀ q : Fin K,v q.val=Sum.inl (label z q)) → code z v=reference z) :
    |(∫ z,code z (fun k ↦ ((C.experiment.supportHistory z).event false k).elim
      (Sum.inr () : Fin N ⊕ Unit) (fun p ↦ Sum.inl p.2)) ∂C.run.data.μ)-
      (∫ z,reference z ∂C.run.data.μ)|≤pieces*C.control.failure := by
  let actual := fun z ↦ code z (fun k ↦ ((C.experiment.supportHistory z).event false k).elim
    (Sum.inr () : Fin N ⊕ Unit) (fun p ↦ Sum.inl p.2))
  have hm : Measurable actual := meas.comp
    (measurable_id.prodMk (global_labels_measurable C.experiment))
  have ui (f : Ω → ℝ) (hf : Measurable f) (hr : ∀ z,f z∈Icc 0 pieces) :
      Integrable f C.run.data.μ := by
    apply (integrable_const pieces).mono' hf.aestronglyMeasurable
    exact Filter.Eventually.of_forall fun z ↦ by
      rw [Real.norm_eq_abs,abs_of_nonneg (hr z).1]
      exact (hr z).2
  have ia := ui actual hm (fun z ↦ range z _)
  have ir := ui reference refMeas refRange
  let good : Set Ω := {z | actual z=reference z}
  have hg : MeasurableSet good := measurableSet_eq_fun hm refMeas
  have agree : ∀ᵐ z∂C.run.data.μ,z∈C.run.good → actual z=reference z := by
    filter_upwards [global_prefix_agreement C contained input label lo hi w initial next]
      with z hz hgood
    exact locality z _ (hz hgood)
  have hb : C.run.data.μ.real goodᶜ≤C.control.failure := by
    apply le_trans (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_))
      (learningRun_good_spec C.run).2.2
    filter_upwards [agree] with z hz hn
    exact fun hgood ↦ hn (hz hgood)
  have lower := bounded_read_gap C.run.data.μ good hg (fun z ↦ actual z-reference z)
    (ia.sub ir) (gap:=0) le_rfl hpieces hb
    (fun z hz ↦ by rw [hz]; simp) (fun z _ ↦ by
      have ha := range z (fun k ↦ ((C.experiment.supportHistory z).event false k).elim
        (Sum.inr () : Fin N ⊕ Unit) (fun p ↦ Sum.inl p.2))
      have hr := refRange z
      change -pieces≤actual z-reference z
      change 0≤actual z ∧ actual z≤pieces at ha
      linarith [ha.1,hr.2])
  have upper := bounded_read_gap C.run.data.μ good hg (fun z ↦ reference z-actual z)
    (ir.sub ia) (gap:=0) le_rfl hpieces hb
    (fun z hz ↦ by rw [hz]; simp) (fun z _ ↦ by
      have ha := range z (fun k ↦ ((C.experiment.supportHistory z).event false k).elim
        (Sum.inr () : Fin N ⊕ Unit) (fun p ↦ Sum.inl p.2))
      have hr := refRange z
      change -pieces≤reference z-actual z
      change 0≤actual z ∧ actual z≤pieces at ha
      linarith [ha.2,hr.1])
  rw [integral_sub ia ir] at lower
  rw [integral_sub ir ia] at upper
  exact abs_le.mpr ⟨by linarith,by linarith⟩

section FourArms
variable {P G : Type*} [DecidableEq P] {K : ℕ}
    (C : Fin 4 → StateLearning Ω N n T Λ J)
    (contained : ∀ i,(C i).Contained) (input : ∀ i,(C i).control.εu=0)
    (label : Fin 4 → Ω → Fin K → Fin N) (lo hi : Fin 4 → Ω → Fin K → ℝ)
    (w : ∀ i,∀ z∈(C i).run.good,∀ q,
      LearningWindowMargins (C i).run z (label i z q) (lo i z q) (hi i z q))
    (initial : ∀ i z (hz : z∈(C i).run.good) (h : 0<K),(w i z hz ⟨0,h⟩).phase≤0)
    (next : ∀ i z (hz : z∈(C i).run.good) (q : Fin K) (h : q.val+1<K),
      (w i z hz ⟨q.val+1,h⟩).phase≤lo i z q+(C i).run.data.pause false ∧
      hi i z q+(C i).run.data.pause false≤hi i z ⟨q.val+1,h⟩)
    (code : Ω → (ℕ → Fin N ⊕ Unit) → ℝ)
    (meas : Measurable (Function.uncurry code))
    (single : Fin 4 → Ω → Finset P) (groups : Fin 4 → Ω → Finset G)
    (piecesOf : Fin 4 → Ω → G → Finset P) (pieces : ℝ)
    (hpieces : 0≤pieces) (range : ∀ z v,code z v∈Icc 0 pieces)
    (refMeas : ∀ i,Measurable (fun z ↦
      ((recoveredPlacements (single i z) (groups i z) (piecesOf i z)).card : ℝ)))
    (refRange : ∀ i z,
      ((recoveredPlacements (single i z) (groups i z) (piecesOf i z)).card : ℝ)∈Icc 0 pieces)
    (locality : ∀ i z v,(∀ q : Fin K,v q.val=Sum.inl (label i z q)) →
      code z v=((recoveredPlacements (single i z) (groups i z) (piecesOf i z)).card : ℝ))

include contained input w initial next meas hpieces range refMeas refRange locality

/-- The same overlap-aware random reference mean for each native untimed board. -/
theorem native_reconstruction_bounds :
    let A := fun i ↦ ∫ z,code z (fun k ↦
      ((C i).experiment.supportHistory z).event false k |>.elim
        (Sum.inr () : Fin N ⊕ Unit) (fun p ↦ Sum.inl p.2)) ∂(C i).run.data.μ
    let R := fun i ↦ ∫ z,
      ((recoveredPlacements (single i z) (groups i z) (piecesOf i z)).card : ℝ)
        ∂(C i).run.data.μ
    (∀ i,|A i-R i|≤pieces*(C i).control.failure) := by
  intro A R i
  exact untimed_reconstruction_mean (C i) (contained i) (input i)
    (label i) (lo i) (hi i) (w i) (initial i) (next i) code
    (fun z ↦ ((recoveredPlacements (single i z) (groups i z) (piecesOf i z)).card : ℝ))
    meas (refMeas i) hpieces range (refRange i) (locality i)

/-- The game-position consequence needs its own IL6.3 margin only. -/
theorem native_reconstruction_game
    (game : pieces*((C 0).control.failure+(C 1).control.failure)<
      (∫ z,((recoveredPlacements (single 0 z) (groups 0 z) (piecesOf 0 z)).card : ℝ)
        ∂(C 0).run.data.μ)-
      (∫ z,((recoveredPlacements (single 1 z) (groups 1 z) (piecesOf 1 z)).card : ℝ)
        ∂(C 1).run.data.μ))
 :
    let A := fun i ↦ ∫ z,code z (fun k ↦
      ((C i).experiment.supportHistory z).event false k |>.elim
        (Sum.inr () : Fin N ⊕ Unit) (fun p ↦ Sum.inl p.2)) ∂(C i).run.data.μ
    let R := fun i ↦ ∫ z,
      ((recoveredPlacements (single i z) (groups i z) (piecesOf i z)).card : ℝ)
        ∂(C i).run.data.μ
    (∀ i,|A i-R i|≤pieces*(C i).control.failure) ∧
    R 0-R 1-pieces*((C 0).control.failure+(C 1).control.failure)≤A 0-A 1 ∧
    0 < A 0-A 1 := by
  intro A R
  have bounds := native_reconstruction_bounds C contained input label lo hi w initial next
    code meas single groups piecesOf pieces hpieces range refMeas refRange locality
  have h := (reconstruction_mean_margins A R (fun i ↦ (C i).control.failure) bounds).1
  exact ⟨bounds,h,by linarith⟩

/-- Randomization compares both skill gaps without forcing the random gap to vanish. -/
theorem native_reconstruction_randomization
    (randomized : pieces*(∑ i,(C i).control.failure)<
      ((∫ z,((recoveredPlacements (single 0 z) (groups 0 z) (piecesOf 0 z)).card : ℝ)
        ∂(C 0).run.data.μ)-
       (∫ z,((recoveredPlacements (single 1 z) (groups 1 z) (piecesOf 1 z)).card : ℝ)
        ∂(C 1).run.data.μ))-
      ((∫ z,((recoveredPlacements (single 2 z) (groups 2 z) (piecesOf 2 z)).card : ℝ)
        ∂(C 2).run.data.μ)-
       (∫ z,((recoveredPlacements (single 3 z) (groups 3 z) (piecesOf 3 z)).card : ℝ)
        ∂(C 3).run.data.μ))) :
    let A := fun i ↦ ∫ z,code z (fun k ↦
      ((C i).experiment.supportHistory z).event false k |>.elim
        (Sum.inr () : Fin N ⊕ Unit) (fun p ↦ Sum.inl p.2)) ∂(C i).run.data.μ
    let R := fun i ↦ ∫ z,
      ((recoveredPlacements (single i z) (groups i z) (piecesOf i z)).card : ℝ)
        ∂(C i).run.data.μ
    (∀ i,|A i-R i|≤pieces*(C i).control.failure) ∧
    (R 0-R 1)-(R 2-R 3)-pieces*(∑ i,(C i).control.failure)≤
      (A 0-A 1)-(A 2-A 3) ∧ A 2-A 3 < A 0-A 1 := by
  intro A R
  have bounds := native_reconstruction_bounds C contained input label lo hi w initial next
    code meas single groups piecesOf pieces hpieces range refMeas refRange locality
  have h := (reconstruction_mean_margins A R (fun i ↦ (C i).control.failure) bounds).2
  exact ⟨bounds,h,by linarith⟩

/-- The four native untimed reads are compared to overlap-aware random
coverage counts. The two source margins are exactly IL6.3, and a residual
skill advantage on randomized boards is unrestricted. -/
theorem native_reconstruction_contrasts
    (game : pieces*((C 0).control.failure+(C 1).control.failure)<
      (∫ z,((recoveredPlacements (single 0 z) (groups 0 z) (piecesOf 0 z)).card : ℝ)
        ∂(C 0).run.data.μ)-
      (∫ z,((recoveredPlacements (single 1 z) (groups 1 z) (piecesOf 1 z)).card : ℝ)
        ∂(C 1).run.data.μ))
    (randomized : pieces*(∑ i,(C i).control.failure)<
      ((∫ z,((recoveredPlacements (single 0 z) (groups 0 z) (piecesOf 0 z)).card : ℝ)
        ∂(C 0).run.data.μ)-
       (∫ z,((recoveredPlacements (single 1 z) (groups 1 z) (piecesOf 1 z)).card : ℝ)
        ∂(C 1).run.data.μ))-
      ((∫ z,((recoveredPlacements (single 2 z) (groups 2 z) (piecesOf 2 z)).card : ℝ)
        ∂(C 2).run.data.μ)-
       (∫ z,((recoveredPlacements (single 3 z) (groups 3 z) (piecesOf 3 z)).card : ℝ)
        ∂(C 3).run.data.μ))) :
    let A := fun i ↦ ∫ z,code z (fun k ↦
      ((C i).experiment.supportHistory z).event false k |>.elim
        (Sum.inr () : Fin N ⊕ Unit) (fun p ↦ Sum.inl p.2)) ∂(C i).run.data.μ
    let R := fun i ↦ ∫ z,
      ((recoveredPlacements (single i z) (groups i z) (piecesOf i z)).card : ℝ)
        ∂(C i).run.data.μ
    (∀ i,|A i-R i|≤pieces*(C i).control.failure) ∧
    R 0-R 1-pieces*((C 0).control.failure+(C 1).control.failure)≤A 0-A 1 ∧
    0<A 0-A 1 ∧
    (R 0-R 1)-(R 2-R 3)-pieces*(∑ i,(C i).control.failure)≤
      (A 0-A 1)-(A 2-A 3) ∧ A 2-A 3<A 0-A 1 := by
  intro A R
  have bounds := native_reconstruction_bounds C contained input label lo hi w initial next
    code meas single groups piecesOf pieces hpieces range refMeas refRange locality
  have hb := reconstruction_mean_margins A R (fun i ↦ (C i).control.failure) bounds
  refine ⟨bounds,hb.1,?_,hb.2,?_⟩
  · change pieces*((C 0).control.failure+(C 1).control.failure)<R 0-R 1 at game
    linarith [hb.1]
  · change pieces*(∑ i,(C i).control.failure)<(R 0-R 1)-(R 2-R 3) at randomized
    linarith [hb.2]
end FourArms

end
end MindFormal.Concepts
