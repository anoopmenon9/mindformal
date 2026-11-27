import MindFormal.Chapters.Ch13.DescribedAgreement
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false
namespace MindFormal.DescribedChoice
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal
variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
  {N n : ℕ} {T Λ J : Type*} [Fintype T] [Fintype Λ] [Fintype J]

/-- A numeric representative of the original next clock. After a deferral
it is beyond the deadline, exactly preserving the empty response. -/
def comparisonClock (E : StateExperiment Ω N n T Λ J) (H : ℝ≥0) : ℕ → Ω → ℝ≥0
  | 0,_ => 0
  | k+1,ω =>
    (if (E.supportRecord H false k ω).2=Sum.inr () then H
      else (E.supportRecord H false k ω).1.toNNReal)+
        ⟨E.own.data.toPhysicalNoiseData.pause false,
          (E.own.data.toPhysicalNoiseData.pause_pos false).le⟩

theorem comparisonClock_measurable (E : StateExperiment Ω N n T Λ J) (H : ℝ≥0) (k : ℕ) :
    Measurable (comparisonClock E H k) := by
  classical
  cases k with
  | zero => exact measurable_const
  | succ k =>
    have hs := E.support_record_measurable H false k
    exact (measurable_const.ite (measurableSet_eq_fun hs.snd measurable_const)
      (measurable_real_toNNReal.comp hs.fst)).add_const _

/-- Discard all pre-clock state observations. Before the clock the path
is the single entering state; if the clock exceeds H only deferral matters. -/
def afterClock (H r : ℝ≥0) (z : C(HorizonTime H,MindState (Fin N) n T Λ)) :
    C(HorizonTime H,MindState (Fin N) n T Λ) :=
  z.comp ⟨fun t ↦ ⟨max (t : ℝ) (min (r : ℝ) H),
    (t.property.1.trans (le_max_left _ _)),
    max_le t.property.2 (min_le_right _ _)⟩,by fun_prop⟩

omit [Fintype T] [Fintype Λ] in
theorem afterClock_measurable [Finite T] [Finite Λ] (H : ℝ≥0) :
    Measurable (fun p : ℝ≥0 × C(HorizonTime H,MindState (Fin N) n T Λ) ↦
      afterClock H p.1 p.2) := by
  have := Fintype.ofFinite T
  have := Fintype.ofFinite Λ
  apply ContinuousMap.measurable_iff_eval.mpr
  intro t
  change Measurable (fun p : ℝ≥0 × C(HorizonTime H,MindState (Fin N) n T Λ) ↦
    p.2 ⟨max (t : ℝ) (min (p.1 : ℝ) H),
      t.property.1.trans (le_max_left _ _),
      max_le t.property.2 (min_le_right _ _)⟩)
  fun_prop

/-- A raw observation of the entering clock and its state continuation,
with no prior state path, response or inferred price in the observation. -/
def queryObservation (E : StateExperiment Ω N n T Λ J) (H : ℝ≥0) (k : ℕ) (ω : Ω) :=
  (comparisonClock E H k ω,
    afterClock H (comparisonClock E H k ω) (comparisonPath E H ω))

theorem queryObservation_measurable (E : StateExperiment Ω N n T Λ J) (H : ℝ≥0) (k : ℕ) :
    Measurable (queryObservation E H k) :=
  (comparisonClock_measurable E H k).prodMk
    ((afterClock_measurable H).comp
      ((comparisonClock_measurable E H k).prodMk (comparisonPath_measurable E H)))

/-- The original next response is the existing compact native-search
statistic of the entering clock and continuation. This includes a qualified
release, fixed tie priority and every deferral, without a new record. -/
theorem query_observation_record (E : StateExperiment Ω N n T Λ J)
    (H : ℝ≥0) (k : ℕ) (ω : Ω) :
    E.supportRecord H false k ω=
      nativeRecordHistorySlot (compactNativeRecord H.coe_nonneg
        (comparisonClock E H k ω,
          ⟨fun t ↦ E.mind.reads.guards false (retractPath (queryObservation E H k ω).2 t),
            by fun_prop⟩)
        (fun t ↦ E.mind.reads.scores false
          ((retractPath (queryObservation E H k ω).2).IccExtend H.coe_nonneg t))) := by
  classical
  let G := E.supportHistory ω
  let r := comparisonClock E H k ω
  let z := (queryObservation E H k ω).2
  let g : C(HorizonTime H,Fin N → ℝ) :=
    ⟨fun t ↦ E.mind.reads.guards false (retractPath z t),by fun_prop⟩
  let v := fun t ↦ E.mind.reads.scores false ((retractPath z).IccExtend H.coe_nonneg t)
  let S := (G.native H false).search k
  let S' := compactNativeSearch H.coe_nonneg (r,g) v
  have hclock : (S.event=none ∧ (H : ℝ) < r) ∨ (G.native H false).release k=r := by
    cases k with
    | zero =>
      right
      exact (G.native H false).initial_release
    | succ l =>
      cases he : ((G.native H false).search l).event with
      | none =>
        left
        refine ⟨(G.native H false).terminal l he,?_⟩
        dsimp [r,comparisonClock]
        rw [E.support_record_eq,he]
        simp only [Option.elim_none,emptyActionSlot,ite_true]
        exact lt_add_of_pos_right _ (E.own.data.toPhysicalNoiseData.pause_pos false)
      | some p =>
        right
        have ht0 := native_event_time_lower (G.native H false) l p.1 p.2 he
        have ht : 0 ≤ p.1 := (mul_nonneg (Nat.cast_nonneg _) (G.native H false).positive_pause.le).trans ht0
        rw [(G.native H false).next_release l p.1 p.2 he]
        dsimp [r,comparisonClock]
        rw [E.support_record_eq,he]
        simp only [Option.elim_some,Sum.inl_ne_inr,ite_false,
          Real.coe_toNNReal _ ht]
        rfl
  have heval (t : ℝ) (ht : t ∈ Icc (r : ℝ) (H : ℝ)) :
      (retractPath z).IccExtend H.coe_nonneg t=G.realPath t := by
    have ht0 : 0 ≤ t := r.coe_nonneg.trans ht.1
    change Set.IccExtend H.coe_nonneg (retractPath z) t=G.realPath t
    rw [Set.IccExtend_val H.coe_nonneg (retractPath z) ⟨t,ht0,ht.2⟩]
    apply Subtype.ext
    have hmax : max t (min (r : ℝ) H)=t := max_eq_left ((min_le_left _ _).trans ht.1)
    change (physicalRetract ((comparisonPath E H ω) ⟨max t (min (r : ℝ) H),
      ht0.trans (le_max_left _ _),max_le ht.2 (min_le_right _ _)⟩)).val=
      (G.realPath t).val
    simp only [hmax,comparisonPath,processPath,ContinuousMap.coe_mk]
    change (physicalRetract (G.realPath t).val).val=(G.realPath t).val
    exact physicalRetract_of_physical (G.realPath t).property
  have hev : S'.event=S.event := by
    rcases hclock with ⟨hn,hr⟩ | hr
    · rw [hn]
      apply (native_none_iff S').mpr
      intro t ht i
      exact False.elim ((not_le_of_gt hr) (ht.1.trans ht.2))
    · have hg (t) (ht : t ∈ Icc (r : ℝ) (H : ℝ)) (i) :
          0 ≤ E.mind.reads.guards false (G.realPath t) i ↔ 0 ≤ g.IccExtend H.coe_nonneg t i := by
        have ht0 := r.coe_nonneg.trans ht.1
        change _ ↔ 0 ≤ Set.IccExtend H.coe_nonneg g t i
        rw [Set.IccExtend_val H.coe_nonneg g ⟨t,ht0,ht.2⟩]
        change _ ↔ 0 ≤ E.mind.reads.guards false (retractPath z ⟨t,ht0,ht.2⟩) i
        rw [← show (retractPath z).IccExtend H.coe_nonneg t=retractPath z ⟨t,ht0,ht.2⟩ from
          Set.IccExtend_val H.coe_nonneg (retractPath z) ⟨t,ht0,ht.2⟩,heval t ht]
      have hv (t) (ht : t ∈ Icc (r : ℝ) (H : ℝ)) (i j) :
          E.mind.reads.scores false (G.realPath t) i ≤ E.mind.reads.scores false (G.realPath t) j ↔
            v t i ≤ v t j := by
        change _ ↔ E.mind.reads.scores false ((retractPath z).IccExtend H.coe_nonneg t) i ≤
          E.mind.reads.scores false ((retractPath z).IccExtend H.coe_nonneg t) j
        rw [heval t ht]
      cases hs : S.event with
      | some p =>
        have hatt := S.attained p.1 p.2 hs
        exact native_event_local_order_transfer S S' hr.symm p.2 hs hatt.2.1
          (fun t ht i ↦ hg t ⟨by simpa only [← hr] using ht.1,ht.2.trans hatt.2.1⟩ i)
          (hv p.1 ⟨by simpa only [← hr] using hatt.1,hatt.2.1⟩)
      | none =>
        apply (native_none_iff S').mpr
        intro t ht i
        apply lt_of_not_ge
        intro hi
        have hh := S.deferred hs t ⟨by simpa only [hr] using ht.1,ht.2⟩ i
        exact (not_lt_of_ge ((hg t ht i).mpr hi)) hh
  change E.supportRecord H false k ω=nativeRecordHistorySlot (compactNativeRecord H.coe_nonneg (r,g) v)
  rw [compactNativeRecord_exact,hev,E.support_record_eq]
  cases hs : S.event <;> simp [nativeRecordHistorySlot]

/-- Matching the joint entering-clock/state-continuation law and the local
read gives exactly the same native response law at any two query indices.
No law for earlier trajectories or native answers is assumed. -/
theorem local_agreement_law (E : StateExperiment Ω N n T Λ J)
    (E' : StateExperiment Ω' N n T Λ J) (H : ℝ≥0) (k k' : ℕ)
    (hreads : E'.mind.reads=E.mind.reads)
    (hlaw : E.ground.μ.map (queryObservation E H k)=E'.ground.μ.map (queryObservation E' H k')) :
    E.ground.μ.map (E.supportRecord H false k)=E'.ground.μ.map (E'.supportRecord H false k') := by
  let statistic := fun p : ℝ≥0 × C(HorizonTime H,MindState (Fin N) n T Λ) ↦
    nativeRecordHistorySlot (compactNativeRecord H.coe_nonneg
      (p.1,⟨fun t ↦ E.mind.reads.guards false (retractPath p.2 t),by fun_prop⟩)
      (fun t ↦ E.mind.reads.scores false ((retractPath p.2).IccExtend H.coe_nonneg t)))
  have hm : Measurable statistic := by
    have hr : Measurable (fun p : ℝ≥0 × C(HorizonTime H,MindState (Fin N) n T Λ) ↦
        retractPath p.2) :=
      (ContinuousMap.continuous_postcomp
        (⟨physicalRetract,continuous_physicalRetract⟩ :
          C(MindState (Fin N) n T Λ,PhysicalState N n T Λ))).measurable.comp measurable_snd
    apply nativeRecordHistorySlot_measurable.comp
    apply compactNativeRecord_measurable_parameters H.coe_nonneg _ _ _ measurable_fst
    · exact (ContinuousMap.continuous_postcomp (E.mind.reads.guards false)).measurable.comp hr
    · exact (native_read_extend_continuous H.coe_nonneg (E.mind.reads.scores false)).measurable.comp
        ((hr.comp measurable_fst).prodMk measurable_snd)
  have hh := battery_statistic_law E.ground.μ E'.ground.μ (queryObservation E H k)
    (queryObservation E' H k') (queryObservation_measurable E H k)
    (queryObservation_measurable E' H k') hlaw statistic hm
  have ha : statistic ∘ queryObservation E H k=E.supportRecord H false k := by
    funext ω
    exact (query_observation_record E H k ω).symm
  have hb : statistic ∘ queryObservation E' H k'=E'.supportRecord H false k' := by
    funext ω
    rw [query_observation_record E' H k' ω]
    simp only [hreads,statistic,Function.comp_apply,queryObservation]
  simpa only [ha,hb] using hh
end
end MindFormal.DescribedChoice
