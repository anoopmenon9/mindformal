import MindFormal.Chapters.Ch13.DescribedCashNative
import MindFormal.Run.StatePieces
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false
namespace MindFormal.DescribedChoice
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
  {N n : ℕ} {T Λ J : Type*} [Fintype T] [Fintype Λ] [Fintype J]

/-- The already measurable state-path observation, with no native record
or response built into its data. -/
def comparisonPath (E : StateExperiment Ω N n T Λ J) (H : ℝ≥0) :
    Ω → C(HorizonTime (H : ℝ),MindState (Fin N) n T Λ) :=
  processPath (fun ω ↦ continuous_subtype_val.comp (E.supportHistory ω).path.continuous) H

theorem comparisonPath_measurable (E : StateExperiment Ω N n T Λ J) (H : ℝ≥0) :
    Measurable (comparisonPath E H) := by
  apply ContinuousMap.measurable_iff_eval.mpr
  intro t
  exact measurable_subtype_coe.comp
    (((physicalBrownian_adapted_stopping E.own.data.toPhysicalNoiseData).1 t.1.toNNReal).mono
      (E.ground.filtration.le _) le_rfl)

/-- The original support record is the existing pathRecord statistic of
the original physical path. In particular this is an identification proof,
not a second record interface. -/
theorem support_record_path (E : StateExperiment Ω N n T Λ J)
    (H : ℝ≥0) (c : Bool) (k : ℕ) (ω : Ω) :
    E.supportRecord H c k ω=
      (pathRecord E.mind.reads E.own.data.toPhysicalNoiseData.pause
        E.own.data.toPhysicalNoiseData.pause_pos H.coe_nonneg (comparisonPath E H ω) c).val k := by
  let G := E.supportHistory ω
  have heval (t : ℝ) (ht : t ∈ Icc 0 (H : ℝ)) :
      (retractPath (comparisonPath E H ω)).IccExtend H.coe_nonneg t=G.realPath t := by
    change Set.IccExtend H.coe_nonneg (retractPath (comparisonPath E H ω)) t=G.realPath t
    rw [Set.IccExtend_val H.coe_nonneg (retractPath (comparisonPath E H ω)) ⟨t,ht⟩]
    apply Subtype.ext
    exact physicalRetract_of_physical (G.realPath t).property
  have hh := native_history_order_eq (G.native H c)
    (pathSchedule E.mind.reads E.own.data.toPhysicalNoiseData.pause
      E.own.data.toPhysicalNoiseData.pause_pos H.coe_nonneg (comparisonPath E H ω) c)
    (by intro t ht i; change 0 ≤ E.mind.reads.guards c (G.realPath t) i ↔
          0 ≤ E.mind.reads.guards c ((retractPath (comparisonPath E H ω)).IccExtend H.coe_nonneg t) i;
        rw [heval t ht])
    (by intro t ht i j; change E.mind.reads.scores c (G.realPath t) i ≤ E.mind.reads.scores c (G.realPath t) j ↔
          E.mind.reads.scores c ((retractPath (comparisonPath E H ω)).IccExtend H.coe_nonneg t) i ≤
            E.mind.reads.scores c ((retractPath (comparisonPath E H ω)).IccExtend H.coe_nonneg t) j;
        rw [heval t ht])
  rw [E.support_record_eq]
  have hk := congrFun (congrArg Subtype.val hh.symm) k
  cases he : ((G.native H c).search k).event <;>
    simpa [nativeActionHistory,he,pathRecord] using hk

/-- The unchanged representation/continuation law, read and clocks give
the same law for every finite native response catalogue. State-dependent
loading, carried histories, ties and deferrals are all retained. -/
theorem agreement_law (E : StateExperiment Ω N n T Λ J)
    (E' : StateExperiment Ω' N n T Λ J) (H : ℝ≥0)
    (hreads : E'.mind.reads=E.mind.reads)
    (hpause : E'.own.data.toPhysicalNoiseData.pause=E.own.data.toPhysicalNoiseData.pause)
    (hlaw : E.ground.μ.map (comparisonPath E H)=E'.ground.μ.map (comparisonPath E' H))
    (M : ℕ) (slot : Fin M → ℕ) :
    E.ground.μ.map (fun ω ↦ fun k : Fin M ↦ E.supportRecord H false (slot k) ω)=
      E'.ground.μ.map (fun ω ↦ fun k : Fin M ↦ E'.supportRecord H false (slot k) ω) := by
  let statistic := fun z : C(HorizonTime (H : ℝ),MindState (Fin N) n T Λ) ↦
    fun k : Fin M ↦ (pathRecord E.mind.reads E.own.data.toPhysicalNoiseData.pause
      E.own.data.toPhysicalNoiseData.pause_pos H.coe_nonneg z false).val (slot k)
  have hs : Measurable statistic := by
    apply Measurable.of_eval
    intro k
    exact (measurable_pi_apply (slot k)).comp (measurable_subtype_coe.comp
      (measurable_pathRecord E.mind.reads E.own.data.toPhysicalNoiseData.pause
        E.own.data.toPhysicalNoiseData.pause_pos H.coe_nonneg measurable_id false))
  have he := battery_statistic_law E.ground.μ E'.ground.μ (comparisonPath E H) (comparisonPath E' H)
    (comparisonPath_measurable E H) (comparisonPath_measurable E' H) hlaw statistic hs
  have ha : statistic ∘ comparisonPath E H=
      fun ω ↦ fun k : Fin M ↦ E.supportRecord H false (slot k) ω := by
    funext ω k
    exact (support_record_path E H false (slot k) ω).symm
  have hb : statistic ∘ comparisonPath E' H=
      fun ω ↦ fun k : Fin M ↦ E'.supportRecord H false (slot k) ω := by
    funext ω k
    rw [support_record_path E' H false (slot k) ω]
    dsimp [statistic,Function.comp_def]
    simp only [hreads,hpause]
  simpa only [ha,hb] using he

/-- A common strictly increasing complete comparator gives exactly the
same signed mean-side test as its switch root, for gains and losses. -/
theorem monotone_mean_agreement (F : ℝ → ℝ) (I : Set ℝ) (Q root mean sign : ℝ)
    (hmono : StrictMonoOn F I) (hroot : root ∈ I) (hmean : mean ∈ I)
    (hQ : F root=Q) (hsign : sign=1 ∨ sign=-1) :
    (0 < sign*(Q-F mean) ↔ sign*mean < sign*root) ∧
      (sign*(Q-F mean) < 0 ↔ sign*root < sign*mean) := by
  have hl : F mean < Q ↔ mean < root := by rw [← hQ]; exact hmono.lt_iff_lt hmean hroot
  have hr : Q < F mean ↔ root < mean := by rw [← hQ]; exact hmono.lt_iff_lt hroot hmean
  rcases hsign with rfl | rfl
  · constructor
    · simpa only [one_mul,sub_pos] using hl
    · simpa only [one_mul,sub_neg] using hr
  · constructor
    · have hh : 0 < -1*(Q-F mean) ↔ Q < F mean := by constructor <;> intro h <;> linarith
      rw [hh,hr]
      constructor <;> intro h <;> linarith
    · have hh : -1*(Q-F mean) < 0 ↔ F mean < Q := by constructor <;> intro h <;> linarith
      rw [hh,hl]
      constructor <;> intro h <;> linarith

end
end MindFormal.DescribedChoice
