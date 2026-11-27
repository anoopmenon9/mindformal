import MindFormal.Example.A617Settling.NativeShift
import MindFormal.Example.A617Settling.Continuing
import MindFormal.Tools.A617Settling.MeasurableGain
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 256

/-! A countably measurable native learning event for stationary disintegration. -/
namespace MindFormal.A617Settling
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal
attribute [local instance] Classical.decEq Classical.propDecidable
variable {A : Type} [Fintype A] [Nonempty A]
variable {Ω : Type*} [MeasurableSpace Ω]

def physicalRead (ε : ℝ) (hε : 0 < ε)
    (G : EquationGround Ω (A × UnconfinedLearning.Coord)) (complete : CompletedEquationGround G)
    (a : A) (t : ℝ≥0) (p : NativeSample A) : Physical :=
  (((A595Continuing.groupProgram .settling ε hε G complete t).update p).1 a).1

theorem physicalRead_measurable (ε : ℝ) (hε : 0 < ε)
    (G : EquationGround Ω (A × UnconfinedLearning.Coord)) (complete : CompletedEquationGround G)
    (a : A) (t : ℝ≥0) : Measurable (physicalRead ε hε G complete a t) :=
  (((measurable_pi_apply a).comp
    (A595Continuing.groupProgram .settling ε hε G complete t).update_measurable.fst)).fst

def forecastRead (ε : ℝ) (hε : 0 < ε)
    (G : EquationGround Ω (A × UnconfinedLearning.Coord)) (complete : CompletedEquationGround G)
    (a : A) (t : ℝ≥0) (p : NativeSample A) : ℝ :=
  presenceRate (physicalRead ε hε G complete a t p).val -
    presence (physicalRead ε hε G complete a t p).val

def gainRead (ε : ℝ) (hε : 0 < ε)
    (G : EquationGround Ω (A × UnconfinedLearning.Coord)) (complete : CompletedEquationGround G)
    (a : A) (t : ℝ≥0) (bits : A → Bool) (p : NativeSample A) : ℝ :=
  gainAt ε (fun _ ↦ A595Continuing.received bits a)
    (physicalRead ε hε G complete a t p).val

def enterGain (ε : ℝ) (a : A) (bits : A → Bool) (p : NativeSample A) : ℝ :=
  gainAt ε (fun _ ↦ A595Continuing.received bits a) (p.1.1 a).1.val

theorem forecastRead_measurable (ε : ℝ) (hε : 0 < ε)
    (G : EquationGround Ω (A × UnconfinedLearning.Coord)) (complete : CompletedEquationGround G)
    (a : A) (t : ℝ≥0) : Measurable (forecastRead ε hε G complete a t) :=
  ((presenceRate_continuous.sub presence_continuous).measurable).comp
    (physicalRead_measurable ε hε G complete a t)

theorem gainRead_measurable (ε : ℝ) (hε : 0 < ε)
    (G : EquationGround Ω (A × UnconfinedLearning.Coord)) (complete : CompletedEquationGround G)
    (a : A) (t : ℝ≥0) (bits : A → Bool) : Measurable (gainRead ε hε G complete a t bits) := by
  unfold gainRead
  simp_rw [gainAt_pair]
  exact measurable_gainPair measurable_const
    (forecastRead_measurable ε hε G complete a t)
    ((value_continuous 0).measurable.comp (physicalRead_measurable ε hε G complete a t))
    ((value_continuous 1).measurable.comp (physicalRead_measurable ε hε G complete a t))

omit [Nonempty A] in
theorem enterGain_measurable (ε : ℝ) (a : A) (bits : A → Bool) :
    Measurable (enterGain ε a bits) := by
  have hx : Measurable (fun p : NativeSample A ↦ (p.1.1 a).1) :=
    (((measurable_pi_apply a).comp measurable_fst.fst).fst)
  unfold enterGain
  simp_rw [gainAt_pair]
  exact measurable_gainPair measurable_const
    ((presenceRate_continuous.sub presence_continuous).measurable.comp hx)
    ((value_continuous 0).measurable.comp hx) ((value_continuous 1).measurable.comp hx)

def LearningSample (ε : ℝ) (hε : 0 < ε)
    (G : EquationGround Ω (A × UnconfinedLearning.Coord)) (complete : CompletedEquationGround G)
    (p : NativeSample A) : Prop :=
  (∀ (a : A) (q : ℚ) (u v : A → Bool), 0 < (q : ℝ) →
    forecastRead ε hε G complete a (q : ℝ).toNNReal p ≠ 0 →
    gainRead ε hε G complete a (q : ℝ).toNNReal u p ≠ enterGain ε a v p) ∧
  (∀ (a : A) (n : ℕ), ∃ q : ℚ, 0 < (q : ℝ) ∧ (q : ℝ) < 1/(n+1 : ℝ) ∧
    forecastRead ε hε G complete a (q : ℝ).toNNReal p ≠ 0) ∧
  (∀ (a : A) (N : ℕ), ∃ n : ℕ, N ≤ n ∧
    4 < activity (physicalRead ε hε G complete a (blockStart n+4) p).val)

theorem learningSample_measurable (ε : ℝ) (hε : 0 < ε)
    (G : EquationGround Ω (A × UnconfinedLearning.Coord)) (complete : CompletedEquationGround G) :
    MeasurableSet {p | LearningSample ε hε G complete p} := by
  unfold LearningSample
  rw [ofPred_and]
  apply MeasurableSet.inter
  · simp only [ofPred_forall]
    apply MeasurableSet.iInter; intro a
    apply MeasurableSet.iInter; intro q
    apply MeasurableSet.iInter; intro u
    apply MeasurableSet.iInter; intro v
    by_cases hq : 0 < (q : ℝ)
    · have h1 := measurableSet_eq_fun (forecastRead_measurable ε hε G complete a (q : ℝ).toNNReal)
        (measurable_const (a := (0 : ℝ)))
      have h2 := measurableSet_eq_fun (gainRead_measurable ε hε G complete a (q : ℝ).toNNReal u)
        (enterGain_measurable ε a v)
      convert h1.union h2.compl using 1
      ext p
      simp [hq, imp_iff_not_or]
    · simp [hq]
  · rw [ofPred_and]
    apply MeasurableSet.inter
    · simp only [ofPred_forall, ofPred_exists]
      apply MeasurableSet.iInter; intro a
      apply MeasurableSet.iInter; intro n
      apply MeasurableSet.iUnion; intro q
      by_cases hq : 0 < (q : ℝ) ∧ (q : ℝ) < 1/(n+1 : ℝ)
      · simp only [hq.1, hq.2, true_and]
        exact (measurableSet_eq_fun
          (forecastRead_measurable ε hε G complete a (q : ℝ).toNNReal)
          (measurable_const (a := (0 : ℝ)))).compl
      · convert MeasurableSet.empty using 1
        ext p
        simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
        intro h1 h2
        exact (hq ⟨h1,h2⟩).elim
    · simp only [ofPred_forall, ofPred_exists]
      apply MeasurableSet.iInter; intro a
      apply MeasurableSet.iInter; intro N
      apply MeasurableSet.iUnion; intro n
      by_cases hn : N ≤ n
      · simp only [hn, true_and]
        exact measurableSet_lt measurable_const (activity_continuous.measurable.comp
          (physicalRead_measurable ε hε G complete a _))
      · simp [hn]

theorem physicalRead_native (ε : ℝ) (hε : 0 < ε)
    (G : EquationGround Ω (A × UnconfinedLearning.Coord)) (complete : CompletedEquationGround G)
    (s : A595Continuing.GroupState A) (a : A) (t : ℝ≥0) (ω : Ω) :
    physicalRead ε hε G complete a t (s,residualSources G ω) =
      (Residual.native ε hε G complete s a ω).path t :=
  Residual.fullState_physical ε hε G complete s t ω a

theorem physicalRead_native_val (ε : ℝ) (hε : 0 < ε)
    (G : EquationGround Ω (A × UnconfinedLearning.Coord)) (complete : CompletedEquationGround G)
    (s : A595Continuing.GroupState A) (a : A) (t : ℝ≥0) (ω : Ω) :
    (physicalRead ε hε G complete a t (s,residualSources G ω)).val =
      (Residual.native ε hε G complete s a ω).state t := by
  rw [physicalRead_native]
  simp only [Evolution.state, Evolution.realPath, ContinuousMap.coe_mk, Real.toNNReal_coe]

theorem learningSample_original_ae (ε : ℝ) (hε : 0 < ε)
    (G : EquationGround Ω (A × UnconfinedLearning.Coord)) (complete : CompletedEquationGround G)
    (s : A595Continuing.GroupState A) :
    ∀ᵐ ω ∂G.μ, LearningSample ε hε G complete (s,residualSources G ω) := by
  have hlevels (a : A) (q : ℚ) (u v : A → Bool) : ∀ᵐ ω ∂G.μ, 0 < (q : ℝ) →
      forecastRead ε hε G complete a (q : ℝ).toNNReal (s,residualSources G ω) ≠ 0 →
      gainRead ε hε G complete a (q : ℝ).toNNReal u (s,residualSources G ω) ≠
        enterGain ε a v (s,residualSources G ω) := by
    by_cases hq : 0 < (q : ℝ)
    · have hh := Residual.native_gainPair_ne ε hε G complete s a (q : ℝ).toNNReal
        (ne_of_gt (Real.toNNReal_pos.mpr hq)) (A595Continuing.received u a)
        (gainAt ε (fun _ ↦ A595Continuing.received v a) (s.1 a).1.val)
      filter_upwards [hh] with ω hω _ hf
      unfold gainRead forecastRead at *
      rw [physicalRead_native]
      rw [gainAt_pair]
      simpa only [enterGain, Evolution.state, Evolution.realPath, ContinuousMap.coe_mk,
        Real.toNNReal_coe] using hω (by simpa only [physicalRead_native_val] using hf)
    · exact .of_forall fun _ hp ↦ (hq hp).elim
  filter_upwards [ae_all_iff.mpr fun a : A ↦ ae_all_iff.mpr fun q : ℚ ↦
      ae_all_iff.mpr fun u : A → Bool ↦ ae_all_iff.mpr fun v : A → Bool ↦ hlevels a q u v,
    ae_all_iff.mpr fun a : A ↦ Residual.native_forecast_nonzero ε hε G complete s a,
    ae_all_iff.mpr fun a : A ↦ Residual.ae_frequently_high_activity ε hε G complete s a]
    with ω hlevels hf hh
  refine ⟨hlevels, ?_, ?_⟩
  · intro a n
    let δ : ℝ≥0 := 1/(n+1 : ℝ≥0)
    have hδ : 0 < δ := by dsimp [δ]; positivity
    let R := Residual.native ε hε G complete s a ω
    let f := fun t : ℝ ↦ presenceRate (R.state t)-presence (R.state t)
    have hopen : IsOpen (Ioo (0 : ℝ) δ ∩ {t | f t ≠ 0}) :=
      isOpen_Ioo.inter
        ((isClosed_eq (Residual.forecast_continuous R) continuous_const).isOpen_compl)
    obtain ⟨t,ht0,htδ,hft⟩ := hf a δ hδ
    obtain ⟨q,hq⟩ := Rat.denseRange_cast.exists_mem_open hopen ⟨t,⟨ht0,htδ⟩,hft⟩
    refine ⟨q, hq.1.1, ?_, ?_⟩
    · simpa only [δ, NNReal.coe_div, NNReal.coe_one, NNReal.coe_add,
        NNReal.coe_natCast] using hq.1.2
    · unfold forecastRead
      rw [physicalRead_native_val]
      change f ((q : ℝ).toNNReal : ℝ) ≠ 0
      rw [Real.coe_toNNReal _ hq.1.1.le]
      exact hq.2
  · intro a N
    obtain ⟨n, hn, hN⟩ := ((hh a).and_eventually (eventually_ge_atTop N)).exists
    refine ⟨n, hN, ?_⟩
    simpa only [physicalRead_native_val, NNReal.coe_add, NNReal.coe_ofNat] using hn

theorem learningSample_stationary_ae (ε : ℝ) (hε : 0 < ε)
    (G : EquationGround Ω (A × UnconfinedLearning.Coord)) (complete : CompletedEquationGround G)
    (π : ProbabilityMeasure (A595Continuing.GroupState A)) :
    ∀ᵐ p ∂((π : Measure (A595Continuing.GroupState A)).prod
      (A595Continuing.groupFreshLaw .settling ε hε G complete)),
      LearningSample ε hε G complete p := by
  apply (Measure.ae_prod_iff_ae_ae (learningSample_measurable ε hε G complete)).mpr
  apply Eventually.of_forall
  intro s
  have hs : Measurable (residualSources G) :=
    (A595Continuing.sourceLaw_empty G).continuousSources_measurable complete
  change ∀ᵐ w ∂G.μ.map (residualSources G), LearningSample ε hε G complete (s,w)
  exact (ae_map_iff hs.aemeasurable
    ((learningSample_measurable ε hε G complete).preimage measurable_prodMk_left)).mpr
      (learningSample_original_ae ε hε G complete s)

end
end MindFormal.A617Settling
