import MindFormal.Run.OwnIntegral
import MindFormal.Run.SupportHistory
import MindFormal.Tools.ConstantIntegral
import MindFormal.Tools.BrownianStrongMarkov
import MindFormal.Tools.ContinuousSources
import MindFormal.Tools.LoadedBrownian
import MindFormal.Tools.SequentialEvents
import MindFormal.Tools.NativeTimes
set_option linter.style.header false

/-! PG1.14b–e: constant own innovations and excursions after finite stopping times.
The rows priced by an event are explicitly selected; value rows need not be charged.
-/
namespace MindFormal
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal BigOperators symmDiff

namespace RestartedExcursion
variable {J D : Type*} [Fintype J] [Fintype D]

/-- Countable observation of reaching a level on a compact interval. On continuous
paths `sampled_iff` identifies this with the exact, closed excursion event. -/
def sampled (a : D → J → ℝ) (b : D → ℝ) (h : ℝ≥0) : Set (J → ℝ≥0 → ℝ) :=
  {f | ∃ d, ∀ r : ℚ, (r : ℝ) < b d → ∃ q : ℚ,
    (r : ℝ) < |∑ j, a d j * f j (rationalGridTime h q)|}

omit [Fintype D] in
/-- The countable excursion test is measurable in the existing path product
space, with arbitrary fixed rows, levels and horizon. -/
theorem sampled_measurable [Countable D] (a : D → J → ℝ) (b : D → ℝ) (h : ℝ≥0) :
    MeasurableSet (sampled a b h) := by
  change MeasurableSet {f : J → ℝ≥0 → ℝ | ∃ d, ∀ r : ℚ,
    (r : ℝ) < b d → ∃ q : ℚ, (r : ℝ) < |∑ j, a d j * f j (rationalGridTime h q)|}
  measurability

omit [Fintype D] in
/-- For continuous source paths the countable test includes an excursion exactly
at the level, including an attained maximum at either endpoint. -/
theorem sampled_iff (a : D → J → ℝ) (b : D → ℝ) (h : ℝ≥0)
    (f : J → ℝ≥0 → ℝ) (hf : ∀ j, Continuous (f j)) :
    f ∈ sampled a b h ↔ ∃ d, ∃ t ≤ h, b d ≤ |∑ j, a d j * f j t| := by
  apply exists_congr
  intro d
  have hc : Continuous (fun t ↦ |∑ j, a d j * f j t|) :=
    (continuous_finsetSum _ fun j _ ↦ (hf j).const_mul _).abs
  constructor
  · intro hd
    apply (continuous_sup_crossing_iff hc h (b d)).mp
    by_contra hn
    obtain ⟨r, hr, hrb⟩ := exists_rat_btwn (lt_of_not_ge hn)
    obtain ⟨q, hq⟩ := hd r hrb
    have hle := le_csSup (isCompact_Icc.image hc).bddAbove
      (show |∑ j, a d j * f j (rationalGridTime h q)| ∈
        (fun t ↦ |∑ j, a d j * f j t|) '' Icc 0 h from
          ⟨rationalGridTime h q, ⟨bot_le, min_le_right _ _⟩, rfl⟩)
    exact (not_lt_of_ge hle) (hr.trans hq)
  · rintro ⟨t, ht, hb⟩ r hr
    exact (continuous_crossing_rational_grid hc h r).mp ⟨t, ht, hr.trans_le hb⟩

end RestartedExcursion

namespace StateExperiment
variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J] (E : StateExperiment Ω N n T Λ J)

/-- PG1.14: at constant loading, every coordinate of the original own driver is
its loading of the original sources, simultaneously through the horizon. The
only extra datum is `C`, the instance's constant matrix; no driver identity is
assumed. Trace rows are zero by admission, so they are covered as well. -/
theorem ownPath_constant (C : ConstantInstanceNoise E.mind) :
    ∀ᵐ ω ∂E.ground.μ, ∀ t ≤ E.horizon, ∀ c,
      E.ownPath t ω c = loadedSum (C.matrix c) E.ground.brownian t ω := by
  have := E.ground.probability
  have hB : BrownianFiltration E.ground.μ E.ground.filtration E.ground.brownian :=
    E.bridge.brownian
  have hf (c : CoordinateIndex (Fin N) n T Λ) (j : J) :
      ∀ᵐ ω ∂E.ground.μ,
        ∀ᵐ (s : ℝ≥0) ∂MathFin.ItoIntegralCLM.timeMeasure_T E.horizon,
          E.ownLoading ω s c j =
            ItoFiltration.constRow (ℱ := E.ground.filtration)
              (μ := E.ground.μ) E.horizon (C.matrix c j) (s, ω) := by
    have he := ItoFiltration.coeFn_constRow (ℱ := E.ground.filtration)
      (μ := E.ground.μ) E.horizon (C.matrix c j)
    have ht := ItoFiltration.ae_ae_of_ae_predMeasure
      (ℱ := E.ground.filtration) (T := E.horizon)
      (P := fun z ↦ ItoFiltration.constRow (ℱ := E.ground.filtration)
        (μ := E.ground.μ) E.horizon (C.matrix c j) z = C.matrix c j)
      ((Lp.stronglyMeasurable _).measurableSet_eq_fun stronglyMeasurable_const) he
    filter_upwards [ht] with ω hω
    filter_upwards [hω] with s hs
    rw [hs, ownLoading, C.constant]
  filter_upwards [ae_all_iff.mpr fun c ↦ E.ownPath_eq_integral_of_loading c
      (fun j ↦ ItoFiltration.constRow E.horizon (C.matrix c j)) (hf c),
    ae_all_iff.mpr fun c ↦ ItoFiltration.itoVecCont_constRow
      hB E.horizon (C.matrix c),
    ae_all_iff.mpr fun j ↦ (E.ground.isBrownian j).eval_zero_ae_eq_zero]
      with ω hown hint hzero t ht c
  rw [hown c t, hint c t, min_eq_left ht]
  simp only [hzero, sub_zero, loadedSum]

variable {D : Type*} [Fintype D]

/-- The exact event in PG1.14b: a selected own innovation, measured from the
random block start, reaches its positive allowance by the end of the block. -/
def ownExcursion (rows : D → CoordinateIndex (Fin N) n T Λ) (b : D → ℝ)
    (τ : Ω → ℝ≥0) (h : ℝ≥0) : Set Ω :=
  {ω | ∃ d, ∃ t ≤ h, b d ≤ |E.ownPath (τ ω + t) ω (rows d) -
    E.ownPath (τ ω) ω (rows d)|}

omit [Fintype D] in
/-- The complement of the original excursion event bounds the original
physical driver on the whole block, including a random starting time. -/
theorem driver_of_no_excursion
    (rows : D → CoordinateIndex (Fin N) n T Λ) (b : D → ℝ)
    {τ : Ω → ℝ≥0} {h : ℝ≥0} {ω : Ω}
    (hω : E.own.data.toPhysicalNoiseData.Good ω)
    (hbad : ω ∉ E.ownExcursion rows b τ h)
    {r : ℝ} (hr : r ∈ Icc (τ ω : ℝ) (τ ω + h : ℝ≥0)) (d : D) :
    |(E.supportHistory ω).driver r.toNNReal (rows d) -
      (E.supportHistory ω).driver (τ ω) (rows d)| ≤ b d := by
  have hr0 : 0 ≤ r := (τ ω).coe_nonneg.trans hr.1
  have hτr : τ ω ≤ r.toNNReal := by
    apply NNReal.coe_le_coe.mp
    rw [Real.coe_toNNReal _ hr0]
    exact hr.1
  have hrh : r.toNNReal ≤ τ ω + h := Real.toNNReal_le_iff_le_coe.mpr hr.2
  have he : τ ω + (r.toNNReal - τ ω) = r.toNNReal := add_tsub_cancel_of_le hτr
  rw [E.own_driver_eq hω, E.own_driver_eq hω]
  apply le_of_lt
  apply lt_of_not_ge
  intro hn
  apply hbad
  refine ⟨d, r.toNNReal - τ ω, tsub_le_iff_right.mpr ?_, ?_⟩
  · simpa only [add_comm] using hrh
  · rw [he]
    exact hn

omit [Fintype D] in
/-- PG1.14b: the actual excursion equals the measurable future-source test
almost surely. The interval is within the horizon almost surely (`hH`); its
start is otherwise arbitrary. Constant loading is the only noise restriction. -/
theorem ownExcursion_eq_sampled (C : ConstantInstanceNoise E.mind)
    (rows : D → CoordinateIndex (Fin N) n T Λ) (b : D → ℝ)
    (τ : Ω → ℝ≥0) (h : ℝ≥0)
    (hH : ∀ᵐ ω ∂E.ground.μ, τ ω + h ≤ E.horizon) :
    E.ownExcursion rows b τ h =ᵐ[E.ground.μ]
      BrownianFiltration.futureAt E.ground.brownian τ ⁻¹'
        RestartedExcursion.sampled (fun d ↦ C.matrix (rows d)) b h := by
  filter_upwards [E.ownPath_constant C, hH,
    ae_all_iff.mpr fun j ↦ (E.ground.isBrownian j).cont] with ω ho hω hc
  apply propext
  have hfuture : ∀ j, Continuous (BrownianFiltration.futureAt E.ground.brownian τ ω j) :=
    fun j ↦ ((hc j).comp (continuous_const.add continuous_id)).sub continuous_const
  rw [mem_preimage, RestartedExcursion.sampled_iff _ _ _ _ hfuture]
  apply exists_congr
  intro d
  apply exists_congr
  intro t
  apply and_congr_right
  intro ht
  rw [ho (τ ω + t) ((add_le_add le_rfl ht).trans hω),
    ho (τ ω) ((le_add_right le_rfl).trans hω)]
  simp only [loadedSum, BrownianFiltration.futureAt, BrownianFiltration.future,
    mul_sub, Finset.sum_sub_distrib]

omit [Fintype D] in
/-- PG1.14b: the exact own excursion is measurable. Completeness is already a
field of the original experiment; no measurability premise is supplied. -/
theorem ownExcursion_measurable [Countable D] (C : ConstantInstanceNoise E.mind)
    (rows : D → CoordinateIndex (Fin N) n T Λ) (b : D → ℝ)
    {τ : Ω → ℝ≥0} (hτ : IsStoppingTime E.ground.filtration
      (fun ω ↦ (τ ω : WithTop ℝ≥0))) (h : ℝ≥0)
    (hH : ∀ᵐ ω ∂E.ground.μ, τ ω + h ≤ E.horizon) :
    MeasurableSet (E.ownExcursion rows b τ h) := by
  have : E.ground.μ.IsComplete := ⟨fun s hs ↦ E.ground.filtration.le 0 _ (E.completed s hs)⟩
  have hB : BrownianFiltration E.ground.μ E.ground.filtration E.ground.brownian :=
    E.bridge.brownian
  have hs := RestartedExcursion.sampled_measurable (fun d ↦ C.matrix (rows d)) b h
  exact (((hB.aemeasurable_futureAt hτ).nullMeasurableSet_preimage hs).congr
      (E.ownExcursion_eq_sampled C rows b τ h hH).symm).measurable_of_complete

omit [Fintype D] in
/-- PG1.14b: any event known at the block's stopping start is independent of
its exact own-driver excursion. The stopping and horizon conditions are
primitive clock data; the factorization is a conclusion. -/
theorem ownExcursion_indep [Countable D] (C : ConstantInstanceNoise E.mind)
    (rows : D → CoordinateIndex (Fin N) n T Λ) (b : D → ℝ)
    {τ : Ω → ℝ≥0} (hτ : IsStoppingTime E.ground.filtration
      (fun ω ↦ (τ ω : WithTop ℝ≥0))) (h : ℝ≥0)
    (hH : ∀ᵐ ω ∂E.ground.μ, τ ω + h ≤ E.horizon)
    {A : Set Ω} (hA : MeasurableSet[hτ.measurableSpace] A) :
    IndepSet (E.ownExcursion rows b τ h) A E.ground.μ := by
  have := E.ground.probability
  have hB : BrownianFiltration E.ground.μ E.ground.filtration E.ground.brownian :=
    E.bridge.brownian
  let S := RestartedExcursion.sampled (fun d ↦ C.matrix (rows d)) b h
  let f := BrownianFiltration.futureAt E.ground.brownian τ
  have hs : MeasurableSet[MeasurableSpace.comap f inferInstance] (f ⁻¹' S) :=
    ⟨S, RestartedExcursion.sampled_measurable _ _ _, rfl⟩
  have hi : IndepSet (f ⁻¹' S) A E.ground.μ :=
    (hB.futureAt_indep hτ).indepSet_of_measurableSet hs hA
  have hm : MeasurableSet (E.ownExcursion rows b τ h) :=
    E.ownExcursion_measurable C rows b hτ h hH
  have hAm : MeasurableSet A := hτ.measurableSpace_le _ hA
  apply (indepSet_iff_measure_inter_eq_mul hm hAm E.ground.μ).mpr
  have he := E.ownExcursion_eq_sampled C rows b τ h hH
  rw [measure_congr (he.inter EventuallyEq.rfl), measure_congr he]
  exact hi.measure_inter_eq_mul

/-- PG1.14b: a stopped block has the original loaded Brownian excursion
price, summing only over the explicitly selected nonzero rows. Positive `h`
and `b` are the primitive length and allowances; no chance bound is assumed. -/
theorem ownExcursion_probability (C : ConstantInstanceNoise E.mind)
    (rows : D → CoordinateIndex (Fin N) n T Λ) (b : D → ℝ) (hb : ∀ d, 0 < b d)
    {τ : Ω → ℝ≥0} (hτ : IsStoppingTime E.ground.filtration
      (fun ω ↦ (τ ω : WithTop ℝ≥0))) (h : ℝ≥0) (hh : 0 < h)
    (hH : ∀ᵐ ω ∂E.ground.μ, τ ω + h ≤ E.horizon) :
    E.ground.μ.real (E.ownExcursion rows b τ h) ≤
      ∑ d ∈ Finset.univ.filter (fun d ↦ C.matrix (rows d) ≠ 0),
        2 * Real.exp (-(b d ^ 2 / (2 * loadNormSq (C.matrix (rows d)) * h))) := by
  classical
  have := E.ground.probability
  have hB : BrownianFiltration E.ground.μ E.ground.filtration E.ground.brownian :=
    E.bridge.brownian
  let a := fun d ↦ C.matrix (rows d)
  let S := RestartedExcursion.sampled a b h
  have hs := RestartedExcursion.sampled_measurable a b h
  have he : (fun ω j t ↦ E.ground.brownian j t ω) ⁻¹' S =ᵐ[E.ground.μ]
      {ω | ∃ d, ∃ t ≤ h, b d ≤ |loadedSum (a d) E.ground.brownian t ω|} := by
    filter_upwards [ae_all_iff.mpr fun j ↦ (E.ground.isBrownian j).cont] with ω hc
    exact propext (RestartedExcursion.sampled_iff a b h _ hc)
  rw [measureReal_congr (E.ownExcursion_eq_sampled C rows b τ h hH),
    ← map_measureReal_apply_of_aemeasurable (hB.aemeasurable_futureAt hτ) hs,
    hB.map_futureAt_eq_paths hτ,
    map_measureReal_apply_of_aemeasurable
      ((Measurable.of_eval fun j ↦ Measurable.of_eval fun t ↦ hB.measurable j t).aemeasurable) hs,
    measureReal_congr he]
  have hp := loaded_excursion_union E.ground.isBrownian E.ground.joint_independent a h hh b
    (fun d ↦ Real.sqrt (loadNormSq (a d))) hb (fun _ ↦ le_rfl)
  simpa only [Real.sq_sqrt (loadNormSq_nonneg _)] using hp

/-- On the experiment's completed ground, an almost-sure replacement preserves
measurability in every stopped information space. -/
private theorem stopped_measurable_of_ae {τ : Ω → ℝ≥0}
    (hτ : IsStoppingTime E.ground.filtration (fun ω ↦ (τ ω : WithTop ℝ≥0)))
    {A B : Set Ω} (hA : MeasurableSet[hτ.measurableSpace] A)
    (he : A =ᵐ[E.ground.μ] B) : MeasurableSet[hτ.measurableSpace] B := by
  have hn := E.completed (A ∆ B) (measure_symmDiff_eq_zero_iff.mpr he)
  have hn' := hτ.le_measurableSpace_of_const_le (fun _ ↦ bot_le) _ hn
  simpa only [symmDiff_symmDiff_cancel_left] using hA.symmDiff hn'

omit [Fintype D] in
/-- PG1.14b: the exact block excursion is known at its stopping endpoint.
This is proved from the original completed source past and the own-driver
identity. The endpoint's stopping property follows from that of the start. -/
theorem ownExcursion_adapted [Countable D] (C : ConstantInstanceNoise E.mind)
    (rows : D → CoordinateIndex (Fin N) n T Λ) (b : D → ℝ)
    {τ : Ω → ℝ≥0} (hτ : IsStoppingTime E.ground.filtration
      (fun ω ↦ (τ ω : WithTop ℝ≥0))) (h : ℝ≥0)
    (hH : ∀ᵐ ω ∂E.ground.μ, τ ω + h ≤ E.horizon) :
    MeasurableSet[(isStoppingTime_add_const hτ h).measurableSpace]
      (E.ownExcursion rows b τ h) := by
  have hB : BrownianFiltration E.ground.μ E.ground.filtration E.ground.brownian :=
    E.bridge.brownian
  have hσ : IsStoppingTime E.ground.filtration
      (fun ω ↦ ((τ ω + h : ℝ≥0) : WithTop ℝ≥0)) := by
    simpa only [WithTop.coe_add] using isStoppingTime_add_const hτ h
  have hm : Measurable[hσ.measurableSpace] τ := by
    have ht : Measurable[hτ.measurableSpace] τ := by
      exact hτ.measurable.untopA
    exact ht.mono (hτ.measurableSpace_mono hσ (fun ω ↦
      WithTop.coe_le_coe.mpr (show τ ω ≤ τ ω + h from le_add_right le_rfl))) le_rfl
  let past := fun ω j ↦ SourceReplay.stopped (τ ω + h)
    (BrownianFiltration.continuousSources E.ground.brownian ω j)
  have hp : Measurable[hσ.measurableSpace] past :=
    hB.stoppedSources_measurable E.completed hσ
  let future := fun ω j t ↦ past ω j (τ ω + t) - past ω j (τ ω)
  have hfuture : Measurable[hσ.measurableSpace] future := by
    let : MeasurableSpace Ω := hσ.measurableSpace
    refine Measurable.of_eval fun j ↦ Measurable.of_eval fun t ↦ ?_
    have hj := (measurable_pi_apply j).comp hp
    exact (continuous_eval.measurable.comp (hj.prodMk (hm.add_const t))).sub
      (continuous_eval.measurable.comp (hj.prodMk hm))
  have hs :=
    (RestartedExcursion.sampled_measurable (fun d ↦ C.matrix (rows d)) b h).preimage hfuture
  apply E.stopped_measurable_of_ae hσ hs
  have he := E.ownExcursion_eq_sampled C rows b τ h hH
  apply EventuallyEq.trans _ he.symm
  filter_upwards [hB.continuousSources_eq,
    ae_all_iff.mpr fun j ↦ (E.ground.isBrownian j).cont] with ω hc hcont
  apply propext
  have hf : ∀ j, Continuous (future ω j) := fun j ↦
    ((past ω j).continuous.comp (continuous_const.add continuous_id)).sub continuous_const
  rw [mem_preimage, mem_preimage, RestartedExcursion.sampled_iff _ _ _ _ hf,
    RestartedExcursion.sampled_iff _ _ _ _
      (show ∀ j, Continuous (BrownianFiltration.futureAt E.ground.brownian τ ω j) from
        fun j ↦ ((hcont j).comp (continuous_const.add continuous_id)).sub continuous_const)]
  apply exists_congr
  intro d
  apply exists_congr
  intro t
  apply and_congr_right
  intro ht
  simp only [future, past, SourceReplay.stopped, ContinuousMap.coe_mk,
    min_eq_left (add_le_add le_rfl ht), min_eq_left (le_add_right le_rfl), hc,
    BrownianFiltration.futureAt, BrownianFiltration.future]

omit [Fintype D] in
/-- PG1.14e: for any finite sequence of separated stopping starts, the entering
event together with all preceding certificates is known at the next start,
and its probability is the entering probability times the product of the
individual no-excursion probabilities. `C`, the selected rows and levels,
the clocks and their separation/horizon bounds, and the entering event known
at the first clock are primitive data. Independence, preceding-event
measurability and product factorization are all derived, including null prefixes. -/
theorem ownExcursion_prefix [Countable D] (C : ConstantInstanceNoise E.mind)
    (rows : ℕ → D → CoordinateIndex (Fin N) n T Λ) (b : ℕ → D → ℝ)
    (τ : ℕ → Ω → ℝ≥0)
    (hτ : ∀ k, IsStoppingTime E.ground.filtration
      (fun ω ↦ (τ k ω : WithTop ℝ≥0))) (h : ℝ≥0) (r : ℕ)
    (hsep : ∀ k < r, ∀ ω, τ k ω + h ≤ τ (k + 1) ω)
    (hH : ∀ k < r, ∀ᵐ ω ∂E.ground.μ, τ k ω + h ≤ E.horizon)
    (A : Set Ω) (hA : MeasurableSet[(hτ 0).measurableSpace] A) :
    ∀ k ≤ r,
      MeasurableSet[(hτ k).measurableSpace]
        (A ∩ prefixEvent (fun j ↦ (E.ownExcursion (rows j) (b j) (τ j) h)ᶜ) k) ∧
      E.ground.μ.real
          (A ∩ prefixEvent (fun j ↦ (E.ownExcursion (rows j) (b j) (τ j) h)ᶜ) k) =
        E.ground.μ.real A * ∏ j ∈ Finset.range k,
          E.ground.μ.real (E.ownExcursion (rows j) (b j) (τ j) h)ᶜ := by
  have := E.ground.probability
  let bad := fun j ↦ E.ownExcursion (rows j) (b j) (τ j) h
  intro k
  induction k with
  | zero =>
    intro _
    simpa only [prefixEvent, inter_univ, Finset.range_zero, Finset.prod_empty, mul_one]
      using And.intro hA (rfl : E.ground.μ.real A = E.ground.μ.real A)
  | succ k ih =>
    intro hk
    have hkr : k < r := Nat.lt_of_succ_le hk
    obtain ⟨hknown, hprod⟩ := ih (Nat.le_of_succ_le hk)
    let P := A ∩ prefixEvent (fun j ↦ (bad j)ᶜ) k
    have hmono := (hτ k).measurableSpace_mono (hτ (k + 1)) (fun ω ↦
      WithTop.coe_le_coe.mpr ((show τ k ω ≤ τ k ω + h from le_add_right le_rfl).trans
        (hsep k hkr ω)))
    have hend := E.ownExcursion_adapted C (rows k) (b k) (hτ k) h (hH k hkr)
    have hnext := (isStoppingTime_add_const (hτ k) h).measurableSpace_mono
      (hτ (k + 1)) (fun ω ↦ by
        simpa only [← WithTop.coe_add] using WithTop.coe_le_coe.mpr (hsep k hkr ω))
    have hm : MeasurableSet (bad k) :=
      E.ownExcursion_measurable C (rows k) (b k) (hτ k) h (hH k hkr)
    have hi := E.ownExcursion_indep C (rows k) (b k) (hτ k) h (hH k hkr) hknown
    have hiReal : E.ground.μ.real (P ∩ bad k) =
        E.ground.μ.real P * E.ground.μ.real (bad k) := by
      simpa only [Measure.real, inter_comm, ENNReal.toReal_mul, mul_comm]
        using congrArg ENNReal.toReal hi.measure_inter_eq_mul
    have hsum := measureReal_inter_add_sdiff (μ := E.ground.μ) (s := P) hm
    have hc := probReal_add_probReal_compl (μ := E.ground.μ) hm
    have hmul : E.ground.μ.real (P ∩ (bad k)ᶜ) =
        E.ground.μ.real P * E.ground.μ.real (bad k)ᶜ := by
      rw [hiReal] at hsum
      change E.ground.μ.real (P \ bad k) = _
      nlinarith [congrArg (fun z : ℝ ↦ E.ground.μ.real P * z) hc]
    refine ⟨?_, ?_⟩
    · simpa only [prefixEvent, inter_assoc] using
        (hmono _ hknown).inter (hnext _ hend.compl)
    · change E.ground.μ.real (A ∩ (prefixEvent (fun j ↦ (bad j)ᶜ) k ∩ (bad k)ᶜ)) = _
      rw [← inter_assoc, hmul, hprod, Finset.prod_range_succ, mul_assoc]

/-- PG1.14e: given any event known at a block's stopping start, the conditional
failure ratio is at most the same selected-row excursion bill. A null entering
event gives ratio zero. Applying this to `ownExcursion_prefix` supplies precisely
the entering event and all earlier certificates, without an independence hold. -/
theorem ownExcursion_conditional (C : ConstantInstanceNoise E.mind)
    (rows : D → CoordinateIndex (Fin N) n T Λ) (b : D → ℝ) (hb : ∀ d, 0 < b d)
    {τ : Ω → ℝ≥0} (hτ : IsStoppingTime E.ground.filtration
      (fun ω ↦ (τ ω : WithTop ℝ≥0))) (h : ℝ≥0) (hh : 0 < h)
    (hH : ∀ᵐ ω ∂E.ground.μ, τ ω + h ≤ E.horizon)
    {A : Set Ω} (hA : MeasurableSet[hτ.measurableSpace] A) :
    E.ground.μ.real (A ∩ E.ownExcursion rows b τ h) / E.ground.μ.real A ≤
      ∑ d ∈ Finset.univ.filter (fun d ↦ C.matrix (rows d) ≠ 0),
        2 * Real.exp (-(b d ^ 2 / (2 * loadNormSq (C.matrix (rows d)) * h))) := by
  classical
  have := E.ground.probability
  have hi := E.ownExcursion_indep C rows b hτ h hH hA
  have he : E.ground.μ.real (A ∩ E.ownExcursion rows b τ h) =
      E.ground.μ.real A * E.ground.μ.real (E.ownExcursion rows b τ h) := by
    simpa only [Measure.real, inter_comm, ENNReal.toReal_mul, mul_comm]
      using congrArg ENNReal.toReal hi.measure_inter_eq_mul
  rw [he]
  by_cases hz : E.ground.μ.real A = 0
  · simp only [hz, zero_mul, div_zero]
    exact Finset.sum_nonneg fun _ _ ↦ mul_nonneg (by norm_num) (Real.exp_pos _).le
  · rw [mul_div_cancel_left₀ _ hz]
    exact E.ownExcursion_probability C rows b hb hτ h hh hH

end StateExperiment
end
end MindFormal
