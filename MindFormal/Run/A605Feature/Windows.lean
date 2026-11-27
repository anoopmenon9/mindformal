import MindFormal.Run.GivenCompleteHistory.Native
import MindFormal.Run.GivenCompleteHistory.Read
import MindFormal.Tools.GroupsWorld.LocalizedIto
import MindFormal.Tools.GroupsWorld.ContinuousPatch
import MindFormal.Tools.GroupsWorld.TimeVariation
import MindFormal.Tools.GroupsWorld.RowCutMaximal
set_option linter.style.header false

/-! The actual activity pair on each original native equation window.
Only a null-set patch of the drift is used to invoke localized Itô. It
changes neither original innovation, native path, writer, push or record. -/
namespace MindFormal.A605Feature
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter GroupsWorld GivenCompleteHistory
open scoped NNReal BigOperators Topology
open ItoFiltration
open MathFin.ItoIntegralL2 (timeMeasure)

variable {Ω A J I : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Fintype I]
  [Fintype J] {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : History (A := A) (N := N) (n := n) (V := V) (Λ := Λ) (hB := hB))
  (a b : A) (left : I → Fin (N a)) (right : I → Fin (N b))

private def act {M : ℕ} {m : ℕ} {S L : Type*} (i : Fin M) :
    CoordinateIndex (Fin M) m S L := .inr (.inl i)

def difference (t : ℝ≥0) (ω : Ω) (i : I) : ℝ :=
  activity E.observed a t ω (left i) - activity E.observed b t ω (right i)

def windowDifference (k : ℕ) (t : ℝ≥0) (ω : Ω) (i : I) : ℝ :=
  difference E a b left right (min t ((E.equations.window k).time ω)) ω i

def differenceRow (k : ℕ) (i : I) : OriginalRow ℱ μ k J :=
  (E.equations.window k).rows a (act (left i)) -
    (E.equations.window k).rows b (act (right i))

def windowDrift (k : ℕ) (i : I) (t : ℝ≥0) (ω : Ω) : ℝ :=
  driftPath (fun z ↦ (E.equations.window k).drift a z (act (left i)) -
    (E.equations.window k).drift b z (act (right i))) k t ω

def windowPush (k : ℕ) (i : I) (t : ℝ≥0) (ω : Ω) : ℝ :=
  E.observed.push a (min t ((E.equations.window k).time ω)) ω (act (left i)) -
    E.observed.push b (min t ((E.equations.window k).time ω)) ω (act (right i))

def windowVariation (k : ℕ) (i : I) (t : ℝ≥0) (ω : Ω) : ℝ :=
  continuousPatch (windowDrift E a b left right k i) t ω +
    windowPush E a b left right k i t ω

omit [Fintype I] [Fintype J] in
private theorem drift_predictable (k : ℕ) (i : I) :
    StronglyMeasurable[ℱ.predictable] (fun z ↦
      (E.equations.window k).drift a z (act (left i)) -
        (E.equations.window k).drift b z (act (right i))) :=
  ((continuous_apply _).comp_stronglyMeasurable
    ((E.equations.window k).drift_predictable a)).sub
    ((continuous_apply _).comp_stronglyMeasurable
      ((E.equations.window k).drift_predictable b))

omit [Fintype I] [Fintype J] in
private theorem drift_integrable (k : ℕ) (i : I) : ∀ᵐ ω ∂μ,
    IntegrableOn (fun s ↦ (E.equations.window k).drift a (s,ω) (act (left i)) -
      (E.equations.window k).drift b (s,ω) (act (right i))) (Ioc 0 k) timeMeasure := by
  filter_upwards [ae_integrableOn_section
    (((E.equations.window k).drift_square a).integrable one_le_two),
    ae_integrableOn_section (((E.equations.window k).drift_square b).integrable one_le_two)]
    with ω ha hb
  exact ((ContinuousLinearMap.proj _ : _ →L[ℝ] ℝ).integrable_comp ha).sub
    ((ContinuousLinearMap.proj _ : _ →L[ℝ] ℝ).integrable_comp hb)

omit [Fintype I] [Fintype J] in
theorem windowDrift_continuous (k : ℕ) (i : I) :
    ∀ᵐ ω ∂μ, Continuous (fun t ↦ windowDrift E a b left right k i t ω) := by
  filter_upwards [drift_integrable E a b left right k i] with ω hω
  exact continuous_driftPath k hω

omit [Fintype I] [Fintype J] in
theorem windowDifference_continuous (k : ℕ) (ω : Ω) :
    Continuous (fun t ↦ windowDifference E a b left right k t ω) := by
  apply continuous_pi
  intro i
  exact ((activity_continuous E.observed a ω (left i)).sub
    (activity_continuous E.observed b ω (right i))).comp
      (continuous_id.min continuous_const)

omit [Fintype I] [Fintype J] in
theorem windowDifference_adapted [Finite I] (k : ℕ) :
    StronglyAdapted ℱ (windowDifference E a b left right k) := by
  intro t
  have hm (i : I) : Measurable[ℱ t] (fun ω ↦ windowDifference E a b left right k t ω i) := by
    have hs := ((activity_adapted E.observed a (left i)).sub
      (activity_adapted E.observed b (right i))).stoppedProcess
      (fun ω ↦ (activity_continuous E.observed a ω (left i)).sub
        (activity_continuous E.observed b ω (right i))) (E.equations.window k).stopping t
    convert hs.measurable using 1
    funext ω
    change _ = difference E a b left right
      (min (t : WithTop ℝ≥0) ((E.equations.window k).time ω)).untopA ω i
    rw [← WithTop.coe_min]
    rfl
  let : MeasurableSpace Ω := ℱ t
  exact (Measurable.of_eval hm).stronglyMeasurable

omit [Fintype I] [Fintype J] in
private theorem windowPush_continuous (k : ℕ) (i : I) (ω : Ω) :
    Continuous (fun t ↦ windowPush E a b left right k i t ω) :=
  (((continuous_apply _).comp (E.observed.push_continuous a ω)).sub
    ((continuous_apply _).comp (E.observed.push_continuous b ω))).comp
      (continuous_id.min continuous_const)

omit [Fintype I] [Fintype J] in
private theorem windowPush_adapted (k : ℕ) (i : I) :
    StronglyAdapted ℱ (windowPush E a b left right k i) := by
  have ha : StronglyAdapted ℱ (fun t ω ↦ E.observed.push a t ω (act (left i)) -
      E.observed.push b t ω (act (right i))) := fun t ↦
    ((continuous_apply _).comp_stronglyMeasurable (E.observed.push_adapted a t)).sub
      ((continuous_apply _).comp_stronglyMeasurable (E.observed.push_adapted b t))
  have hh := ha.stoppedProcess (fun ω ↦
    ((continuous_apply _).comp (E.observed.push_continuous a ω)).sub
      ((continuous_apply _).comp (E.observed.push_continuous b ω)))
        (E.equations.window k).stopping
  intro t
  convert hh t using 1
  funext ω
  change _ = E.observed.push a
    (min (t : WithTop ℝ≥0) ((E.equations.window k).time ω)).untopA ω (act (left i)) -
      E.observed.push b
        (min (t : WithTop ℝ≥0) ((E.equations.window k).time ω)).untopA ω (act (right i))
  rw [← WithTop.coe_min]
  rfl

omit [Fintype I] [Fintype J] in
theorem windowVariation_continuous (k : ℕ) (i : I) (ω : Ω) :
    Continuous (fun t ↦ windowVariation E a b left right k i t ω) :=
  (continuousPatch_continuous _ ω).add (windowPush_continuous E a b left right k i ω)

omit [Fintype I] [Fintype J] in
theorem windowVariation_adapted
    (hnull : ∀ s : Set Ω, μ s=0 → MeasurableSet[ℱ 0] s) (k : ℕ) (i : I) :
    StronglyAdapted ℱ (windowVariation E a b left right k i) :=
  (continuousPatch_adapted hnull (stronglyAdapted_driftPath
    (drift_predictable E a b left right k i) k)
      (windowDrift_continuous E a b left right k i)).add
        (windowPush_adapted E a b left right k i)

omit [Fintype I] [Fintype J] in
/-- Both original innovations remain on the declared joint filtration.
The drift patch is indistinguishable from the full moving native writer. -/
theorem window_decomposition [Finite I] (k : ℕ) : ∀ᵐ ω ∂μ, ∀ t i,
    windowDifference E a b left right k t ω i =
      difference E a b left right 0 ω i + windowVariation E a b left right k i t ω +
        rowCont hB k (differenceRow E a b left right k i) t ω := by
  have hi (c : A) := ae_integrableOn_section
    (((E.equations.window k).drift_square c).integrable one_le_two)
  filter_upwards [(E.equations.window k).equation, hi a, hi b,
    ae_all_iff.mpr (fun i ↦ continuousPatch_ae
      (windowDrift_continuous E a b left right k i)),
    ae_all_iff.mpr (fun i ↦ rowCont_sub hB k
      ((E.equations.window k).rows a (act (left i)))
      ((E.equations.window k).rows b (act (right i))))]
    with ω he ha hb hpatch hrow t i
  let w := E.equations.window k
  have hmin : min (min t (k : ℝ≥0)) (w.time ω) = min t (w.time ω) := by
    rw [min_assoc, min_eq_right (w.time_le ω)]
  have heA := congrFun (he a (min t k) (min_le_right _ _)) (act (left i))
  have heB := congrFun (he b (min t k) (min_le_right _ _)) (act (right i))
  rw [hmin] at heA heB
  have hD (c : A) (j : CoordinateIndex (Fin (N c)) (n c) (V c) (Λ c))
      (hc : IntegrableOn (fun s ↦ w.drift c (s,ω)) (Ioc 0 k) timeMeasure) :
      driftPath (w.drift c) k (min t k) ω j =
        ∫ s in Ioc 0 (min t k), w.drift c (s,ω) j ∂timeMeasure := by
    simp only [driftPath, min_assoc, min_self]
    exact ((ContinuousLinearMap.proj j : _ →L[ℝ] ℝ).integral_comp_comm
      (hc.mono_set (Ioc_subset_Ioc_right (min_le_right t k)))).symm
  have hscalarA := (ContinuousLinearMap.proj (act (left i)) : _ →L[ℝ] ℝ).integrable_comp
    (ha.mono_set (Ioc_subset_Ioc_right (min_le_right t k)))
  have hscalarB := (ContinuousLinearMap.proj (act (right i)) : _ →L[ℝ] ℝ).integrable_comp
    (hb.mono_set (Ioc_subset_Ioc_right (min_le_right t k)))
  simp only [Pi.add_apply] at heA heB
  rw [hD a _ ha] at heA
  rw [hD b _ hb] at heB
  simp only [rowCont_min] at heA heB
  change Integrable (fun s ↦ (E.equations.window k).drift a (s,ω) (act (left i)))
    (timeMeasure.restrict (Ioc 0 (min t k))) at hscalarA
  change Integrable (fun s ↦ (E.equations.window k).drift b (s,ω) (act (right i)))
    (timeMeasure.restrict (Ioc 0 (min t k))) at hscalarB
  rw [windowDifference, difference, windowVariation, hpatch i t, windowDrift,
    driftPath, integral_sub hscalarA hscalarB, windowPush, differenceRow, ← hrow i t]
  change _ = _
  dsimp only [difference, activity, mindActivity, act]
  dsimp only [w, act] at heA heB
  rw [heA, heB]
  ring

private theorem bv_sub {f g : ℝ≥0 → ℝ} {T : ℝ≥0}
    (hf : BoundedVariationOn f (Icc 0 T)) (hg : BoundedVariationOn g (Icc 0 T)) :
    BoundedVariationOn (fun t ↦ f t-g t) (Icc 0 T) := by
  simpa only [sub_eq_add_neg, Function.comp_def, Pi.neg_apply, id_eq] using
    boundedVariationOn_add_real hf (LipschitzWith.id.neg.comp_boundedVariationOn hg)

private theorem monotone_bv {f : ℝ≥0 → ℝ} (hc : Continuous f) (hm : Monotone f)
    (T : ℝ≥0) : BoundedVariationOn f (Icc 0 T) := by
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hc.continuousOn
  exact (hm.monotoneOn _).boundedVariationOn
    (fun t ht ↦ by simpa only [Real.norm_eq_abs] using hC t ht)

omit [Fintype J] in
/-- Native normal pushes are continuous finite variation. This proof
uses their two monotone parts, including possible singular increments. -/
theorem push_bv (k : ℕ) (c : A)
    (j : CoordinateIndex (Fin (N c)) (n c) (V c) (Λ c)) : ∀ᵐ ω ∂μ,
    BoundedVariationOn (fun t ↦ E.observed.push c
      (min t ((E.equations.window k).time ω)) ω j) (Icc 0 (k : ℝ≥0)) := by
  filter_upwards [E.normal.net, E.normal.lower_monotone, E.normal.upper_monotone]
    with ω hn hl hu
  have hL := monotone_bv
    (f := fun t ↦ E.normal.lower c (min t ((E.equations.window k).time ω)) ω j)
    (((continuous_apply j).comp (E.normal.lower_continuous c ω)).comp
      (continuous_id.min continuous_const))
    ((hl c j).comp (monotone_id.min monotone_const)) (k : ℝ≥0)
  have hU := monotone_bv
    (f := fun t ↦ E.normal.upper c (min t ((E.equations.window k).time ω)) ω j)
    (((continuous_apply j).comp (E.normal.upper_continuous c ω)).comp
      (continuous_id.min continuous_const))
    ((hu c j).comp (monotone_id.min monotone_const)) (k : ℝ≥0)
  have hh := bv_sub hL hU
  have he : (fun t ↦ E.observed.push c (min t ((E.equations.window k).time ω)) ω j) =
      fun t ↦ E.normal.lower c (min t ((E.equations.window k).time ω)) ω j -
        E.normal.upper c (min t ((E.equations.window k).time ω)) ω j :=
    funext fun t ↦ congrFun (hn c _) j
  rw [he]
  exact hh

omit [Fintype I] [Fintype J] in
theorem windowVariation_bv (k : ℕ) (i : I) : ∀ᵐ ω ∂μ,
    BoundedVariationOn (fun t ↦ windowVariation E a b left right k i t ω)
      (Icc 0 (k : ℝ≥0)) := by
  filter_upwards [drift_integrable E a b left right k i,
    continuousPatch_ae (windowDrift_continuous E a b left right k i),
    push_bv E k a (act (left i)), push_bv E k b (act (right i))]
    with ω hi hp ha hb
  have hd := timePrimitive_boundedVariation k _ hi
  have he : (fun t ↦ windowVariation E a b left right k i t ω) =
      fun t ↦ timePrimitive k (fun s ↦
        (E.equations.window k).drift a (s,ω) (act (left i)) -
        (E.equations.window k).drift b (s,ω) (act (right i))) t +
          windowPush E a b left right k i t ω := by
    funext t
    rw [windowVariation, hp t]
    rfl
  rw [he]
  exact boundedVariationOn_add_real hd (bv_sub ha hb)

omit [Fintype I] [Fintype J] in
/-- The native activity writer uses the entire moving normalized target.
Only equality of the two printed activity rates is needed to factor ν. -/
theorem difference_writer (hν : (E.observed.member a).activity.ν =
    (E.observed.member b).activity.ν) (t : ℝ≥0) (ω : Ω) (i : I) :
    writer E a ω t (act (left i)) - writer E b ω t (act (right i)) =
      (E.observed.member a).activity.ν *
        (target E.observed a t ω (left i) - target E.observed b t ω (right i) -
          difference E a b left right t ω i) := by
  change (E.observed.member a).activity.ν *
    (target E.observed a t ω (left i) - activity E.observed a t ω (left i)) -
      (E.observed.member b).activity.ν *
        (target E.observed b t ω (right i) - activity E.observed b t ω (right i)) = _
  rw [← hν]
  dsimp only [difference]
  ring

end
end MindFormal.A605Feature
