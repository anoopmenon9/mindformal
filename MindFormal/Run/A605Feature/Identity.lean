import MindFormal.Run.A605Feature.EquationVariation
set_option linter.style.header false
set_option linter.unusedFintypeInType false
set_option backward.isDefEq.respectTransparency false

/-! BF1.3 on each finite native horizon. The original equation-window
coverage and actual continuous-state exits remove both stops on the entire
prefix. Only the stochastic integral keeps its defining local representation. -/
namespace MindFormal.A605Feature
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter GroupsWorld GivenCompleteHistory
open scoped NNReal BigOperators Topology
open ItoFiltration
open MathFin.ItoIntegralL2 (timeMeasure)

variable {Ω A J I : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Fintype I]
  [DecidableEq I] [Fintype J] {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : History (A := A) (N := N) (n := n) (V := V) (Λ := Λ) (hB := hB))
  (a b : A) (left : I → Fin (N a)) (right : I → Fin (N b))

def localBound (k : ℕ) {H : ℝ≥0} (hH : H ≤ k) (R : ℝ≥0) : ℝ :=
  (equation_local_distance E a b left right k hH R).choose

theorem localBound_spec (k : ℕ) {H : ℝ≥0} (hH : H ≤ k) (R : ℝ≥0) :
    ∀ i s ω, |stateFirst energy
      (stateLocalization (horizonDifference E a b left right k H) R s ω) i| ≤
        localBound E a b left right k hH R :=
  (equation_local_distance E a b left right k hH R).choose_spec.choose

def localMartingale (k : ℕ) {H : ℝ≥0} (hH : H ≤ k) (R : ℝ≥0) (ω : Ω) : ℝ :=
  finiteStochasticTerm hB H energy_smooth
    (stateLocalization_predictable (horizonDifference_adapted E a b left right k H)
      (horizonDifference_continuous E a b left right k H) R)
    (localBound_spec E a b left right k hH R)
    (fun i ↦ stateLocalizedRow H (horizonDifference E a b left right k H)
      (horizonDifference_adapted E a b left right k H)
      (horizonDifference_continuous E a b left right k H) R
      (horizonRows E a b left right k hH i)) ω

def localBracket (k : ℕ) {H : ℝ≥0} (hH : H ≤ k) (R : ℝ≥0) (ω : Ω) : ℝ :=
  ∑ i, rowCovPath
    (stateLocalizedRow H (horizonDifference E a b left right k H)
      (horizonDifference_adapted E a b left right k H)
      (horizonDifference_continuous E a b left right k H) R
      (horizonRows E a b left right k hH i))
    (stateLocalizedRow H (horizonDifference E a b left right k H)
      (horizonDifference_adapted E a b left right k H)
      (horizonDifference_continuous E a b left right k H) R
      (horizonRows E a b left right k hH i)) H ω

theorem local_identity (k : ℕ) {H : ℝ≥0} (hH : H ≤ k) (R : ℝ≥0) :
    let X := horizonDifference E a b left right k H
    let A' := horizonVariation E a b left right k H
    ∀ᵐ ω ∂μ, energy (stateLocalization X R H ω)-energy (stateLocalization X R 0 ω) =
      (∑ i, StieltjesParts.localIntegral H
        (fun s ↦ localizedFiniteVariation X R A' i s ω)
        (fun s ↦ 2*stateLocalization X R s ω i)) +
      localMartingale E a b left right k hH R ω + localBracket E a b left right k hH R ω :=
  (equation_local_distance E a b left right k hH R).choose_spec.choose_spec

def nativeDriftTerm (H : ℝ≥0) (ω : Ω) : ℝ :=
  ∑ i, ∫ s in Ioc 0 H,
    2*difference E a b left right s ω i * nativeWriterDifference E a b left right s ω i ∂timeMeasure

def nativeNormalTerm (H : ℝ≥0) (ω : Ω) : ℝ :=
  ∑ i, StieltjesParts.localIntegral H (fun s ↦ normalDifference E a b left right s ω i)
    (fun s ↦ 2*difference E a b left right s ω i)

private theorem bv_difference {f g : ℝ≥0 → ℝ} {H : ℝ≥0}
    (hf : BoundedVariationOn f (Icc 0 H)) (hg : BoundedVariationOn g (Icc 0 H)) :
    BoundedVariationOn (fun t ↦ f t-g t) (Icc 0 H) := by
  simpa only [sub_eq_add_neg, Function.comp_def, Pi.neg_apply, id_eq] using
    boundedVariationOn_add_real hf (LipschitzWith.id.neg.comp_boundedVariationOn hg)

omit [DecidableEq I] [Fintype J] in
theorem native_stieltjes_parts (k : ℕ) {H : ℝ≥0} (hH : H ≤ k) :
    ∀ᵐ ω ∂μ, H ≤ (E.equations.window k).time ω →
      (∑ i, StieltjesParts.localIntegral H (fun s ↦ nativeVariation E a b left right H i s ω)
        (fun s ↦ 2*difference E a b left right s ω i)) =
      nativeDriftTerm E a b left right H ω + nativeNormalTerm E a b left right H ω := by
  have hpa (i : I) := push_bv E k a (.inr (.inl (left i)))
  have hpb (i : I) := push_bv E k b (.inr (.inl (right i)))
  filter_upwards [window_dynamics E, ae_all_iff.mpr hpa, ae_all_iff.mpr hpb]
    with ω he hpa hpb hw
  unfold nativeDriftTerm nativeNormalTerm
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have ha := (ContinuousLinearMap.proj (.inr (.inl (left i))) :
    MindState (Fin (N a)) (n a) (V a) (Λ a) →L[ℝ] ℝ).integrable_comp (he k a H hw).1
  have hb := (ContinuousLinearMap.proj (.inr (.inl (right i))) :
    MindState (Fin (N b)) (n b) (V b) (Λ b) →L[ℝ] ℝ).integrable_comp (he k b H hw).1
  have hv : IntegrableOn (fun s ↦ nativeWriterDifference E a b left right s ω i)
      (Ioc 0 H) timeMeasure := ha.sub hb
  have hba : BoundedVariationOn
      (fun s ↦ E.observed.push a s ω (.inr (.inl (left i)))) (Icc 0 H) := by
    have hh := (hpa i).mono (Icc_subset_Icc_right hH)
    have heq : EqOn
        (fun s ↦ E.observed.push a (min s ((E.equations.window k).time ω)) ω (.inr (.inl (left i))))
        (fun s ↦ E.observed.push a s ω (.inr (.inl (left i)))) (Icc 0 H) :=
      fun s hs ↦ by dsimp only; rw [min_eq_left (hs.2.trans hw)]
    unfold BoundedVariationOn at hh ⊢
    rw [← eVariationOn.congr heq]
    exact hh
  have hbb : BoundedVariationOn
      (fun s ↦ E.observed.push b s ω (.inr (.inl (right i)))) (Icc 0 H) := by
    have hh := (hpb i).mono (Icc_subset_Icc_right hH)
    have heq : EqOn
        (fun s ↦ E.observed.push b (min s ((E.equations.window k).time ω)) ω
          (.inr (.inl (right i))))
        (fun s ↦ E.observed.push b s ω (.inr (.inl (right i)))) (Icc 0 H) :=
      fun s hs ↦ by dsimp only; rw [min_eq_left (hs.2.trans hw)]
    unfold BoundedVariationOn at hh ⊢
    rw [← eVariationOn.congr heq]
    exact hh
  have hnc : Continuous (fun s ↦ normalDifference E a b left right s ω i) :=
    ((continuous_apply _).comp (E.observed.push_continuous a ω)).sub
      ((continuous_apply _).comp (E.observed.push_continuous b ω))
  have hdc : Continuous (fun s ↦ 2*difference E a b left right s ω i) :=
    continuous_const.mul ((activity_continuous E.observed a ω (left i)).sub
      (activity_continuous E.observed b ω (right i)))
  change StieltjesParts.localIntegral H
    (fun s ↦ timePrimitive H (fun t ↦ nativeWriterDifference E a b left right t ω i) s +
      normalDifference E a b left right s ω i) _ = _
  have hnb : BoundedVariationOn (fun s ↦ normalDifference E a b left right s ω i)
      (Icc 0 H) := bv_difference hba hbb
  rw [stieltjes_add H _ (fun s ↦ normalDifference E a b left right s ω i) _
    (timePrimitive_boundedVariation H _ hv) hnb
    (timePrimitive_continuous H _ hv).continuousOn hnc.continuousOn
    hdc.continuousOn, localIntegral_timePrimitive H _ _ hv hdc.continuousOn]

/-- Each finite native horizon is reached; the displayed equality is on
the actual activities and full moving writers. The martingale is represented
locally using the original common-filtration rows, while its bracket is the
literal native loading difference and its push is the native Stieltjes term. -/
theorem native_distance (H : ℝ≥0) : ∀ᵐ ω ∂μ,
    ∃ k : ℕ, ∃ hH : H ≤ k, ∃ R : ℕ,
      H ≤ (E.equations.window k).time ω ∧
      ω ∈ stateInitialBall (horizonDifference E a b left right k H) R ∧
      (H : WithTop ℝ≥0) < exitTime (horizonDifference E a b left right k H) R ω ∧
      (∀ s ≤ H, stateLocalization (horizonDifference E a b left right k H) R s ω =
        difference E a b left right s ω) ∧
      (∀ i, EqOn (fun s ↦ localizedFiniteVariation
        (horizonDifference E a b left right k H) R
        (horizonVariation E a b left right k H) i s ω)
        (fun s ↦ nativeVariation E a b left right H i s ω) (Icc 0 H)) ∧
      energy (difference E a b left right H ω)-energy (difference E a b left right 0 ω) =
        nativeDriftTerm E a b left right H ω +
        localMartingale E a b left right k hH R ω + nativeBracket E a b left right H ω +
        nativeNormalTerm E a b left right H ω := by
  let K := {k : ℕ // H ≤ (k : ℝ≥0)}
  have hloc (k : K) (R : ℕ) := local_identity E a b left right k.val k.property R
  have hvar (k : K) := horizonVariation_native E a b left right k.val k.property
  have hparts (k : K) := native_stieltjes_parts E a b left right k.val k.property
  have hbr (k : K) (R : ℕ) := native_bracket E a b left right k.val k.property R
  filter_upwards [E.equations.coverage,
    ae_all_iff.mpr fun k ↦ ae_all_iff.mpr (hloc k),
    ae_all_iff.mpr hvar, ae_all_iff.mpr hparts,
    ae_all_iff.mpr fun k ↦ ae_all_iff.mpr (hbr k)] with ω hcover hl hv hp hb
  obtain ⟨k,hwin⟩ := hcover H
  let k' : K := ⟨k,hwin.trans ((E.equations.window k).time_le ω)⟩
  let X := horizonDifference E a b left right k H
  obtain ⟨R,hR⟩ := (eventually_lt_exitTime
    (horizonDifference_continuous E a b left right k H ω) H).exists
  have hball : ω ∈ stateInitialBall X R :=
    (norm_lt_of_lt_exitTime (horizonDifference_continuous E a b left right k H ω)
      ((WithTop.coe_le_coe.mpr (bot_le : (0 : ℝ≥0) ≤ H)).trans_lt hR)).le
  have hstop (s : ℝ≥0) (hs : s ≤ H) : (s : WithTop ℝ≥0) ≤ exitTime X R ω :=
    (WithTop.coe_le_coe.mpr hs).trans hR.le
  have hstate (s : ℝ≥0) (hs : s ≤ H) : stateLocalization X R s ω =
      difference E a b left right s ω := by
    rw [stateLocalization, indicator_of_mem hball, stoppedProcess_eq_of_le (hstop s hs)]
    change difference E a b left right (min (min s H) ((E.equations.window k).time ω)) ω = _
    rw [min_eq_left hs, min_eq_left (hs.trans hwin)]
  have hvariation (i : I) : EqOn
      (fun s ↦ localizedFiniteVariation X R (horizonVariation E a b left right k H) i s ω)
      (fun s ↦ nativeVariation E a b left right H i s ω) (Icc 0 H) := by
    intro s hs
    dsimp only
    rw [localizedFiniteVariation, indicator_of_mem hball,
      stoppedProcess_eq_of_le (hstop s hs.2)]
    exact hv k' hwin i hs
  have hst : (∑ i, StieltjesParts.localIntegral H
      (fun s ↦ localizedFiniteVariation X R (horizonVariation E a b left right k H) i s ω)
      (fun s ↦ 2*stateLocalization X R s ω i)) =
      ∑ i, StieltjesParts.localIntegral H (fun s ↦ nativeVariation E a b left right H i s ω)
        (fun s ↦ 2*difference E a b left right s ω i) := by
    apply Finset.sum_congr rfl
    intro i _
    rw [StieltjesParts.localIntegral_congr H _ (hvariation i)]
    exact StieltjesParts.localIntegral_congr_right H _ (fun s hs ↦ by rw [hstate s hs.2])
  have he := hl k' R
  change energy (stateLocalization X R H ω)-energy (stateLocalization X R 0 ω) = _ at he
  rw [hstate H le_rfl, hstate 0 bot_le, hst, hp k' hwin] at he
  have hbracket : localBracket E a b left right k k'.property R ω =
      nativeBracket E a b left right H ω := hb k' R hwin hball hR
  rw [hbracket] at he
  refine ⟨k,k'.property,R,hwin,hball,hR,hstate,hvariation,?_⟩
  exact he.trans (by ring)

omit [DecidableEq I] [Fintype J] in
theorem native_drift_targets
    (hν : (E.observed.member a).activity.ν = (E.observed.member b).activity.ν)
    (H : ℝ≥0) (ω : Ω) : nativeDriftTerm E a b left right H ω =
      ∑ i, ∫ s in Ioc 0 H, 2*(E.observed.member a).activity.ν * difference E a b left right s ω i *
        (target E.observed a s ω (left i)-target E.observed b s ω (right i)-
          difference E a b left right s ω i) ∂timeMeasure := by
  apply Finset.sum_congr rfl
  intro i _
  apply integral_congr_ae
  filter_upwards [] with s
  change 2*difference E a b left right s ω i *
    (writer E a ω s (.inr (.inl (left i))) - writer E b ω s (.inr (.inl (right i)))) = _
  have hw : writer E a ω s (.inr (.inl (left i))) -
      writer E b ω s (.inr (.inl (right i))) =
      (E.observed.member a).activity.ν *
        (target E.observed a s ω (left i)-target E.observed b s ω (right i)-
          difference E a b left right s ω i) :=
    difference_writer E a b left right hν s ω i
  rw [hw]
  ring

end
end MindFormal.A605Feature
