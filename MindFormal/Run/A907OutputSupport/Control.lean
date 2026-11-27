import MindFormal.Run.A907OutputSupport.Coordinates
import MindFormal.Run.A897NativeProbability.StoppedValueControl
import MindFormal.Tools.A907OutputSupport.ConditionedBrownian
import MindFormal.Tools.A907OutputSupport.GatedTilt
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.unusedFintypeInType false
set_option linter.unusedSectionVars false

/-! A value control that reads no relation coordinate, on the value drivers
alone. Value drift reads input, activity, traces and values, never relations
or focus, so the control's box needs no bound on the learned relations. Under
the bounded tilt on any filtration where the value drivers are Brownian, the
actual native value is its start, the requested integrated velocity and the
loading of the tilted driver, up to the stop. -/

namespace MindFormal.A907OutputSupport
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld Filter ItoFiltration
open CountableScopeRepair CountableScopeRepair.CompleteProjection A672Repairs A699Shared
open A897NativeProbability A617Settling DeterministicBrownianShift.Joint
open MathFin.ItoIntegralL2 (timeMeasure)
open scoped NNReal BigOperators Matrix

/-- Every relation coordinate set to zero. -/
def zeroLinks {C T Λ : Type*} {n : ℕ} (s : MindState C n T Λ) : MindState C n T Λ :=
  Sum.elim (fun _ ↦ 0) (fun c ↦ s (Sum.inr c))

theorem zeroLinks_continuous {C T Λ : Type*} {n : ℕ} :
    Continuous (zeroLinks : MindState C n T Λ → MindState C n T Λ) := by
  apply continuous_pi
  intro k
  rcases k with ij | c
  · exact continuous_const
  · exact continuous_apply (Sum.inr c)

theorem valueDrift_zeroLinks {C T Λ : Type*} {n : ℕ} [Fintype C] [Fintype Λ]
    (d : MindDriftData C n T Λ) (u q : C → ℝ) (s : MindState C n T Λ) :
    A897NativeProbability.valueDrift d u q (zeroLinks s) =
      A897NativeProbability.valueDrift d u q s := rfl

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Fintype J]
  {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}

omit [Fintype J] [IsProbabilityMeasure μ] in
/-- Sources indexed by a subset of the original family form a Brownian family. -/
theorem brownian_sub (hB : BrownianFiltration μ ℱ B) (S : Finset J) :
    BrownianFiltration μ ℱ (fun j : S ↦ B j) := by
  refine ⟨fun j ↦ hB.brownian j, fun j ↦ hB.adapted j,
    hB.joint_independent.precomp Subtype.val_injective, fun s ↦ ?_⟩
  apply indep_of_indep_of_le_right (hB.future_independent s)
  apply Measurable.comap_le
  have hm : Measurable[MeasurableSpace.comap
      (fun z ↦ fun p : J × ℝ≥0 ↦ B p.1 (s + p.2) z - B p.1 s z) inferInstance]
      (fun z ↦ fun p : J × ℝ≥0 ↦ B p.1 (s + p.2) z - B p.1 s z) :=
    Measurable.of_comap_le le_rfl
  let : MeasurableSpace Ω := MeasurableSpace.comap
    (fun z ↦ fun p : J × ℝ≥0 ↦ B p.1 (s + p.2) z - B p.1 s z) inferInstance
  exact Measurable.of_eval fun p : S × ℝ≥0 ↦ (measurable_pi_apply ((p.1 : J), p.2)).comp hm

theorem progressive_mono {F : Type*} [NormedAddCommGroup F] {u : ℝ≥0 → Ω → F}
    {𝒢 : Filtration ℝ≥0 mΩ} (hu : Progressive ℱ u) (hle : ℱ ≤ 𝒢) : Progressive 𝒢 u :=
  fun t ↦ (hu t).mono (sup_le_sup le_rfl (MeasurableSpace.comap_mono (hle t)))

/-- The value loading restricted to the value-driver columns. -/
def valueColumns {Z : Type*} (σv : Matrix Z J ℝ) (Jv : Finset J) : Matrix Z Jv ℝ :=
  fun i j ↦ σv i j

variable (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB) (a : A)
  {Jv : Finset J}

/-- The relation-free bounded value control. -/
def linkFreeControl (σvJ : Matrix (ValueIndex (Fin (N a)) (n a) (V a)) Jv ℝ) (R : ℝ≥0)
    (vel : ℝ≥0 → Ω → ValueIndex (Fin (N a)) (n a) (V a) → ℝ) (t : ℝ≥0) (ω : Ω) : Jv → ℝ :=
  boundedValueControl (E.observed.member a).drift σvJ R (vel t ω) (E.observed.input t ω a)
    (E.observed.rawMode t ω a) (zeroLinks (E.observed.path a t ω))

/-- The control switched off after a stopping time. -/
def stoppedControl (σvJ : Matrix (ValueIndex (Fin (N a)) (n a) (V a)) Jv ℝ) (R : ℝ≥0)
    (vel : ℝ≥0 → Ω → ValueIndex (Fin (N a)) (n a) (V a) → ℝ) (σ : Ω → WithTop ℝ≥0)
    (t : ℝ≥0) (ω : Ω) : Jv → ℝ :=
  if (t : WithTop ℝ≥0) ≤ σ ω then linkFreeControl E a σvJ R vel t ω else 0

omit [Fintype J] in
theorem linkFreeControl_progressive
    (σvJ : Matrix (ValueIndex (Fin (N a)) (n a) (V a)) Jv ℝ) (R : ℝ≥0)
    {vel : ℝ≥0 → Ω → ValueIndex (Fin (N a)) (n a) (V a) → ℝ} (hv : Progressive ℱ vel) :
    Progressive ℱ (linkFreeControl E a σvJ R vel) := by
  have hd := (E.admitted a).physical_regular
  have hu := progressive_group_apply E.observed.input_progressive a
  have hq := progressive_group_apply E.observed.rawMode_progressive a
  have hs := (E.observed.adapted a).isStronglyProgressive_of_continuous (E.observed.continuous a)
  intro T
  exact (boundedValueControl_continuous (E.observed.member a).drift hd σvJ R).comp_stronglyMeasurable
    ((hv T).prodMk ((hu T).prodMk ((hq T).prodMk
      (zeroLinks_continuous.comp_stronglyMeasurable (hs T)))))

omit [Fintype J] in
theorem stoppedControl_progressive
    (σvJ : Matrix (ValueIndex (Fin (N a)) (n a) (V a)) Jv ℝ) (R : ℝ≥0)
    {vel : ℝ≥0 → Ω → ValueIndex (Fin (N a)) (n a) (V a) → ℝ} (hv : Progressive ℱ vel)
    {σ : Ω → WithTop ℝ≥0} (hσ : IsStoppingTime ℱ σ) :
    Progressive ℱ (stoppedControl E a σvJ R vel σ) :=
  A773ChangeOfMeasure.progressive_stopped hσ (linkFreeControl_progressive E a σvJ R hv)

omit [Fintype J] in
theorem stoppedControl_bound
    (σvJ : Matrix (ValueIndex (Fin (N a)) (n a) (V a)) Jv ℝ) (R : ℝ≥0)
    (vel : ℝ≥0 → Ω → ValueIndex (Fin (N a)) (n a) (V a) → ℝ) (σ : Ω → WithTop ℝ≥0) :
    ∃ U : ℝ≥0, ∀ t ω, ‖stoppedControl E a σvJ R vel σ t ω‖ ≤ U := by
  obtain ⟨U, hU⟩ := boundedValueControl_bound (E.observed.member a).drift
    (E.admitted a).physical_regular σvJ R
  refine ⟨U, fun t ω ↦ ?_⟩
  unfold stoppedControl
  split_ifs
  · exact hU _ _ _ _
  · simp

omit [Fintype J] in
/-- Where velocity, input and the relation-free state lie in the box, the
control cancels the actual value drift exactly. -/
theorem linkFreeControl_cancels
    (σvJ : Matrix (ValueIndex (Fin (N a)) (n a) (V a)) Jv ℝ) (hσvJ : (σvJ * σvJ.transpose).PosDef)
    (R : ℝ≥0) (hR : 1 ≤ R) (vel : ℝ≥0 → Ω → ValueIndex (Fin (N a)) (n a) (V a) → ℝ) :
    ∀ᵐ ω ∂μ, ∀ t, ‖vel t ω‖ ≤ R → ‖E.observed.input t ω a‖ ≤ R →
      ‖zeroLinks (E.observed.path a t ω)‖ ≤ R →
      A897NativeProbability.valueDrift (E.observed.member a).drift (E.observed.input t ω a)
        (E.observed.rawMode t ω a) (E.observed.path a t ω) +
        σvJ *ᵥ linkFreeControl E a σvJ R vel t ω = vel t ω := by
  filter_upwards [E.observed.physical] with ω hω t hv hu hs
  have hq := binary_mode_norm (E.observed.rawMode_binary t ω a)
  rw [← valueDrift_zeroLinks]
  exact boundedValueControl_cancels (E.observed.member a).drift σvJ hσvJ R _ _ _ _
    hv hu (hq.trans (by exact_mod_cast hR)) hs (E.observed.input_nonnegative t ω a)
    (E.observed.rawMode_binary t ω a) (fun i l ↦ (hω a t).2 i l)

omit [Fintype J] [IsProbabilityMeasure μ] in
private theorem bounded_section_integrable' {K : Type*} [Fintype K] {𝒢 : Filtration ℝ≥0 mΩ}
    {u : ℝ≥0 → Ω → K → ℝ} (hu : Progressive 𝒢 u) (U : ℝ≥0)
    (hU : ∀ t ω, ‖u t ω‖ ≤ U) (H : ℝ≥0) (ω : Ω) (i : K) :
    IntegrableOn (fun s ↦ u s ω i) (Ioc 0 H) timeMeasure := by
  apply Measure.integrableOn_of_bounded (M := (U : ℝ))
  · rw [MathFin.ItoIntegralL2.timeMeasure_Ioc]
    exact ENNReal.ofReal_ne_top
  · exact ((measurable_pi_apply i).comp
      (measurable_progressive_path hu ω)).aestronglyMeasurable
  · exact .of_forall fun t ↦ (norm_le_pi_norm (u t ω) i).trans (hU t ω)

/-- **Value tracking under the concrete tilt.** On any filtration where the
value drivers are Brownian under `μ'`, up to the stop and while velocity, input
and the relation-free state stay in the box, the actual value is its start,
the integrated velocity and the value loading of the tilted drivers. -/
theorem link_free_tracking (floor : A674GeneralNoise.FloorOnly E)
    (σv : Matrix (ValueIndex (Fin (N a)) (n a) (V a)) J ℝ)
    (hσv : ∀ z i j, (E.observed.member a).amplitude z (.inr (.inr (.inl i))) j = σv i j)
    (hσvJ : ∀ i j, j ∉ Jv → σv i j = 0)
    (hpos : (valueColumns σv Jv * (valueColumns σv Jv).transpose).PosDef)
    {𝒢 : Filtration ℝ≥0 mΩ} {μ' : Measure Ω} [IsProbabilityMeasure μ'] (hμ' : μ' ≪ μ)
    (hBv : BrownianFiltration μ' 𝒢 (fun j : Jv ↦ B j))
    (vel : ℝ≥0 → Ω → ValueIndex (Fin (N a)) (n a) (V a) → ℝ) (R : ℝ≥0) (hR : 1 ≤ R)
    (σ : Ω → WithTop ℝ≥0) {U : ℝ≥0}
    (hu : Progressive 𝒢 (stoppedControl E a (valueColumns σv Jv) R vel σ))
    (hU : ∀ t ω, ‖stoppedControl E a (valueColumns σv Jv) R vel σ t ω‖ ≤ U)
    (H : ℝ≥0) :
    ∀ᵐ ω ∂μ', ∀ t : Icc (0 : ℝ≥0) H, (t : WithTop ℝ≥0) ≤ σ ω →
      (∀ᵐ s ∂timeMeasure, s ∈ Ioc 0 (t : ℝ≥0) → ‖vel s ω‖ ≤ R ∧
        ‖E.observed.input s ω a‖ ≤ R ∧ ‖zeroLinks (E.observed.path a s ω)‖ ≤ R) →
      ∀ i : ValueIndex (Fin (N a)) (n a) (V a),
        E.observed.path a t ω (.inr (.inr (.inl i))) =
          E.observed.path a 0 ω (.inr (.inr (.inl i))) +
            (∫ s in Ioc 0 (t : ℝ≥0), vel s ω i ∂timeMeasure) +
            ∑ j : Jv, σv i j * boundedCorrectedPaths hBv H
              (progressiveLp (μ := μ') hu U hU H) U U.coe_nonneg ω j t := by
  set σvJ := valueColumns σv Jv
  set u := stoppedControl E a σvJ R vel σ
  set f := progressiveLp (μ := μ') hu U hU H
  have hf := progressiveLp_bound (μ := μ') hu U hU H
  have hW : ∀ᵐ ω ∂μ', ∀ (j : Jv) (t : Icc (0 : ℝ≥0) H),
      boundedCorrectedPaths hBv H f U U.coe_nonneg ω j t =
        B j t ω - ∫ s in Ioc 0 (t : ℝ≥0), u s ω j ∂timeMeasure := by
    filter_upwards [boundedCorrectedSource_version hBv H f U hf,
      progressiveLp_drift (μ := μ') hu U hU H] with ω hw hd j t
    change boundedCorrectedSource hBv H f U j t ω = _
    rw [hw, correctedBrownian, hd j t, min_eq_left t.property.2]
  have hzero : ∀ᵐ ω ∂μ, ∀ j, B j 0 ω = 0 :=
    ae_all_iff.mpr fun j ↦ (hB.brownian j).eval_zero_ae_eq_zero
  filter_upwards [hW, hμ'.ae_le (constant_value_equation E floor a σv hσv H),
    hμ'.ae_le (linkFreeControl_cancels E a σvJ hpos R hR vel), hμ'.ae_le hzero,
    hμ'.ae_le (writer_integrable E H)] with ω hw heq hc hz hi t ht hbox i
  have hsec (j : Jv) : IntegrableOn (fun s ↦ linkFreeControl E a σvJ R vel s ω j)
      (Ioc 0 (t : ℝ≥0)) timeMeasure := by
    have h := (bounded_section_integrable' hu U hU H ω j).mono_set
      (Ioc_subset_Ioc_right t.2.2)
    refine h.congr_fun (fun s hs ↦ ?_) measurableSet_Ioc
    change (if ((s : ℝ≥0) : WithTop ℝ≥0) ≤ σ ω then linkFreeControl E a σvJ R vel s ω
      else 0) j = _
    rw [ite_eq_left_iff.mpr fun h ↦ absurd ((WithTop.coe_le_coe.mpr hs.2).trans ht) h]
  have hdint : IntegrableOn (fun s ↦ A897NativeProbability.valueDrift
      (E.observed.member a).drift (E.observed.input s ω a) (E.observed.rawMode s ω a)
      (E.observed.path a s ω) i) (Ioc 0 (t : ℝ≥0)) timeMeasure :=
    (hi a (.inr (.inr (.inl i)))).mono_set (Ioc_subset_Ioc_right t.2.2)
  have hsum : IntegrableOn (fun s ↦ ∑ j, σvJ i j *
      linkFreeControl E a σvJ R vel s ω j) (Ioc 0 (t : ℝ≥0)) timeMeasure :=
    integrable_finsetSum Finset.univ fun j _ ↦ (hsec j).const_mul _
  have hvint : (∫ s in Ioc 0 (t : ℝ≥0), vel s ω i ∂timeMeasure) =
      (∫ s in Ioc 0 (t : ℝ≥0), A897NativeProbability.valueDrift (E.observed.member a).drift
        (E.observed.input s ω a) (E.observed.rawMode s ω a) (E.observed.path a s ω) i
          ∂timeMeasure) +
        ∑ j, σvJ i j * (∫ s in Ioc 0 (t : ℝ≥0),
          linkFreeControl E a σvJ R vel s ω j ∂timeMeasure) := by
    calc
      _ = ∫ s in Ioc 0 (t : ℝ≥0), A897NativeProbability.valueDrift (E.observed.member a).drift
          (E.observed.input s ω a) (E.observed.rawMode s ω a) (E.observed.path a s ω) i +
          ∑ j, σvJ i j * linkFreeControl E a σvJ R vel s ω j ∂timeMeasure := by
        apply setIntegral_congr_ae measurableSet_Ioc
        filter_upwards [hbox] with s hs hsI
        obtain ⟨h1, h2, h3⟩ := hs hsI
        exact (congrFun (hc s h1 h2 h3) i).symm
      _ = _ := by
        rw [integral_add hdint hsum, integral_finsetSum Finset.univ
          (fun j _ ↦ (hsec j).const_mul _)]
        simp only [integral_const_mul]
  have hWj (j : Jv) : boundedCorrectedPaths hBv H f U U.coe_nonneg ω j t = B j t ω -
      ∫ s in Ioc 0 (t : ℝ≥0), linkFreeControl E a σvJ R vel s ω j ∂timeMeasure := by
    rw [hw j t]
    congr 1
    apply setIntegral_congr_fun measurableSet_Ioc
    intro s hst
    change (if ((s : ℝ≥0) : WithTop ℝ≥0) ≤ σ ω then linkFreeControl E a σvJ R vel s ω
      else 0) j = _
    rw [ite_eq_left_iff.mpr fun h ↦ absurd ((WithTop.coe_le_coe.mpr hst.2).trans ht) h]
  have hJ : (∑ j, σv i j * (B j t ω - B j 0 ω)) = ∑ j : Jv, σv i j * B j t ω := by
    calc (∑ j, σv i j * (B j t ω - B j 0 ω)) = ∑ j, σv i j * B j t ω :=
          Finset.sum_congr rfl fun j _ ↦ by rw [hz j, sub_zero]
      _ = ∑ j ∈ Jv, σv i j * B j t ω := (Finset.sum_subset (Finset.subset_univ Jv)
          (fun j _ hj ↦ by rw [hσvJ i j hj, zero_mul])).symm
      _ = ∑ j : Jv, σv i j * B j t ω := (Finset.sum_coe_sort Jv _).symm
  rw [heq t t.2.2 i, hJ, hvint]
  simp_rw [hWj, mul_sub, Finset.sum_sub_distrib]
  simp only [σvJ, valueColumns]
  ring

end
end MindFormal.A907OutputSupport
