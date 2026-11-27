import MindFormal.Chapters.Ch13.DescribedQuadratic
import MindFormal.Run.NativePrompt
import MindFormal.Tools.SequentialEvents
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.DescribedChoice
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal BigOperators
open MathFin.ItoIntegralL2 (timeMeasure)

variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]

/-- The conditional scalar bills are summed on the same original path.
The range is measured from the attained entering state, so a previous
excursion outside a later query's local range cannot kill its driver. -/
theorem future_rows (E : StateExperiment Ω N n T Λ J)
    {D K : Type*} [Fintype D] [Fintype K]
    (row : D → CoordinateIndex (Fin N) n T Λ)
    (Φ : MindState (Fin N) n T Λ → K → ℝ) (hΦ : Continuous Φ)
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime E.ground.filtration τ)
    (p : Ω → ℝ≥0) (h : ℝ≥0) (R : ℝ≥0)
    (A : Set Ω) (hA : MeasurableSet[hτ.measurableSpace] A)
    (B : Set Ω) (hBA : B ⊆ A)
    (hp : ∀ ω ∈ B, τ ω=p ω)
    (S : Ω → Set (PhysicalState N n T Λ))
    (henter : ∀ ω ∈ B, (E.supportHistory ω).realPath (p ω) ∈ S ω)
    (d G : D → ℝ) (hd : ∀ i, 0 < d i) (hV : ∀ i, 0 < G i)
    (hcap : ∀ ω ∈ B, ∀ s0 ∈ S ω,
      ∀ x : ℝ≥0 → PhysicalState N n T Λ,
      ∀ hist : ℝ≥0 → FiniteActionHistory (Fin N), (∀ s, ChronologicalHistory (hist s)) →
      ∀ q : ℝ≥0 → Fin N → ℝ, (∀ s i, q s i ∈ ({0,1} : Set ℝ)) → ∀ i,
      (∫⁻ s in Ioc 0 E.horizon,
        if τ ω < s ∧ (s : WithTop ℝ≥0) ≤ τ ω+h ∧ ‖Φ (x s).val-Φ s0.val‖ ≤ R
        then ∑ j, ‖E.mind.amplitude
          ((x s).val,strictPastInput E.world.world s (hist s) ω,q s) (row i) j‖ₑ^2
        else 0 ∂timeMeasure) ≤ ENNReal.ofReal (G i)) :
    let X := fun t ω ↦ Φ ((E.supportHistory ω).path t).val
    let σ := exitTime (fun t ω ↦ X t ω-stoppedProcess X τ t ω) R
    ∃ good : Set Ω, MeasurableSet good ∧ good ⊆ A ∧
      E.ground.μ.real A-(∑ i,2*Real.exp (-(d i)^2/(2*(G i))))*E.ground.μ.real A ≤
        E.ground.μ.real good ∧
      ∀ ω ∈ good, E.own.data.toPhysicalNoiseData.Good ω ∧
        (ω ∈ B →
        ∀ t ≤ E.horizon, ∀ i,
          |stoppedProcess (stoppedProcess (fun t ω ↦ E.ownPath t ω (row i)) σ)
            (fun ω ↦ τ ω+h) t ω-
            stoppedProcess (stoppedProcess (fun t ω ↦ E.ownPath t ω (row i)) σ) τ t ω| < d i) := by
  intro X σ
  have := E.ground.probability
  have hX : StronglyAdapted E.ground.filtration X := by
    intro t
    exact (hΦ.measurable.comp (measurable_subtype_coe.comp
      ((physicalBrownian_adapted_stopping E.own.data.toPhysicalNoiseData).1 t))).stronglyMeasurable
  have hcX (ω : Ω) : Continuous fun t ↦ X t ω :=
    hΦ.comp (continuous_subtype_val.comp (E.supportHistory ω).path.continuous)
  have hcStop (ω : Ω) : Continuous fun t ↦ stoppedProcess X τ t ω := by
    by_cases htop : τ ω=⊤
    · have he : (fun t ↦ stoppedProcess X τ t ω)=(fun t ↦ X t ω) := by
        funext t
        exact stoppedProcess_eq_of_le (by rw [htop]; exact le_top)
      rw [he]
      exact hcX ω
    · obtain ⟨r,hr⟩ := WithTop.ne_top_iff_exists.mp htop
      have he : (fun t ↦ stoppedProcess X τ t ω)=(fun t ↦ X (min t r) ω) := by
        funext t
        unfold stoppedProcess
        rw [← hr,← WithTop.coe_min]
        rfl
      rw [he]
      exact (hcX ω).comp (continuous_id.min continuous_const)
  have hc (ω : Ω) : Continuous fun t ↦ X t ω-stoppedProcess X τ t ω :=
    (hcX ω).sub (hcStop ω)
  have hσ : IsStoppingTime E.ground.filtration σ :=
    isStoppingTime_exitTime (fun t ↦ (hX t).sub ((hX.stoppedProcess hcX hτ) t)) hc R
  let bad := fun i ↦ {ω | ω ∈ B ∧ E.own.data.toPhysicalNoiseData.Good ω ∧
    ∃ t ≤ E.horizon,
      d i ≤ |stoppedProcess (stoppedProcess (fun t ω ↦ E.ownPath t ω (row i)) σ)
        (fun ω ↦ τ ω+h) t ω-
        stoppedProcess (stoppedProcess (fun t ω ↦ E.ownPath t ω (row i)) σ) τ t ω|}
  let price := fun i ↦ 2*Real.exp (-(d i)^2/(2*(G i)))*E.ground.μ.real A
  have hprice (i : D) : E.ground.μ.real (bad i) ≤ price i := by
    apply le_trans (measureReal_mono (μ := E.ground.μ) (s₂ := {ω | ω ∈ A ∧
      (∃ t ≤ E.horizon,
        d i ≤ |stoppedProcess (stoppedProcess (fun t ω ↦ E.ownPath t ω (row i)) σ)
          (fun ω ↦ τ ω+h) t ω-
          stoppedProcess (stoppedProcess (fun t ω ↦ E.ownPath t ω (row i)) σ) τ t ω|) ∧
      futureVariation E.horizon h τ σ (fun ω s j ↦ E.ownLoading ω s (row i) j) ω ≤
        ENNReal.ofReal (G i)}) (h₂ := by finiteness) ?_)
      (future_variance_bound E (row i) hτ hσ h hA (hd i) (hV i))
    intro ω hω
    refine ⟨hBA hω.1,hω.2.2,?_⟩
    apply le_trans (b := ∫⁻ s in Ioc 0 E.horizon,
        if τ ω < s ∧ (s : WithTop ℝ≥0) ≤ τ ω+h ∧
          ‖Φ ((E.supportHistory ω).realPath s).val-
            Φ ((E.supportHistory ω).realPath (p ω)).val‖ ≤ R
        then ∑ j, ‖E.mind.amplitude
          (((E.supportHistory ω).realPath s).val,strictPastInput E.world.world s
            (((E.supportHistory ω).toFinite s).coupledHistory false).val ω,
            (E.supportHistory ω).pulse s) (row i) j‖ₑ^2 else 0 ∂timeMeasure) ?_
      (hcap ω hω.1 ((E.supportHistory ω).realPath (p ω)) (henter ω hω.1)
        (fun s ↦ (E.supportHistory ω).realPath s)
        (fun s ↦ (((E.supportHistory ω).toFinite s).coupledHistory false).val)
        (fun s ↦ (((E.supportHistory ω).toFinite s).coupledHistory false).property)
        (fun s ↦ (E.supportHistory ω).pulse s) (fun s ↦ (E.supportHistory ω).pulse_mem s) i)
    unfold futureVariation
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    by_cases htime : τ ω < s ∧ (s : WithTop ℝ≥0) ≤ τ ω+h ∧ (s : WithTop ℝ≥0) ≤ σ ω
    · have hbound := norm_le_of_le_exitTime (Z := fun t ω ↦ X t ω-stoppedProcess X τ t ω)
        (hc ω) hs.1 htime.2.2
      rw [stoppedProcess_eq_of_ge (τ := τ) (ω := ω) htime.1.le,hp ω hω.1] at hbound
      have hb : ‖Φ ((E.supportHistory ω).realPath s).val-
          Φ ((E.supportHistory ω).realPath (p ω)).val‖ ≤ R := by
        change ‖Φ ((E.supportHistory ω).path s).val-
          Φ ((E.supportHistory ω).path (p ω)).val‖ ≤ R at hbound
        simpa only [PhysicalGlobalData.realPath,ContinuousMap.coe_mk,Real.toNNReal_coe] using hbound
      rw [ite_eq_left htime,ite_eq_left ⟨htime.1,htime.2.1,hb⟩]
      have he := constructed_input_formula E.own.data.toPhysicalNoiseData s ω
      rw [ite_eq_left hω.2.1] at he
      change (E.supportHistory ω).input s = strictPastInput E.world.world s
        (((E.supportHistory ω).toFinite s).coupledHistory false).val ω at he
      change (∑ j, ‖E.mind.amplitude ((E.supportHistory ω).state s,
        (E.supportHistory ω).input s,(E.supportHistory ω).pulse s) (row i) j‖ₑ^2) ≤ _
      rw [he]
      exact le_rfl
    · rw [ite_eq_right htime]
      exact zero_le
  have hAm : MeasurableSet A := hτ.measurableSpace_le _ hA
  obtain ⟨good,hm,ha,hg,hprob⟩ := finite_certificate_event E.ground.μ A hAm
    (ε := 1-E.ground.μ.real A) (by linarith) bad price hprice
    (physicalBrownian_good_ae E.own.data.toPhysicalNoiseData)
  refine ⟨good,hm,ha,?_,?_⟩
  · have hsum : (∑ i,price i)=(∑ i,2*Real.exp (-(d i)^2/(2*(G i))))*E.ground.μ.real A := by
      simp only [price,Finset.sum_mul]
    have hmin := min_le_right (1 : ℝ) (1-E.ground.μ.real A+∑ i,price i)
    rw [hsum] at hprob hmin
    linarith
  · intro ω hω
    refine ⟨(hg ω hω).1,fun hB t ht i ↦ lt_of_not_ge ?_⟩
    intro hn
    exact (hg ω hω).2 i ⟨hB,(hg ω hω).1,t,ht,hn⟩

/-- A range measured from the attained state has no exit before the cut.
Its later exit is removed by the local reference tube, on the original path. -/
theorem future_increments (E : StateExperiment Ω N n T Λ J)
    {K : Type*} [Fintype K]
    (Φ : MindState (Fin N) n T Λ → K → ℝ) (hΦ : Continuous Φ)
    {τ : Ω → WithTop ℝ≥0} {ω : Ω} {p q h R : ℝ≥0}
    (hp : τ ω=p) (hqh : q ≤ p+h) (hqH : q ≤ E.horizon)
    (hR : 0 < R) (hgood : E.own.data.toPhysicalNoiseData.Good ω)
    (row : CoordinateIndex (Fin N) n T Λ) (d : ℝ)
    (hinside : ∀ t ∈ Icc p q,
      ‖Φ ((E.supportHistory ω).path t).val-Φ ((E.supportHistory ω).path p).val‖ < R)
    (hpost : ∀ t ≤ E.horizon,
      |stoppedProcess (stoppedProcess (fun t ω ↦ E.ownPath t ω row)
        (exitTime (fun t ω ↦ Φ ((E.supportHistory ω).path t).val-
          stoppedProcess (fun t ω ↦ Φ ((E.supportHistory ω).path t).val) τ t ω) R))
        (fun ω ↦ τ ω+h) t ω-
        stoppedProcess (stoppedProcess (fun t ω ↦ E.ownPath t ω row)
          (exitTime (fun t ω ↦ Φ ((E.supportHistory ω).path t).val-
            stoppedProcess (fun t ω ↦ Φ ((E.supportHistory ω).path t).val) τ t ω) R))
          τ t ω| < d) :
    ∀ t ∈ Icc p q,
      |(E.supportHistory ω).driver t row-(E.supportHistory ω).driver p row| < d := by
  let X := fun t ω ↦ Φ ((E.supportHistory ω).path t).val
  let σ := exitTime (fun t ω ↦ X t ω-stoppedProcess X τ t ω) R
  have hstop (t) : stoppedProcess X τ t ω=X (min t p) ω := by
    unfold stoppedProcess
    rw [hp,← WithTop.coe_min]
    rfl
  have hcX : Continuous fun t ↦ X t ω :=
    hΦ.comp (continuous_subtype_val.comp (E.supportHistory ω).path.continuous)
  have hc : Continuous fun t ↦ X t ω-stoppedProcess X τ t ω := by
    simp_rw [hstop]
    exact hcX.sub (hcX.comp (continuous_id.min continuous_const))
  have hσ : (q : WithTop ℝ≥0) < σ ω := by
    apply lt_of_not_ge
    intro he
    obtain ⟨t,ht,hn⟩ := (exitTime_le_iff (Z := fun t ω ↦ X t ω-stoppedProcess X τ t ω)
      (ω := ω) hc q).mp he
    rw [hstop] at hn
    by_cases htp : t ≤ p
    · rw [min_eq_left htp,sub_self,norm_zero] at hn
      exact (not_lt_of_ge hn) (by exact_mod_cast hR)
    · rw [min_eq_right (le_of_not_ge htp)] at hn
      exact (not_lt_of_ge hn) (hinside t ⟨le_of_not_ge htp,ht⟩)
  intro t ht
  have htσ : (t : WithTop ℝ≥0) ≤ σ ω := (WithTop.coe_le_coe.mpr ht.2).trans hσ.le
  have hpσ : (p : WithTop ℝ≥0) ≤ σ ω := (WithTop.coe_le_coe.mpr ht.1).trans htσ
  have hh := hpost t (ht.2.trans hqH)
  change |stoppedProcess (stoppedProcess (fun t ω ↦ E.ownPath t ω row) σ)
    (fun ω ↦ τ ω+h) t ω-stoppedProcess (stoppedProcess (fun t ω ↦ E.ownPath t ω row) σ)
      τ t ω| < d at hh
  rw [stoppedProcess_eq_of_le (τ := fun ω ↦ τ ω+(h : WithTop ℝ≥0)) (ω := ω)
      (show (t : WithTop ℝ≥0) ≤ τ ω+(h : WithTop ℝ≥0) by
        rw [hp,← WithTop.coe_add]
        exact_mod_cast ht.2.trans hqh),
    stoppedProcess_eq_of_ge (τ := τ) (ω := ω)
      (show τ ω ≤ (t : WithTop ℝ≥0) by rw [hp]; exact_mod_cast ht.1),hp] at hh
  change |stoppedProcess (fun t ω ↦ E.ownPath t ω row) σ t ω-
    stoppedProcess (fun t ω ↦ E.ownPath t ω row) σ p ω| < d at hh
  rw [stoppedProcess_eq_of_le htσ,stoppedProcess_eq_of_le hpσ,
    ← E.own_driver_eq hgood,← E.own_driver_eq hgood] at hh
  exact hh

end
end MindFormal.DescribedChoice
