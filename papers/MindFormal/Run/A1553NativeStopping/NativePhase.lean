/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/
import MindFormal.Run.A1067NativeFlowKernel.Native

set_option linter.style.header false

namespace MindFormal.A1553NativeStopping
noncomputable section
open MeasureTheory Set Filter GroupsWorld ItoFiltration A914PrimitiveLaw A1067NativeFlowKernel
open MathFin.ItoIntegralL2 (timeMeasure)
open A771GlobalWellPosed (ae_section_eq_of_ae_eq)
open scoped NNReal ENNReal Topology

variable {N n p q m : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ} {B : Fin m → ℝ≥0 → Ω → ℝ}
  {hB : BrownianFiltration μ ℱ B}
  (I : EquationInstance N n (Fin p) (Fin q) (Fin m)) (hI : HSInstanceAdmission I)
  (H U R : ℝ≥0)
  (E : NExp hB N n p q) (hmem : E.observed.member () = I)
  (floor : A674GeneralNoise.FloorOnly E)
  (hinput : ∀ t ω, 0 ≤ E.observed.input t ω () ∧ ‖E.observed.input t ω ()‖ ≤ U)
  (par : ℝ≥0 × Ω → (Fin N → ℝ) × (Fin N → ℝ))
  (hpar : Measurable[ℱ.predictable] par)
  {δ : Ω → WithTop ℝ≥0} (hδ : IsStoppingTime ℱ δ)
  (hmatch : ∀ᵐ ω ∂μ, ∀ᵐ t : ℝ≥0 ∂(timeMeasure.restrict (Ioc 0 H)),
    (t : WithTop ℝ≥0) ≤ δ ω →
      par (t, ω) = (E.observed.input t ω (), E.observed.rawMode t ω ()))
  {W : ℝ≥0 → Ω → St N n p q}
  (hW : (locCoeff I hI U R par hpar).IsSolution (μ := μ) (T := H) B
    (PathReflection.floor mindFloor) (fun ω ↦ clampBox R (E.observed.path () 0 ω)) W)
  (hnull : ∀ s : Set Ω, μ s = 0 → MeasurableSet[ℱ 0] s)

include hmem floor hinput hδ hmatch hW hnull
set_option maxHeartbeats 1600000 in
-- The window comparison expands the native drift, row and floor equations.
/-- The original native window agrees with the localized phase up to its exit
or the first departure of its parameters, including the endpoint by continuity.
Unlike the fixed-command schedule comparison, parameters may be random and
are only required to match up to the phase cut. -/
private theorem native_phase_window (K : ℕ) (hK : H ≤ K) :
    ∀ᵐ ω ∂μ, ‖E.observed.path () 0 ω‖ ≤ R → ∀ t : ℝ≥0,
      (t : WithTop ℝ≥0) ≤
        min (min (min (exitTime (E.observed.path ()) R ω) (H : WithTop ℝ≥0)) (δ ω))
          ((E.equations.window K).time ω : WithTop ℝ≥0) →
      E.observed.path () t ω = W t ω := by
  classical
  set X := E.observed.path () with hXdef
  set w := E.equations.window K
  set c := locCoeff I hI U R par hpar
  set s₀ : Ω → St N n p q := fun ω ↦ X 0 ω
  have hs₀ : StronglyMeasurable[ℱ 0] s₀ := E.observed.adapted () 0
  set Sb : Set Ω := {ω | ‖s₀ ω‖ ≤ R}
  have hSb : MeasurableSet[ℱ 0] Sb := by
    have hn : StronglyMeasurable[ℱ 0] fun ω ↦ ‖s₀ ω‖ := hs₀.norm
    exact hn.measurable measurableSet_Iic
  set σ : Ω → WithTop ℝ≥0 := fun ω ↦
    min (min (min (exitTime X R ω) (H : WithTop ℝ≥0)) (δ ω)) (w.time ω : WithTop ℝ≥0)
  have hσ : IsStoppingTime ℱ σ :=
    ((isStoppingTime_exitTime (E.observed.adapted ()) (E.observed.continuous ()) R).min
      (isStoppingTime_const ℱ H)).min hδ |>.min w.stopping
  set σ' := bandTime Sb σ
  have hσ' : IsStoppingTime ℱ σ' := isStoppingTime_bandTime hSb hσ
  set x₀ : Ω → St N n p q := fun ω ↦ clampBox R (s₀ ω)
  have hx₀ : StronglyMeasurable[ℱ 0] x₀ :=
    (clampBox_lipschitz R).continuous.comp_stronglyMeasurable hs₀
  have hσX : ∀ ω, σ ω ≤ exitTime X R ω := fun _ ↦
    (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have hσH : ∀ ω, σ ω ≤ (H : WithTop ℝ≥0) := fun _ ↦
    (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have hσδ : ∀ ω, σ ω ≤ δ ω := fun _ ↦ (min_le_left _ _).trans (min_le_right _ _)
  have hσw : ∀ ω, σ ω ≤ (w.time ω : WithTop ℝ≥0) := fun ω ↦ min_le_right _ _
  have hsH : ∀ ω, ∀ s : ℝ≥0, (s : WithTop ℝ≥0) ≤ σ ω → s ≤ H := fun ω s hs ↦
    WithTop.coe_le_coe.mp (hs.trans (hσH ω))
  have hsw : ∀ ω, ∀ s : ℝ≥0, (s : WithTop ℝ≥0) ≤ σ ω → s ≤ w.time ω := fun ω s hs ↦
    WithTop.coe_le_coe.mp (hs.trans (hσw ω))
  set Z := bandPath Sb X σ x₀
  have hZc : ∀ ω, Continuous fun t ↦ Z t ω := bandPath_continuous Sb (E.observed.continuous ()) σ x₀
  have hZa : StronglyAdapted ℱ Z :=
    bandPath_adapted hSb (E.observed.adapted ()) (E.observed.continuous ()) hσ hx₀
  have hZp : StronglyMeasurable[ℱ.predictable] (fun x : ℝ≥0 × Ω ↦ Z x.1 x.2) :=
    StronglyAdapted.isStronglyPredictable_of_leftContinuous hZa
      (fun ω _ ↦ (hZc ω).continuousWithinAt)
  have hXR : ∀ ω, ∀ v : ℝ≥0, 0 < v → (v : WithTop ℝ≥0) ≤ σ ω → ‖X v ω‖ ≤ R :=
    fun ω v hv hvσ ↦ norm_le_of_le_exitTime (E.observed.continuous () ω) hv ((hvσ.trans (hσX ω)))
  have hZb : ∀ t ω, ‖Z t ω‖ ≤ R := by
    intro t ω
    by_cases hω : ω ∈ Sb
    · simp only [Z, bandPath, hω, ite_true]
      by_cases h0 : stopTime (σ ω) t = 0
      · rw [h0]
        exact hω
      · exact hXR ω _ (pos_iff_ne_zero.mpr h0) (by rw [coe_stopTime]; exact min_le_right _ _)
    · simp only [Z, bandPath, hω, ite_false]
      exact mem_closedBall_zero_iff.mp (clampBox_mem R _)
  have hZm : MemLp (fun x : ℝ≥0 × Ω ↦ Z x.1 x.2) 2 (predMeasure ℱ μ H) :=
    MemLp.of_bound hZp.aestronglyMeasurable R (.of_forall fun x ↦ hZb x.1 x.2)
  set X' := hZm.toLp _
  have hXZ : ∀ᵐ ω ∂μ, ∀ᵐ v : ℝ≥0 ∂(timeMeasure.restrict (Ioc 0 H)), X' (v, ω) = Z v ω :=
    ae_section_eq_of_ae_eq (Lp.stronglyMeasurable _) hZp hZm.coeFn_toLp
  have hamp : ∀ᵐ ω ∂μ, ∀ᵐ v : ℝ≥0 ∂(timeMeasure.restrict (Ioc 0 H)), ∀ i j,
      c.ampLp X' i j (v, ω) = c.amp (v, ω) (X' (v, ω)) i j := by
    have hall := ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun j ↦
      ae_section_eq_of_ae_eq (μ := μ) (T := H) (Lp.stronglyMeasurable (c.ampLp X' i j))
        (c.stronglyMeasurable_amp (Lp.stronglyMeasurable X').measurable i j) (c.coeFn_ampLp X' i j)
    filter_upwards [hall] with ω hω
    filter_upwards [ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun j ↦ hω i j] with v hv i j
    exact hv i j
  -- The two coefficient forms agree along the experiment before the stop.
  have hCI : ∀ᵐ ω ∂μ, ω ∈ Sb → ∀ᵐ v : ℝ≥0 ∂(timeMeasure.restrict (Ioc 0 H)),
      (v : WithTop ℝ≥0) ≤ σ ω →
      c.drift (v, ω) (X' (v, ω)) = w.drift () (v, ω) ∧
        ∀ i j, c.ampLp X' i j (v, ω) = w.rows () i j (v, ω) := by
    have hdn := w.drift_native
    have hrn := w.rows_native
    filter_upwards [hXZ, hamp, hdn, hrn, E.observed.physical, hmatch]
      with ω hXω hampω hdω hrω hphys hSω hωS
    have hsub : Ioc (0 : ℝ≥0) H ⊆ Ioc 0 (K : ℝ≥0) := Ioc_subset_Ioc_right hK
    filter_upwards [hXω, hampω, ae_restrict_of_ae_restrict_of_subset hsub hdω,
      ae_restrict_of_ae_restrict_of_subset hsub hrω, hSω, ae_restrict_mem measurableSet_Ioc]
      with v hXv hampv hdv hrv hSv hvH hvσ
    have hvw : v ≤ w.time ω := hsw ω v hvσ
    have hZv : Z v ω = X v ω := bandPath_of_mem hωS hvσ
    have hn : ‖X v ω‖ ≤ R := hXR ω v hvH.1 hvσ
    have hpar' := hSv (hvσ.trans (hσδ ω))
    have hnat := clampedMap_native I hI (hinput v ω).1 (hinput v ω).2
      (fun i ↦ E.observed.rawMode_binary v ω () i) (hphys () v) hn
    rw [hXv, hZv]
    constructor
    · rw [hdv (), ite_eq_left hvw, hmem]
      change (clampedMap I hI U R ((par (v, ω)).1, (par (v, ω)).2, X v ω)).1 = _
      rw [hpar', hnat]
    · intro i j
      rw [hampv i j, hXv, hZv, hrv () i j, ite_eq_left hvw, hmem]
      change (clampedMap I hI U R ((par (v, ω)).1, (par (v, ω)).2, X v ω)).2 i j = _
      rw [hpar', hnat]
  -- The drift integrals agree before the stop.
  have hD : ∀ᵐ ω ∂μ, ω ∈ Sb → ∀ s : ℝ≥0, (s : WithTop ℝ≥0) ≤ σ ω →
      driftPath (fun x ↦ c.drift x (X' x)) H s ω = driftPath (w.drift ()) K s ω := by
    filter_upwards [hCI] with ω hω hωS s hs
    unfold driftPath
    rw [min_eq_left (hsH ω s hs), min_eq_left ((hsH ω s hs).trans hK)]
    apply setIntegral_congr_ae measurableSet_Ioc
    have h := (ae_restrict_iff' measurableSet_Ioc).mp (hω hωS)
    filter_upwards [h] with v hv hvs
    exact (hv ⟨hvs.1, hvs.2.trans (hsH ω s hs)⟩
      ((WithTop.coe_le_coe.mpr hvs.2).trans hs)).1
  -- The integrals against the sources agree before the stop.
  have hSσ' : MeasurableSet[ℱ.predictable] (stopSet σ') := measurableSet_stopSet hσ'
  have hrow : ∀ i, (fun j ↦ restrictPred (stopSet σ') hSσ' (c.ampLp X' i j)) =
      fun j ↦ restrictPred (stopSet σ') hSσ' ((horizonRow hK (w.rows () i) : Fin m → _) j) := by
    intro i
    funext j
    have hp : ∀ᵐ x ∂predMeasure ℱ μ H, x ∈ stopSet σ' →
        c.ampLp X' i j x = (horizonRow hK (w.rows () i) : Fin m → _) j x := by
      have hhr := horizonRestrict_ae hK (w.rows () i j)
      have hp' : ∀ᵐ x ∂predMeasure ℱ μ H, x ∈ stopSet σ' → c.ampLp X' i j x = w.rows () i j x := by
        apply CountableScopeRepair.ae_pred_of_time
        · have hm : MeasurableSet[ℱ.predictable] ((stopSet σ')ᶜ ∪
              {x | c.ampLp X' i j x = w.rows () i j x}) := by
            let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
            refine hSσ'.compl.union ?_
            exact (Lp.stronglyMeasurable _).measurableSet_eq_fun
              (Lp.stronglyMeasurable (w.rows () i j))
          convert hm using 1
          ext x
          simp only [mem_ofPred_eq, mem_union, mem_compl_iff]
          tauto
        · filter_upwards [hCI] with ω hω
          by_cases hωS : ω ∈ Sb
          · filter_upwards [hω hωS] with v hv hvst
            have hvσ : (v : WithTop ℝ≥0) ≤ σ ω := by
              simpa only [stopSet, σ', A914PrimitiveLaw.bandTime, hωS, ite_true, mem_ofPred_eq]
                  using hvst
            exact (hv hvσ).2 i j
          · filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hvK hvst
            have h0' : (v : WithTop ℝ≥0) ≤ 0 := by
              simpa only [stopSet, σ', A914PrimitiveLaw.bandTime, hωS, ite_false, mem_ofPred_eq]
                  using hvst
            exact absurd (WithTop.coe_le_coe.mp h0') (not_le.mpr hvK.1)
      filter_upwards [hp', hhr] with x h1 h2 hx
      rw [h1 hx]
      exact h2.symm
    apply Lp.ext
    filter_upwards [coeFn_indicatorCLM (stopSet σ') hSσ' (c.ampLp X' i j),
      coeFn_indicatorCLM (stopSet σ') hSσ' ((horizonRow hK (w.rows () i) : Fin m → _) j), hp]
      with x h1 h2 h3
    change restrictPred (stopSet σ') hSσ' (c.ampLp X' i j) x =
      restrictPred (stopSet σ') hSσ' ((horizonRow hK (w.rows () i) : Fin m → _) j) x
    rw [h1, h2]
    by_cases hx : x ∈ stopSet σ'
    · rw [indicator_of_mem hx, indicator_of_mem hx, h3 hx]
    · rw [indicator_of_notMem hx, indicator_of_notMem hx]
  have hM : ∀ᵐ ω ∂μ, ∀ i, ∀ s : ℝ≥0, (s : WithTop ℝ≥0) ≤ σ' ω →
      itoVecCont B H (c.ampLp X' i) s ω = rowCont hB K (w.rows () i) s ω := by
    have h1 := ae_all_iff.mpr fun i ↦ itoVecCont_stopSet hB H (c.ampLp X' i) hσ'
    have h2 := ae_all_iff.mpr fun i ↦
      itoVecCont_stopSet hB H ((horizonRow hK (w.rows () i) : Fin m → _)) hσ'
    have h3 := ae_all_iff.mpr fun i ↦ rowCont_finite hB H (horizonRow hK (w.rows () i))
    have h4 := ae_all_iff.mpr fun i ↦ rowCont_horizon hB hK (w.rows () i)
    filter_upwards [h1, h2, h3, h4] with ω h1 h2 h3 h4 i s hs
    have e1 := h1 i s
    have e2 := h2 i s
    rw [hrow i] at e1
    have hstop : ∀ f : ℝ≥0 → Ω → ℝ, stoppedProcess f σ' s ω = f s ω := fun f ↦ by
      simp only [stoppedProcess, min_eq_left hs]
      rfl
    rw [hstop] at e1 e2
    rw [← e1, e2, ← h3 i s, h4 i s]
    congr 1
    have hsH' : s ≤ H := by
      by_cases hωS : ω ∈ Sb
      · exact hsH ω s (by simpa only [σ', A914PrimitiveLaw.bandTime, hωS, ite_true] using hs)
      · have : (s : WithTop ℝ≥0) ≤ 0 := by simpa only [σ', A914PrimitiveLaw.bandTime, hωS,
          ite_false] using hs
        exact (WithTop.coe_le_coe.mp this).trans zero_le
    exact min_eq_left hsH'
  -- The experiment is the reflected free path before the stop.
  have hsolEq : ∀ᵐ ω ∂μ, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) ≤ σ' ω →
      Z t ω = c.solPath B (.floor mindFloor) x₀ X' t ω := by
    filter_upwards [hD, hM, w.equation, c.continuous_freePath hB x₀ X', E.normal.lower_monotone,
      E.normal.zero, E.normal.net, E.normal.lower_absent, E.normal.upper_absent,
      E.normal.lower_support, E.normal.trace_zero, E.observed.physical]
      with ω hDω hMω heqω hfree hmon hzero hnet hlabs huabs hsupp htrace hphys t ht
    set P : ℝ≥0 → St N n p q := fun s ↦ c.freePath B x₀ X' s ω
    have hpush0 : ∀ c', E.observed.push () 0 ω c' = 0 := by
      intro c'
      rw [hnet () 0, (hzero ()).1, (hzero ()).2]
      simp
    have hupper : ∀ c' s, E.normal.upper () s ω c' = 0 := fun c' s ↦
      huabs () c' (floor.upper () c') s
    have hpushL : ∀ c' s, E.observed.push () s ω c' = E.normal.lower () s ω c' := by
      intro c' s
      rw [hnet () s]
      simp [hupper c' s]
    by_cases hωS : ω ∈ Sb
    · have htσ : (t : WithTop ℝ≥0) ≤ σ ω := by
        simpa only [σ', A914PrimitiveLaw.bandTime, hωS, ite_true] using ht
      have htH := hsH ω t htσ
      change bandPath Sb X σ x₀ t ω = _
      rw [bandPath_of_mem hωS htσ]
      have hx0 : x₀ ω = X 0 ω := clampBox_of_mem (mem_closedBall_zero_iff.mpr hωS)
      have hstar : ∀ s ≤ t, P s = X s ω - E.observed.push () s ω := by
        intro s hst
        have hsσ : (s : WithTop ℝ≥0) ≤ σ ω := (WithTop.coe_le_coe.mpr hst).trans htσ
        have hsw' := hsw ω s hsσ
        have he := heqω () s ((hsH ω s hsσ).trans hK)
        rw [min_eq_left hsw', ← hXdef] at he
        have hd := hDω hωS s hsσ
        have hm : (fun i ↦ itoVecCont B H (c.ampLp X' i) s ω) =
            fun i ↦ rowCont hB K (w.rows () i) s ω :=
          funext fun i ↦ hMω i s (by simpa only [σ', A914PrimitiveLaw.bandTime, hωS, ite_true]
              using hsσ)
        change x₀ ω + driftPath (fun x ↦ c.drift x (X' x)) H s ω +
          (fun i ↦ itoVecCont B H (c.ampLp X' i) s ω) = _
        rw [hd, hm, hx0, he]
        abel
      change X t ω = reflectPath (.floor mindFloor) H P t
      funext i
      rw [reflectPath_floor_eq H mindFloor hfree t i, min_eq_left htH]
      rcases i with ⟨i, j⟩ | (i | (⟨i, b, v⟩ | ⟨i, l⟩))
      · have hl : E.observed.push () t ω (.inl (i, j)) = 0 := by
          rw [hpushL, hlabs () _ (floor.links () i j) t]
        simp only [floorPush, mindFloor, Sum.elim_inl, dite_eq_ite, ite_self, Bool.false_eq_true,
          ite_false, add_zero]
        rw [hstar t le_rfl]
        simp [hl]
      · have hfl := floorPush_eq_of_normal H mindFloor hfree (i := .inr (.inl i)) rfl
          (l := fun s ↦ E.observed.push () s ω (.inr (.inl i)))
          ((continuous_apply _).comp (E.observed.push_continuous () ω)) htH (hpush0 _)
          (fun s s' hss _ ↦ by
            rw [hpushL, hpushL]
            exact hmon () (.inr (.inl i)) hss)
          (fun s hs ↦ by
            rw [hstar s hs]
            have h := (hphys () s).1 i
            simp only [Pi.sub_apply, sub_add_cancel]
            exact h)
          (fun s s' hss hs't hpos ↦ by
            rw [hpushL, hpushL]
            apply hsupp () _ 0 (floor.activity () i) s s' hss
            intro v hv
            have h := hpos v hv
            rw [hstar v (hv.2.trans hs't)] at h
            simpa only [Pi.sub_apply, sub_add_cancel] using h)
        rw [hfl, hstar t le_rfl]
        simp
      · have hl : E.observed.push () t ω (.inr (.inr (.inl (i, b, v)))) = 0 := by
          rw [hpushL, hlabs () _ (floor.values () i b v) t]
        simp only [floorPush, mindFloor, Sum.elim_inr, Sum.elim_inl, dite_eq_ite, ite_self,
          Bool.false_eq_true, ite_false, add_zero]
        rw [hstar t le_rfl]
        simp [hl]
      · simp only [floorPush, mindFloor, Sum.elim_inr, dite_eq_ite, ite_self,
          Bool.false_eq_true, ite_false, add_zero]
        rw [hstar t le_rfl]
        simp [htrace () t i l]
    · have ht0 : t = 0 := by
        have h : (t : WithTop ℝ≥0) ≤ 0 := by
          simpa only [σ', A914PrimitiveLaw.bandTime, hωS, ite_false] using ht
        exact WithTop.coe_le_coe.mp h |>.antisymm zero_le
      subst ht0
      change bandPath Sb X σ x₀ 0 ω = _
      simp only [bandPath, hωS, ite_false]
      have hP0 : P 0 = x₀ ω := by
        change x₀ ω + driftPath (fun x ↦ c.drift x (X' x)) H 0 ω +
          (fun i ↦ itoVecCont B H (c.ampLp X' i) 0 ω) = _
        have hd : driftPath (fun x ↦ c.drift x (X' x)) H 0 ω = 0 := by
          simp [driftPath]
        have hm : (fun i ↦ itoVecCont B H (c.ampLp X' i) 0 ω) = 0 :=
          funext fun i ↦ (itoVecCont_spec hB H (c.ampLp X' i)).2.1 ω
        rw [hd, hm]
        simp
      have hx₀p : ∀ i, 0 ≤ x₀ ω (.inr (.inl i)) := by
        intro i
        change 0 ≤ max (-(R : ℝ)) (min R (X 0 ω (.inr (.inl i))))
        exact le_max_of_le_right (le_min (by positivity) ((hphys () 0).1 i))
      change x₀ ω = reflectPath (.floor mindFloor) H P 0
      funext i
      rw [reflectPath_floor_eq H mindFloor hfree 0 i, min_eq_left zero_le, hP0]
      rcases i with ⟨i, j⟩ | (i | (⟨i, b, v⟩ | ⟨i, l⟩))
      · simp [floorPush, mindFloor]
      · have hfl := floorPush_eq_of_normal H mindFloor hfree (i := .inr (.inl i)) rfl
          (l := fun _ ↦ 0) continuous_const zero_le rfl (fun _ _ _ _ ↦ le_rfl)
          (fun s hs ↦ by
            rw [nonpos_iff_eq_zero.mp hs]
            simpa [P, hP0] using hx₀p i)
          (fun _ _ _ _ _ ↦ rfl)
        rw [hfl]
        simp
      · simp [floorPush, mindFloor]
      · simp [floorPush, mindFloor]
  have hsol : c.IsSolutionUntil (μ := μ) (T := H) B (.floor mindFloor) x₀ σ' Z :=
    ⟨hZc, hZa, hZm, hsolEq⟩
  have hcut := LipschitzCoeff.IsSolution.isSolutionUntil hW σ'
  have hag := LipschitzCoeff.eq_of_agree_until_of_until hB hσ' hnull (.floor mindFloor) c c
    hsol hcut (.of_forall fun _ _ _ _ ↦ ⟨rfl, rfl⟩)
  filter_upwards [hag] with ω hagω hωS t ht
  have ht' : (t : WithTop ℝ≥0) ≤ σ ω := ht
  have hωS' : ω ∈ Sb := hωS
  rw [← bandPath_of_mem (S := Sb) (X := X) (x₀ := x₀) hωS' ht']
  exact hagω t (by simpa only [σ', A914PrimitiveLaw.bandTime, hωS', ite_true] using ht')

/-- Window exhaustion gives the comparison on the full elapsed phase. -/
theorem native_phase_eq :
    ∀ᵐ ω ∂μ, ‖E.observed.path () 0 ω‖ ≤ R → ∀ t : ℝ≥0, t ≤ H →
      (t : WithTop ℝ≥0) ≤ δ ω →
      (t : WithTop ℝ≥0) ≤ exitTime (E.observed.path ()) R ω →
      E.observed.path () t ω = W t ω := by
  have hall (K : ℕ) : ∀ᵐ ω ∂μ, H ≤ K → ‖E.observed.path () 0 ω‖ ≤ R → ∀ t : ℝ≥0,
      (t : WithTop ℝ≥0) ≤ min (min (min (exitTime (E.observed.path ()) R ω)
        (H : WithTop ℝ≥0)) (δ ω)) ((E.equations.window K).time ω : WithTop ℝ≥0) →
      E.observed.path () t ω = W t ω := by
    by_cases hK : H ≤ K
    · filter_upwards [native_phase_window I hI H U R E hmem floor hinput par hpar hδ hmatch
        hW hnull K hK] with ω h _ using h
    · exact .of_forall fun _ h ↦ absurd h hK
  filter_upwards [ae_all_iff.mpr hall, E.equations.coverage] with ω hω hcov h0 t htH htδ hte
  obtain ⟨K, hK⟩ := hcov H
  have hKH : H ≤ (K : ℝ≥0) := hK.trans ((E.equations.window K).time_le ω)
  exact hω K hKH h0 t (le_min (le_min (le_min hte (WithTop.coe_le_coe.mpr htH)) htδ)
    (WithTop.coe_le_coe.mpr (htH.trans hK)))

end
end MindFormal.A1553NativeStopping
