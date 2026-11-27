import MindFormal.Chapters.Ch05.RetellingOwn
import MindFormal.Run.OwnIntegralParts
set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false
namespace MindFormal.Retelling
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal BigOperators
open ItoFiltration
variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]

/-- The original predictable loading, constructed from the stabilizing
native levels; no arbitrary integrand is supplied. -/
def nativeLoading (E : StateExperiment Ω N n T Λ J)
    (c : CoordinateIndex (Fin N) n T Λ) (j : J) (z : ℝ≥0 × Ω) :=
  limUnder atTop (fun k ↦ E.levelRow k c j z)

theorem nativeLoading_predictable (E : StateExperiment Ω N n T Λ J)
    (c : CoordinateIndex (Fin N) n T Λ) (j : J) :
    StronglyMeasurable[E.ground.filtration.predictable] (nativeLoading E c j) := by
  let : MeasurableSpace (ℝ≥0 × Ω) := E.ground.filtration.predictable
  exact StronglyMeasurable.limUnder (fun k ↦ Lp.stronglyMeasurable (E.levelRow k c j))

theorem nativeLoading_ident (E : StateExperiment Ω N n T Λ J)
    (c : CoordinateIndex (Fin N) n T Λ) (j : J) :
    ∀ᵐ ω ∂E.ground.μ, ∀ᵐ (s : ℝ≥0) ∂MathFin.ItoIntegralCLM.timeMeasure_T E.horizon,
      nativeLoading E c j (s,ω) = E.ownLoading ω s c j := by
  filter_upwards [E.levelRow_own_ae c j,E.eventually_level_survives] with ω hrow hsurv
  obtain ⟨k,hk⟩ := eventually_atTop.mp hsurv
  have ha : ∀ m, ∀ᵐ (s : ℝ≥0) ∂MathFin.ItoIntegralCLM.timeMeasure_T E.horizon,
      k ≤ m → E.levelRow m c j (s,ω) = E.ownLoading ω s c j := by
    intro m
    by_cases hm : k ≤ m
    · exact (hrow m (hk m hm)).mono fun _ h _ ↦ h
    · exact Eventually.of_forall fun _ h ↦ (hm h).elim
  filter_upwards [ae_all_iff.mpr ha] with s hs
  apply Filter.Tendsto.limUnder_eq
  exact tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨k,fun m hm ↦ (hs m hm).symm⟩)

/-- Under precisely predictable finite-interval L² integrability, the
original innovation is a true centered integrable process. No uniform
pointwise amplitude cap is used. -/
theorem native_noise_mean (E : StateExperiment Ω N n T Λ J)
    (c : CoordinateIndex (Fin N) n T Λ)
    (hL2 : ∀ j, MemLp (nativeLoading E c j) 2
      (predMeasure E.ground.filtration E.ground.μ E.horizon)) (t : ℝ≥0) :
    Integrable (fun ω ↦ E.ownPath t ω c) E.ground.μ ∧
      ∫ ω, E.ownPath t ω c ∂E.ground.μ = 0 := by
  have := E.ground.probability
  have hB : BrownianFiltration E.ground.μ E.ground.filtration E.ground.brownian := E.bridge.brownian
  let f := fun j ↦ (hL2 j).toLp (nativeLoading E c j)
  have hf : ∀ j, ∀ᵐ ω ∂E.ground.μ,
      ∀ᵐ (s : ℝ≥0) ∂MathFin.ItoIntegralCLM.timeMeasure_T E.horizon,
        E.ownLoading ω s c j = f j (s,ω) := by
    intro j
    have hcoe : ∀ᵐ ω ∂E.ground.μ,
        ∀ᵐ (s : ℝ≥0) ∂MathFin.ItoIntegralCLM.timeMeasure_T E.horizon,
          f j (s,ω) = nativeLoading E c j (s,ω) := by
      apply ae_ae_of_ae_predMeasure (ℱ := E.ground.filtration) (T := E.horizon)
        (P := fun z ↦ f j z = nativeLoading E c j z)
      · let : MeasurableSpace (ℝ≥0 × Ω) := E.ground.filtration.predictable
        exact (Lp.stronglyMeasurable (f j)).measurableSet_eq_fun (nativeLoading_predictable E c j)
      · exact MemLp.coeFn_toLp (hL2 j)
    filter_upwards [hcoe,nativeLoading_ident E c j] with ω hc hn
    filter_upwards [hc,hn] with s hc hn
    exact hn.symm.trans hc.symm
  have he := (E.ownPath_eq_integral_of_loading c f hf).mono fun _ h ↦ h t
  have hm := itoVecCont_martingale hB E.horizon f
  refine ⟨(hm.integrable t).congr (EventuallyEq.symm he),?_⟩
  rw [integral_congr_ae he]
  have h := hm.setIntegral_eq (show (0 : ℝ≥0) ≤ t from bot_le) MeasurableSet.univ
  simp only [setIntegral_univ] at h
  rw [← h]
  simp only [(itoVecCont_spec hB E.horizon f).2.1,integral_zero]

/-- Necessary conditional stationary balance. Joint finite-interval drift
integrability is the explicit Fubini form of the source's integrability
hypothesis. Stationarity is used only through the two equal expectations.
The original innovation's zero mean is derived above, never postulated. -/
theorem stationary_writer_balance (E : StateExperiment Ω N n T Λ J)
    (i j : Fin N) (t : ℝ≥0) (ht : 0 < t)
    (hL2 : ∀ k, MemLp (nativeLoading E (.inl (i,j)) k) 2
      (predMeasure E.ground.filtration E.ground.μ E.horizon))
    (hstate0 : Integrable (fun ω ↦ (E.supportHistory ω).W 0 i j) E.ground.μ)
    (hstatet : Integrable (fun ω ↦ (E.supportHistory ω).W t i j) E.ground.μ)
    (hstate : (∫ ω, (E.supportHistory ω).W t i j ∂E.ground.μ) =
      ∫ ω, (E.supportHistory ω).W 0 i j ∂E.ground.μ)
    (hdrift : Integrable (fun z : ℝ × Ω ↦
      assembledDrift (E.supportHistory z.2).data ((E.supportHistory z.2).input z.1)
        ((E.supportHistory z.2).pulse z.1) ((E.supportHistory z.2).state z.1) (.inl (i,j)))
      ((volume.restrict (uIoc 0 (t : ℝ))).prod E.ground.μ))
    (hstationary : ∀ s ∈ Icc 0 (t : ℝ),
      (∫ ω, assembledDrift (E.supportHistory ω).data ((E.supportHistory ω).input s)
        ((E.supportHistory ω).pulse s) ((E.supportHistory ω).state s) (.inl (i,j)) ∂E.ground.μ) =
      ∫ ω, assembledDrift (E.supportHistory ω).data ((E.supportHistory ω).input 0)
        ((E.supportHistory ω).pulse 0) ((E.supportHistory ω).state 0) (.inl (i,j)) ∂E.ground.μ) :
    (∫ ω, (E.supportHistory ω).gain 0 *
      writerFactor E.mind.β ((E.supportHistory ω).p 0 j) ((E.supportHistory ω).x 0 i)
        (actualError (E.supportHistory ω) i 0) ((E.supportHistory ω).W 0 i j) ∂E.ground.μ) = 0 := by
  have := E.ground.probability
  let F := fun s ω ↦ assembledDrift (E.supportHistory ω).data ((E.supportHistory ω).input s)
    ((E.supportHistory ω).pulse s) ((E.supportHistory ω).state s) (.inl (i,j))
  have hi : Integrable (fun ω ↦ ∫ s in (0 : ℝ)..(t : ℝ), F s ω) E.ground.μ := by
    simp_rw [intervalIntegral.integral_of_le t.coe_nonneg]
    exact (by simpa only [uIoc_of_le t.coe_nonneg] using hdrift.integral_prod_right)
  have hnoise := native_noise_mean E (.inl (i,j)) hL2 t
  have he : (fun ω ↦ (E.supportHistory ω).W t i j-(E.supportHistory ω).W 0 i j) =ᵐ[E.ground.μ]
      fun ω ↦ (∫ s in (0 : ℝ)..(t : ℝ), F s ω)+E.ownPath t ω (.inl (i,j)) := by
    filter_upwards [physicalBrownian_good_ae E.own.data.toPhysicalNoiseData,E.ownDriver.zero] with ω hω hzero
    have h := physicalGlobal_increment (E.supportHistory ω) (.inl (i,j)) rfl
      (t0 := 0) (t := (t : ℝ)) le_rfl t.coe_nonneg
    have hz : E.ownPath 0 ω (.inl (i,j)) = 0 := congrFun hzero (.inl (i,j))
    simpa only [PhysicalGlobalData.W,mindRelation,E.own_driver_eq hω,hz,
      Real.toNNReal_coe,Real.toNNReal_zero,E.ownDriver.zero,Pi.zero_apply,sub_zero,F] using h
  have hexp := integral_congr_ae he
  rw [integral_sub hstatet hstate0,integral_add hi hnoise.1,hnoise.2,hstate,sub_self,add_zero] at hexp
  have hfub := intervalIntegral_integral_swap (a := 0) (b := (t : ℝ)) (f := F) hdrift
  change (∫ s in (0 : ℝ)..(t : ℝ), ∫ ω, F s ω ∂E.ground.μ) =
    ∫ ω, (∫ s in (0 : ℝ)..(t : ℝ), F s ω) ∂E.ground.μ at hfub
  have hc : (∫ s in (0 : ℝ)..(t : ℝ), ∫ ω, F s ω ∂E.ground.μ) =
      (t : ℝ)*(∫ ω, F 0 ω ∂E.ground.μ) := by
    calc
      _ = ∫ s in (0 : ℝ)..(t : ℝ), (∫ ω, F 0 ω ∂E.ground.μ) := by
        apply intervalIntegral.integral_congr
        intro s hs
        exact hstationary s (by simpa only [uIcc_of_le t.coe_nonneg] using hs)
      _ = _ := by simp
  have hz : (∫ ω, F 0 ω ∂E.ground.μ) = 0 := by
    have heq : (t : ℝ)*(∫ ω, F 0 ω ∂E.ground.μ) = 0 := hc.symm.trans (hfub.trans hexp.symm)
    exact (mul_eq_zero.mp heq).resolve_left (ne_of_gt (show 0 < (t : ℝ) from ht))
  convert hz using 1
  apply integral_congr_ae
  exact Eventually.of_forall fun ω ↦ by
    change (E.supportHistory ω).gain 0 * writerFactor (E.supportHistory ω).data.β _ _ _ _ = _
    simp only [F,writerFactor,actualError,assembledDrift,Sum.elim_inl,
      PhysicalGlobalData.gain,PhysicalGlobalData.p,PhysicalGlobalData.r,
      PhysicalGlobalData.x,PhysicalGlobalData.W]
    ring

end
end MindFormal.Retelling
