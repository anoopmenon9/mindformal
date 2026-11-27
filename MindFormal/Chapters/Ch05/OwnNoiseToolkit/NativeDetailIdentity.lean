import MindFormal.Chapters.Ch05.OwnNoiseToolkit.NativeFactorAll
import MindFormal.Chapters.Ch05.RetellingBounds
set_option linter.style.header false

/-! The original F2.2--3 contrast, with its adapted forward stochastic
integral constructed from jointly localized original loading rows. -/
namespace MindFormal.Retelling
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal BigOperators
open ItoFiltration OwnNoiseToolkit StateExperiment

variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]

/-- The local Itô integral is constructed from the original common-source
L² integrals. Uniform eventual equality, proved below, removes every level. -/
def detailIto (E : StateExperiment Ω N n T Λ J) (d b c : Fin N)
    (t : ℝ≥0) (ω : Ω) : ℝ := by
  letI := E.ground.probability
  exact limUnder atTop (fun k : ℕ ↦ itoVecCont E.ground.brownian E.horizon
    (E.nativeAllWeightedRow (detailFunctional d b c) d c (k+2)
      (by exact_mod_cast (show (1 : ℕ) ≤ k+2 by omega))) t ω)

/-- The exposure and the original innovations identify the constructed
integral simultaneously at every time, on one probability-one event. -/
theorem detailIto_parts (E : StateExperiment Ω N n T Λ J) (d b c : Fin N) :
    ∀ᵐ ω ∂E.ground.μ, ∀ t ≤ E.horizon,
      detailIto E d b c t ω =
        integratedLossFactor (detailLoss (E.supportHistory ω) d c) t *
          detailNoise (E.supportHistory ω) d b c t -
          ∫ s in (0 : ℝ)..(t : ℝ), detailNoise (E.supportHistory ω) d b c s *
            (detailLoss (E.supportHistory ω) d c s *
              integratedLossFactor (detailLoss (E.supportHistory ω) d c) s) := by
  have := E.ground.probability
  filter_upwards [E.nativeAllWeightedRow_remove (detailFunctional d b c) d c,
    E.nativeDetailNoise_integral_rep d b c] with ω hr hn t ht
  have he : ∀ᶠ k : ℕ in atTop,
      itoVecCont E.ground.brownian E.horizon
        (E.nativeAllWeightedRow (detailFunctional d b c) d c (k+2)
          (by exact_mod_cast (show (1 : ℕ) ≤ k+2 by omega))) t ω =
        integratedLossFactor (detailLoss (E.supportHistory ω) d c) t *
          detailNoise (E.supportHistory ω) d b c t -
          ∫ s in (0 : ℝ)..(t : ℝ), detailNoise (E.supportHistory ω) d b c s *
            (detailLoss (E.supportHistory ω) d c s *
              integratedLossFactor (detailLoss (E.supportHistory ω) d c) s) := by
    filter_upwards [hr] with k hk
    have h := hk t ht
    have hnt : E.linearNoise (detailFunctional d b c) t ω =
        detailNoise (E.supportHistory ω) d b c t := by
      simpa only [Real.toNNReal_coe] using hn t
    rw [hnt] at h
    simp_rw [hn] at h
    exact h
  exact (tendsto_const_nhds.congr' (Filter.EventuallyEq.symm he)).limUnder_eq

/-- The same eventual level works for all times in the finite run. This
is stronger than separate convergence at each deterministic endpoint. -/
theorem detailIto_localized (E : StateExperiment Ω N n T Λ J) (d b c : Fin N) :
    haveI := E.ground.probability
    ∀ᵐ ω ∂E.ground.μ, ∀ᶠ k : ℕ in atTop, ∀ t ≤ E.horizon,
      itoVecCont E.ground.brownian E.horizon
        (E.nativeAllWeightedRow (detailFunctional d b c) d c (k+2)
          (by exact_mod_cast (show (1 : ℕ) ≤ k+2 by omega))) t ω =
        detailIto E d b c t ω := by
  have := E.ground.probability
  filter_upwards [E.nativeAllWeightedRow_remove (detailFunctional d b c) d c,
    E.nativeDetailNoise_integral_rep d b c, detailIto_parts E d b c]
      with ω hr hn hp
  filter_upwards [hr] with k hk t ht
  have h := hk t ht
  have hnt : E.linearNoise (detailFunctional d b c) t ω =
      detailNoise (E.supportHistory ω) d b c t := by
    simpa only [Real.toNNReal_coe] using hn t
  rw [hnt] at h
  simp_rw [hn] at h
  exact h.trans (hp t ht).symm

/-- Adaptation of the constructed integral follows from the original
adapted continuous L² versions and the pointwise limit construction. -/
theorem detailIto_adapted (E : StateExperiment Ω N n T Λ J) (d b c : Fin N) :
    StronglyAdapted E.ground.filtration (detailIto E d b c) := by
  have := E.ground.probability
  intro t
  have hB : BrownianFiltration E.ground.μ E.ground.filtration E.ground.brownian :=
    E.bridge.brownian
  have hm (k : ℕ) : StronglyMeasurable[E.ground.filtration t]
      (fun ω ↦ itoVecCont E.ground.brownian E.horizon
        (E.nativeAllWeightedRow (detailFunctional d b c) d c (k+2)
          (by exact_mod_cast (show (1 : ℕ) ≤ k+2 by omega))) t ω) :=
    (itoVecCont_spec hB E.horizon
      (E.nativeAllWeightedRow (detailFunctional d b c) d c (k+2)
        (by exact_mod_cast (show (1 : ℕ) ≤ k+2 by omega)))).2.2.1 t
  let : MeasurableSpace Ω := E.ground.filtration t
  exact StronglyMeasurable.limUnder hm

theorem detailIto_min (E : StateExperiment Ω N n T Λ J) (d b c : Fin N)
    (t : ℝ≥0) (ω : Ω) :
    detailIto E d b c (min t E.horizon) ω = detailIto E d b c t ω := by
  simp only [detailIto, itoVecCont_min]

/-- Continuity is inherited from one surviving continuous integral version
on the same uniform event; no exceptional event is selected at each time. -/
theorem detailIto_continuous (E : StateExperiment Ω N n T Λ J) (d b c : Fin N) :
    ∀ᵐ ω ∂E.ground.μ, Continuous (fun t ↦ detailIto E d b c t ω) := by
  have := E.ground.probability
  have hB : BrownianFiltration E.ground.μ E.ground.filtration E.ground.brownian :=
    E.bridge.brownian
  filter_upwards [detailIto_localized E d b c,
    ae_all_iff.mpr fun k : ℕ ↦
      (itoVecCont_spec hB E.horizon
        (E.nativeAllWeightedRow (detailFunctional d b c) d c (k+2)
          (by exact_mod_cast (show (1 : ℕ) ≤ k+2 by omega)))).1] with ω hl hc
  obtain ⟨k, hk⟩ := hl.exists
  have he : (fun t ↦ detailIto E d b c t ω) =
      fun t ↦ itoVecCont E.ground.brownian E.horizon
        (E.nativeAllWeightedRow (detailFunctional d b c) d c (k+2)
          (by exact_mod_cast (show (1 : ℕ) ≤ k+2 by omega))) t ω := by
    funext t
    calc
      detailIto E d b c t ω = detailIto E d b c (min t E.horizon) ω :=
        (detailIto_min E d b c t ω).symm
      _ = _ := (hk (min t E.horizon) (min_le_right _ _)).symm.trans
        (itoVecCont_min E.horizon _ t ω)
  rw [he]
  exact hc k

/-- F2.3 before stochastic identification, in precisely the source's
forward-factor notation. No endpoint factor is taken out of an expectation. -/
theorem detail_forward_parts (G : PhysicalGlobalData N n T Λ) (d b c : Fin N)
    {t : ℝ} (ht : 0 ≤ t) :
    detail G d b c t = doseRetention (detailLoss G d c) t *
      (detail G d b c 0 +
        (∫ s in (0 : ℝ)..t,
          integratedLossFactor (detailLoss G d c) s * detailForcing G d b c s) +
        (integratedLossFactor (detailLoss G d c) t * detailNoise G d b c t -
          ∫ s in (0 : ℝ)..t, detailNoise G d b c s *
            (detailLoss G d c s * integratedLossFactor (detailLoss G d c) s))) := by
  have h := linear_variation (W0 := detail G d b c 0) ht
    (detail G d b c) (detailNoise G d b c)
    (detailLoss G d c) (detailForcing G d b c)
    (detailLoss_integrable G d c ht) (detailForcing_integrable G d b c ht)
    (detail_continuous G d b c) (detailNoise_continuous G d b c) (by
      intro s hs
      have he := detail_increment G d b c le_rfl hs.1
      have hz : detailNoise G d b c 0 = 0 := by simp [detailNoise, G.driver_zero]
      rw [hz] at he
      linarith)
  change detail G d b c t = doseRetention (detailLoss G d c) t *
    (detail G d b c 0 +
      (∫ s in (0 : ℝ)..t,
        integratedLossFactor (detailLoss G d c) s * detailForcing G d b c s) +
      (integratedLossFactor (detailLoss G d c) t * detailNoise G d b c t -
        ∫ s in (0 : ℝ)..t,
          integratedLossFactor (detailLoss G d c) s * detailLoss G d c s *
            detailNoise G d b c s)) at h
  have hI : (∫ s in (0 : ℝ)..t,
      integratedLossFactor (detailLoss G d c) s * detailLoss G d c s *
        detailNoise G d b c s) =
      ∫ s in (0 : ℝ)..t, detailNoise G d b c s *
        (detailLoss G d c s * integratedLossFactor (detailLoss G d c) s) := by
    apply intervalIntegral.integral_congr
    intro s _
    dsimp only
    ring
  rwa [hI] at h

/-- Complete F2.3 with the genuinely constructed adapted integral of the
original relation-innovation difference, for every time of the finite run. -/
theorem detail_native_solution (E : StateExperiment Ω N n T Λ J) (d b c : Fin N) :
    ∀ᵐ ω ∂E.ground.μ, ∀ t ≤ E.horizon,
      detail (E.supportHistory ω) d b c t =
        doseRetention (detailLoss (E.supportHistory ω) d c) t *
          (detail (E.supportHistory ω) d b c 0 +
            (∫ s in (0 : ℝ)..(t : ℝ),
              integratedLossFactor (detailLoss (E.supportHistory ω) d c) s *
                detailForcing (E.supportHistory ω) d b c s) + detailIto E d b c t ω) := by
  filter_upwards [detailIto_parts E d b c] with ω hp t ht
  rw [hp t ht]
  exact detail_forward_parts _ d b c t.coe_nonneg

/-- The source's noise bill: the adapted integral times its realized
endpoint retention is bounded pathwise, without a mean-zero endpoint claim. -/
theorem detail_native_noise_bound (E : StateExperiment Ω N n T Λ J) (d b c : Fin N) :
    ∀ᵐ ω ∂E.ground.μ, ∀ t ≤ E.horizon, ∀ noise : ℝ,
      (∀ s ∈ Icc (0 : ℝ) t, |detailNoise (E.supportHistory ω) d b c s| ≤ noise) →
      |doseRetention (detailLoss (E.supportHistory ω) d c) t *
        detailIto E d b c t ω| ≤ 2 * noise := by
  filter_upwards [detailIto_parts E d b c] with ω hp t ht noise hn
  let G := E.supportHistory ω
  have hb := damped_noise_bound t.coe_nonneg (detailLoss_integrable G d c t.coe_nonneg)
    (fun s _ ↦ own_detailLoss_nonneg E ω d c s)
    (detailNoise_continuous G d b c).continuousOn
    (by simpa only [Real.norm_eq_abs] using hn)
  have hi : doseRetention (detailLoss G d c) t *
      integratedLossFactor (detailLoss G d c) t = 1 := by
    unfold doseRetention integratedLossFactor integratedLoss
    rw [← Real.exp_add]
    simp
  have hI : doseRetention (detailLoss G d c) t *
      (∫ s in (0 : ℝ)..(t : ℝ), detailNoise G d b c s *
        (detailLoss G d c s * integratedLossFactor (detailLoss G d c) s)) =
      ∫ s in (0 : ℝ)..(t : ℝ),
        (doseKernel (detailLoss G d c) t s * detailLoss G d c s) *
          detailNoise G d b c s := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro s _
    dsimp only [doseRetention, doseKernel, integratedLossFactor, integratedLoss]
    rw [Real.exp_add]
    ring
  have he : doseRetention (detailLoss G d c) t * detailIto E d b c t ω =
      detailNoise G d b c t -
        ∫ s in (0 : ℝ)..(t : ℝ),
          (doseKernel (detailLoss G d c) t s * detailLoss G d c s) *
            detailNoise G d b c s := by
    rw [hp t ht, mul_sub, ← mul_assoc, hi, one_mul, hI]
  rw [he]
  have hn0 : 0 ≤ noise := (abs_nonneg _).trans (hn 0 ⟨le_rfl, t.coe_nonneg⟩)
  have hret : 0 ≤ doseRetention (detailLoss G d c) t := (Real.exp_pos _).le
  simp only [smul_eq_mul, Real.norm_eq_abs] at hb
  exact hb.trans (by nlinarith [mul_nonneg hret hn0])

end
end MindFormal.Retelling
