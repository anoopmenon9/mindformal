import MindFormal.Run.OwnIntegral
import MindFormal.Tools.SequentialEvents
set_option linter.style.header false

namespace MindFormal.StateExperiment
noncomputable section
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal BigOperators
open ItoFiltration
variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J] (E : StateExperiment Ω N n T Λ J)

/-- A fixed linear functional of the actual own driver's coordinates. -/
def linearNoise (a : CoordinateIndex (Fin N) n T Λ → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  ∑ c, a c * E.ownPath t ω c

/-- Its loading bound, imposed only along the actual own run. Summation
over coordinates precedes squaring and summation over Brownian sources. -/
def LinearLoadingBound (a : CoordinateIndex (Fin N) n T Λ → ℝ)
    (H : ℝ≥0) (σ : ℝ) (ω : Ω) : Prop :=
  ∀ᵐ (s : ℝ≥0) ∂MathFin.ItoIntegralCLM.timeMeasure_T H,
    ∑ j, (∑ c, a c * E.ownLoading ω (s : ℝ) c j) ^ 2 ≤ σ ^ 2

/-- The functional's predictable integrand at an existing truncation level. -/
def levelLinearRow (a : CoordinateIndex (Fin N) n T Λ → ℝ) (k : ℕ) (j : J) :
    Lp ℝ 2 (predMeasure E.ground.filtration E.ground.μ E.horizon) :=
  ∑ c, a c • E.levelRow k c j

theorem levelLinearRow_coe (a : CoordinateIndex (Fin N) n T Λ → ℝ) (k : ℕ) (j : J) :
    ∀ᵐ z ∂predMeasure E.ground.filtration E.ground.μ E.horizon,
      E.levelLinearRow a k j z = ∑ c, a c * E.levelRow k c j z := by
  filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ (fun c ↦ a c • E.levelRow k c j),
    ae_all_iff.mpr fun c ↦ Lp.coeFn_smul (a c) (E.levelRow k c j)] with z h1 h2
  change (∑ c, a c • E.levelRow k c j) z = _
  rw [h1]
  apply Finset.sum_congr rfl
  intro c _
  rw [h2 c, Pi.smul_apply, smul_eq_mul]

/-- Surviving levels identify both the functional driver and its actual
projected loading. Neither equality is assumed by a probability theorem. -/
theorem levelLinear_ident (a : CoordinateIndex (Fin N) n T Λ → ℝ) (k : ℕ) :
    haveI := E.ground.probability
    ∀ᵐ ω ∂E.ground.μ, (E.horizon : WithTop ℝ≥0) ≤ (E.bridge.level k).ownExit ω →
      (∀ t, E.linearNoise a t ω =
        itoVecCont E.ground.brownian E.horizon (E.levelLinearRow a k) t ω) ∧
      ∀ᵐ s ∂MathFin.ItoIntegralCLM.timeMeasure_T E.horizon, ∀ j,
        E.levelLinearRow a k j (s, ω) = ∑ c, a c * E.ownLoading ω s c j := by
  have := E.ground.probability
  have := (E.level k).toNoise.ground.probability
  have hB : BrownianFiltration E.ground.μ E.ground.filtration E.ground.brownian :=
    E.bridge.brownian
  have hc (j : J) : ∀ᵐ ω ∂E.ground.μ,
      ∀ᵐ s ∂MathFin.ItoIntegralCLM.timeMeasure_T E.horizon,
        E.levelLinearRow a k j (s, ω) = ∑ c, a c * E.levelRow k c j (s, ω) := by
    apply ae_ae_of_ae_predMeasure (ℱ := E.ground.filtration)
      (T := E.horizon) (P := fun z ↦ E.levelLinearRow a k j z = ∑ c, a c * E.levelRow k c j z)
    · let : MeasurableSpace (ℝ≥0 × Ω) := E.ground.filtration.predictable
      apply (Lp.stronglyMeasurable (E.levelLinearRow a k j)).measurableSet_eq_fun
      convert (Finset.stronglyMeasurable_sum Finset.univ fun c _ ↦
          (stronglyMeasurable_const (b := a c)).mul
            (Lp.stronglyMeasurable (E.levelRow k c j))) using 1
      ext z
      simp only [Finset.sum_apply, Pi.mul_apply]
    · exact E.levelLinearRow_coe a k j
  filter_upwards [E.ownPath_eq,
    (E.level k).toNoise.noise.toStateNoise.driverPath_ae,
    itoVecCont_linear hB E.horizon (E.levelRow k) a,
    ae_all_iff.mpr hc,
    ae_all_iff.mpr fun c ↦ ae_all_iff.mpr fun j ↦ E.levelRow_own_ae c j]
    with ω hown hdr hlin hcoe hload hk
  refine ⟨?_, ?_⟩
  · intro t
    rw [show E.levelLinearRow a k = (fun j ↦ ∑ c, a c • E.levelRow k c j) from rfl, hlin t]
    apply Finset.sum_congr rfl
    intro c _
    rw [hown k hk t c, hdr t c]
    rfl
  · filter_upwards [ae_all_iff.mpr hcoe,
      ae_all_iff.mpr fun c ↦ ae_all_iff.mpr fun j ↦ hload c j k hk] with s hs hl j
    rw [hs j]
    exact Finset.sum_congr rfl fun c _ ↦ congrArg (fun z : ℝ ↦ a c * z) (hl c j)

/-- The projected-loading tail for any fixed functional, localized to
paths satisfying its loading bound. The stopped bracket bound is used on
each native level and nonexplosion removes the level-exit price. -/
theorem linearNoise_tail (a : CoordinateIndex (Fin N) n T Λ → ℝ)
    {H : ℝ≥0} (hH : H ≤ E.horizon) {allowance σ : ℝ} (ha : 0 < allowance) :
    E.ground.μ.real {ω | (∃ t ≤ H, allowance ≤ |E.linearNoise a t ω|) ∧
      E.LinearLoadingBound a H σ ω} ≤ projectedNoisePrice allowance σ H := by
  have := E.ground.probability
  apply E.probability_le_of_levels
  intro k
  let B : Set Ω := {ω | (∃ t ≤ H, allowance ≤
      |itoVecCont E.ground.brownian E.horizon (E.levelLinearRow a k) t ω|) ∧
    sqIntegral H (fun z j ↦ E.levelLinearRow a k j z) ω ≤ ENNReal.ofReal (σ ^ 2 * H)}
  have hsub : {ω | (∃ t ≤ H, allowance ≤ |E.linearNoise a t ω|) ∧
      E.LinearLoadingBound a H σ ω} ≤ᵐ[E.ground.μ]
      B ∪ {ω | (E.bridge.level k).ownExit ω < E.horizon} := by
    filter_upwards [E.levelLinear_ident a k] with ω hid hmem
    by_cases hk : (E.horizon : WithTop ℝ≥0) ≤ (E.bridge.level k).ownExit ω
    · obtain ⟨he, hl⟩ := hid hk
      left
      refine ⟨?_, sqIntegral_le_of_path _ ω ?_⟩
      · obtain ⟨t, ht, ha⟩ := hmem.1
        exact ⟨t, ht, by rw [← he t]; exact ha⟩
      · have hl' := ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc_right hH) hl
        filter_upwards [hl', hmem.2] with s hs hb
        simpa only [hs] using hb
    · exact Or.inr (not_le.mp hk)
  refine (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hsub)).trans
    ((measureReal_union_le _ _).trans ?_)
  exact add_le_add (itoVecCont_bracket_tail E.bridge.brownian hH (E.levelLinearRow a k) ha) le_rfl

/-- The simultaneous certificate for any finite collection of fixed
driver functionals. Only their projected loading prices are summed; an
enclosure failure is paid once. Loading holds remain local to the actual
path, with zero loading free and with no independence assumption. -/
theorem linear_allowance_event {K : Type*} [Fintype K]
    (a : K → CoordinateIndex (Fin N) n T Λ → ℝ) {H : ℝ≥0} (hH : H ≤ E.horizon)
    (allowance σ : K → ℝ) (ha : ∀ k, 0 < allowance k)
    (enclosure : Set Ω) (hm : MeasurableSet enclosure) {ε : ℝ}
    (he : 1 - ε ≤ E.ground.μ.real enclosure) :
    ∃ good : Set Ω, MeasurableSet good ∧ good ⊆ enclosure ∧
      (∀ ω ∈ good, E.own.data.toPhysicalNoiseData.Good ω) ∧
      1 - min 1 (ε + ∑ k, projectedNoisePrice (allowance k) (σ k) H) ≤ E.ground.μ.real good ∧
      ∀ ω ∈ good, ∀ k, E.LinearLoadingBound (a k) H (σ k) ω → ∀ t ≤ H,
        |∑ c, a k c * (E.own.data.toPhysicalNoiseData.globalData ω).driver t c| < allowance k := by
  have := E.ground.probability
  let bad (k : K) : Set Ω := {ω | (∃ t ≤ H, allowance k ≤ |E.linearNoise (a k) t ω|) ∧
    E.LinearLoadingBound (a k) H (σ k) ω}
  obtain ⟨good, hgm, hge, hgq, hmass⟩ := finite_certificate_event E.ground.μ enclosure hm he bad
    (fun k ↦ projectedNoisePrice (allowance k) (σ k) H)
    (fun k ↦ E.linearNoise_tail (a k) hH (ha k))
    (physicalBrownian_good_ae E.own.data.toPhysicalNoiseData)
  refine ⟨good, hgm, hge, fun ω hω ↦ (hgq ω hω).1, hmass, ?_⟩
  intro ω hω k hload t ht
  have hgood := (hgq ω hω).1
  simp only [E.own_driver_eq hgood]
  change |E.linearNoise (a k) t ω| < allowance k
  by_contra hn
  exact (hgq ω hω).2 k ⟨⟨t,ht,le_of_not_gt hn⟩,hload⟩

end
end MindFormal.StateExperiment
