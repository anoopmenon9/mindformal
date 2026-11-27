import MindFormal.Tools.A735HeldSurvival.Killed
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

/-! G21, RT1.6's evaluated passage law. For the held reflected path from rest
at requirement `c > 0`: the hit is almost surely finite, its Laplace transform
is `E[e^{-χτ}] = 1/𝒰_χ(c)` for every `χ > 0` (so `𝒰_χ(c) ≥ 1`), and its
survival function has Laplace transform `(1 - 1/𝒰_χ(c))/χ`, i.e. it is the
printed inverse Laplace transform. -/

namespace MindFormal.A735HeldSurvival
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter GroupsWorld ItoFiltration
open MindFormal.A699Shared
open scoped NNReal ENNReal Topology

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : Unit → ℝ≥0 → Ω → ℝ}

/-- The first closed hit of requirement `c` by the held path; `⊤` is no arrival. -/
def heldHit (ν : ℝ≥0) (T ς : ℝ) (B : Unit → ℝ≥0 → Ω → ℝ)
    (hc : ∀ ω, Continuous fun t ↦ B () t ω) (c : ℝ) : Ω → WithTop ℝ≥0 :=
  levelHit (heldGlobal ν T ς B hc) c

/-- The real passage time; zero on the no-arrival event, which is null. -/
def heldTime (ν : ℝ≥0) (T ς : ℝ) (B : Unit → ℝ≥0 → Ω → ℝ)
    (hc : ∀ ω, Continuous fun t ↦ B () t ω) (c : ℝ) (ω : Ω) : ℝ :=
  (((heldHit ν T ς B hc c ω).untopD 0 : ℝ≥0) : ℝ)

/-- RT1.6's survival function `S(t) = P(τ > t)` of the held comparison. -/
def heldSurvival (μ : Measure Ω) (ν : ℝ≥0) (T ς : ℝ) (B : Unit → ℝ≥0 → Ω → ℝ)
    (hc : ∀ ω, Continuous fun t ↦ B () t ω) (c : ℝ) (t : ℝ) : ℝ :=
  μ.real {ω | t < heldTime ν T ς B hc c ω}

section
variable (hB : BrownianFiltration μ ℱ B) (hc : ∀ ω, Continuous fun t ↦ B () t ω)
  (ν : ℝ≥0) (T ς : ℝ)
include hB

omit [IsProbabilityMeasure μ] in
theorem heldGlobal_adapted : StronglyAdapted ℱ (heldGlobal ν T ς B hc) :=
  globalScalar_adapted ℱ ν T 0 _ (fun ω ↦ (hc ω).const_mul ς)
    (fun t ↦ stronglyMeasurable_const.mul ((hB.adapted ()) t))

omit hB mΩ [IsProbabilityMeasure μ] in
theorem heldGlobal_continuous (ω : Ω) : Continuous fun t ↦ heldGlobal ν T ς B hc t ω :=
  globalScalar_continuous ν T le_rfl _ ((hc ω).const_mul ς)

omit [IsProbabilityMeasure μ] in
theorem heldHit_measurable (c : ℝ) : Measurable (heldHit ν T ς B hc c) :=
  (isStoppingTime_levelHit (heldGlobal_adapted hB hc ν T ς)
    (heldGlobal_continuous hc ν T ς) c).measurable'

omit [IsProbabilityMeasure μ] in
theorem heldTime_measurable (c : ℝ) : Measurable (heldTime ν T ς B hc c) :=
  NNReal.continuous_coe.measurable.comp ((heldHit_measurable hB hc ν T ς c).untopD 0)

omit [IsProbabilityMeasure μ] in
theorem heldKilled_measurable (c : ℝ) (H : ℝ≥0) :
    Measurable fun ω ↦ heldGlobal ν T ς B hc
      (cappedLevelHit (heldGlobal ν T ς B hc) c H ω) ω := by
  let X := heldGlobal ν T ς B hc
  have hτ := isStoppingTime_cappedLevelHit (heldGlobal_adapted hB hc ν T ς)
    (heldGlobal_continuous hc ν T ς) c H
  have hs := ((heldGlobal_adapted hB hc ν T ς).stoppedProcess
    (heldGlobal_continuous hc ν T ς) hτ H).mono (ℱ.le H)
  have he : (fun ω ↦ X (cappedLevelHit X c H ω) ω) =
      stoppedProcess X (fun ω ↦ (cappedLevelHit X c H ω : WithTop ℝ≥0)) H := by
    funext ω
    simp only [stoppedProcess, ← WithTop.coe_min]
    rw [min_eq_right (cappedLevelHit_le X c H ω)]
    rfl
  rw [he]
  exact hs.measurable
end

set_option maxHeartbeats 1000000 in
-- Dominated convergence over the stopped horizons carries the full test bounds.
/-- RT1.6's Laplace identity on the arrival event, derived from the killed
moments on every horizon by dominated convergence. -/
theorem held_laplace_arrival (hB : BrownianFiltration μ ℱ B)
    (hc : ∀ ω, Continuous fun t ↦ B () t ω) (ν : ℝ≥0) (T : ℝ) {ς χ c : ℝ}
    (hς : ς ≠ 0) (hχ : 0 < χ) (hcpos : 0 < c) :
    passageU ν T ς χ c *
      (∫ ω in {ω | heldHit ν T ς B hc c ω ≠ ⊤}, Real.exp (-χ * heldTime ν T ς B hc c ω) ∂μ) =
        1 := by
  let X := heldGlobal ν T ς B hc
  let f := passageU ν T ς χ
  have hν : (0 : ℝ) ≤ ν := ν.coe_nonneg
  have hf : ContDiff ℝ 2 f := passageU_contDiff hν hς
  obtain ⟨Df, hDf⟩ := isCompact_Icc.exists_bound_of_continuousOn hf.continuous.continuousOn
    (s := Icc (0 : ℝ) c)
  have hXc := heldGlobal_continuous hc ν T ς
  have hX0 (ω : Ω) : X 0 ω = 0 := globalScalar_zero ν T le_rfl _ ((hc ω).const_mul ς)
  have hXn (t : ℝ≥0) (ω : Ω) : 0 ≤ X t ω := globalScalar_nonneg ν T le_rfl _ _ t
  let F : ℕ → Ω → ℝ := fun n ω ↦ Real.exp (-χ * cappedLevelHit X c n ω) *
    f (X (cappedLevelHit X c n ω) ω)
  let S := {ω | heldHit ν T ς B hc c ω ≠ ⊤}
  have hSm : MeasurableSet S :=
    (heldHit_measurable hB hc ν T ς c) (measurableSet_singleton ⊤).compl
  let G : Ω → ℝ := S.indicator fun ω ↦ Real.exp (-χ * heldTime ν T ς B hc c ω) * f c
  have hrange (n : ℕ) (ω : Ω) : X (cappedLevelHit X c n ω) ω ∈ Icc 0 c :=
    ⟨hXn _ ω, cappedLevelHit_before_le (hXc ω) ((hX0 ω).trans_le hcpos.le) le_rfl⟩
  have hFm (n : ℕ) : AEStronglyMeasurable (F n) μ := by
    have hτ := isStoppingTime_cappedLevelHit (heldGlobal_adapted hB hc ν T ς) hXc c n
    have hτm : Measurable fun ω ↦ cappedLevelHit X c n ω := by
      simpa only [WithTop.untopD_coe] using hτ.measurable'.untopD 0
    exact (((Real.continuous_exp.measurable.comp
      (measurable_const.mul (NNReal.continuous_coe.measurable.comp hτm))).mul
        (hf.continuous.measurable.comp
          (heldKilled_measurable hB hc ν T ς c n)))).aestronglyMeasurable
  have hbound (n : ℕ) : ∀ᵐ ω ∂μ, ‖F n ω‖ ≤ |Df| := Eventually.of_forall fun ω ↦ by
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    have h1 : Real.exp (-χ * cappedLevelHit X c n ω) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [(cappedLevelHit X c n ω).coe_nonneg])
    have h2 : |f (X (cappedLevelHit X c n ω) ω)| ≤ |Df| := by
      have := hDf _ (hrange n ω)
      rw [Real.norm_eq_abs] at this
      exact this.trans (le_abs_self _)
    calc _ ≤ 1 * |Df| := mul_le_mul h1 h2 (abs_nonneg _) zero_le_one
      _ = |Df| := one_mul _
  have hlim : ∀ᵐ ω ∂μ, Tendsto (fun n ↦ F n ω) atTop (𝓝 (G ω)) := by
    refine Eventually.of_forall fun ω ↦ ?_
    by_cases hω : heldHit ν T ς B hc c ω = ⊤
    · have hG : G ω = 0 := indicator_of_notMem (by simpa [S] using hω) _
      rw [hG]
      have hcap (n : ℕ) : cappedLevelHit X c n ω = n := by
        apply WithTop.coe_injective
        rw [coe_cappedLevelHit]
        change min (heldHit ν T ς B hc c ω) _ = _
        rw [hω, min_eq_right le_top]
      have hb (n : ℕ) : |F n ω| ≤ Real.exp (-χ * n) * |Df| := by
        dsimp only [F]
        rw [abs_mul, abs_of_pos (Real.exp_pos _), hcap n]
        apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
        have := hDf _ (hrange n ω)
        rw [Real.norm_eq_abs, hcap n] at this
        exact this.trans (le_abs_self _)
      have ht : Tendsto (fun n : ℕ ↦ Real.exp (-χ * n) * |Df|) atTop (𝓝 0) := by
        have h1 : Tendsto (fun n : ℕ ↦ -χ * (n : ℝ)) atTop atBot :=
          (tendsto_natCast_atTop_atTop).const_mul_atTop_of_neg (by linarith)
        have h2 := (Real.tendsto_exp_atBot.comp h1).mul_const |Df|
        rw [zero_mul] at h2
        exact h2
      exact squeeze_zero_norm (fun n ↦ by rw [Real.norm_eq_abs]; exact hb n) ht
    · obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.mp hω
      have hG : G ω = Real.exp (-χ * t) * f c := by
        have hm : ω ∈ S := hω
        simp only [G, indicator_of_mem hm, heldTime, ← ht, WithTop.untopD_coe]
      rw [hG]
      apply tendsto_const_nhds.congr'
      obtain ⟨N, hN⟩ := exists_nat_ge (t : ℝ)
      filter_upwards [eventually_ge_atTop N] with n hn
      have hcap : cappedLevelHit X c n ω = t := by
        apply WithTop.coe_injective
        rw [coe_cappedLevelHit]
        change min (heldHit ν T ς B hc c ω) _ = _
        have htn : t ≤ (n : ℝ≥0) := by
          have : (t : ℝ) ≤ n := hN.trans (by exact_mod_cast hn)
          exact_mod_cast this
        rw [← ht, min_eq_left (WithTop.coe_le_coe.mpr htn)]
      have hcontact : X t ω = c :=
        levelHit_contact (hXc ω) ((hX0 ω).trans_le hcpos.le) ht.symm
      simp only [F, hcap, hcontact]
  have hT := tendsto_integral_of_dominated_convergence (fun _ ↦ |Df|) hFm
    (integrable_const _) hbound hlim
  have hone (n : ℕ) : ∫ ω, F n ω ∂μ = 1 := held_killed_laplace hB hc n ν T hς hχ hcpos
  simp only [hone] at hT
  have hG1 : ∫ ω, G ω ∂μ = 1 := tendsto_nhds_unique hT tendsto_const_nhds
  rw [integral_indicator hSm, integral_mul_const] at hG1
  linarith [hG1]

end
end MindFormal.A735HeldSurvival
