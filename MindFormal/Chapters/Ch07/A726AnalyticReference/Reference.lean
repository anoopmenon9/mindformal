import MindFormal.Run.A726AnalyticReference.Cohort
import MindTag

set_option linter.style.header false
set_option linter.style.longLine false

namespace MindFormal.A726AnalyticReference
noncomputable section
open Set MeasureTheory Finset
open scoped NNReal
attribute [local instance] Classical.propDecidable

variable {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]

/-- 12.29.9, (RC9.9)–(RC9.10), paragraph 6: the analytic native-release corner, every mechanism
retained. P: any admitted mind with finite contents, value elements, horizons and traces, run
noise-free (zero additive driver) on EQUATIONS' complete I–III/D4 field with both II writers,
vector III, surprise gain, D4 and minimal activity reflection, its own native IV/V clocks and its
received input read from its own action record. H (the corner, `AnalyticCorner`): finitely many
blocks from 0 to H; on each, the complete field at the listed input and native mode is the patch's
absolutely convergent series on the real polydisc, with RC9.9's certificate (radii 2R, 2R_s,
norm K, state Lipschitz L, 2RK < R_s, 2RL < 1), a block shorter than 2R, input and mode continuous;
the first center is the start and each next one the carried endpoint; every listed release (the
k-th at k pauses) fires with an eligible winner of largest score and fixed priority on the
evaluated state; after the listed events no content qualifies. C (RC9.9): the mind's own coupled
reference has exactly the listed native records and is on each block the evaluated series
Σ s_m (t - τ_ℓ)^m with s₀ the center and s_{m+1} the finite recursion of RC9.9; it converges for |w| < 2R, solves the field's
equation there within |w|K of the center, ‖s_m‖ ≤ 2RK/(2R)^m and the remainder after degree m is at
most 2RK(|w|/2R)^{m+1}/(1-|w|/2R). C (RC9.10): for a cohort differing only in a uniform awareness
threshold α ∈ [α_lo, α_hi] of EQUATIONS' IV reads, each member in the corner, every member has the
same evaluated reference and records; if the computed target is at least the target activity
through the cue test [t*, t* + H], that activity is nondecreasing, member α recalls (reaches α at
least once in the test, onset included) exactly when α ≤ x̄_i^end, and the cohort average is
[(x̄_i^end - α_lo)/(α_hi - α_lo)]_{[0,1]}. Analyticity of the field and the release firing are the
corner's printed conditions; the solution's analyticity, its coefficients and the native records
are proved. Steps: none. -/
@[clause "12.29" 9]
theorem result_12_29_9_L726 :
    (∀ {H : ℝ} (D : PhysicalCouplingData H N n T Λ) (C : CornerData N n T Λ),
      D.driver = 0 → AnalyticCorner D C →
      D.coupledHistory = C.clocks D.pause D.pause_pos ∧
      (∀ t ∈ Icc 0 H, (physicalPathValue D.coupledPath).IccExtend D.horizon_nonneg t = C.path t) ∧
      ∀ ℓ < C.blocks,
        (∀ t ∈ Icc (C.time ℓ) (C.time (ℓ + 1)),
          (physicalPathValue D.coupledPath).IccExtend D.horizon_nonneg t =
            seriesPath (C.coeff ℓ) (C.centre ℓ) (t - C.time ℓ)) ∧
        seriesCoeff (C.coeff ℓ) (C.centre ℓ) 0 = C.centre ℓ ∧
        (∀ m l, seriesCoeff (C.coeff ℓ) (C.centre ℓ) (m + 1) l = ((m : ℝ) + 1)⁻¹ *
          ∑ j ∈ range (m + 1), ∑ e ∈ lowIndices (m - j), C.coeff ℓ j e l *
            (∏ h, truncPoly (fun p ↦ seriesCoeff (C.coeff ℓ) (C.centre ℓ) p h) m ^ e h).coeff (m - j)) ∧
        (∀ m, 1 ≤ m → ‖seriesCoeff (C.coeff ℓ) (C.centre ℓ) m‖ ≤
          2 * C.R ℓ * C.K ℓ / (2 * C.R ℓ) ^ m) ∧
        (∀ w : ℝ, |w| < 2 * C.R ℓ → HasSum (fun m ↦ w ^ m • seriesCoeff (C.coeff ℓ) (C.centre ℓ) m)
          (seriesPath (C.coeff ℓ) (C.centre ℓ) w)) ∧
        (∀ w : ℝ, |w| < 2 * C.R ℓ →
          ‖seriesPath (C.coeff ℓ) (C.centre ℓ) w - C.centre ℓ‖ ≤ |w| * C.K ℓ) ∧
        (∀ w : ℝ, |w| < 2 * C.R ℓ → ∀ m, ‖seriesPath (C.coeff ℓ) (C.centre ℓ) w -
            ∑ k ∈ range (m + 1), w ^ k • seriesCoeff (C.coeff ℓ) (C.centre ℓ) k‖ ≤
          2 * C.R ℓ * C.K ℓ * (|w| / (2 * C.R ℓ)) ^ (m + 1) / (1 - |w| / (2 * C.R ℓ))) ∧
        (∀ w : ℝ, |w| < 2 * C.R ℓ → HasDerivAt (seriesPath (C.coeff ℓ) (C.centre ℓ))
          (realField (C.coeff ℓ) (C.centre ℓ) w (seriesPath (C.coeff ℓ) (C.centre ℓ) w)) w)) ∧
    (∀ {H : ℝ} (D : PhysicalCouplingData H N n T Λ) (Rd : PhysicalNativeReads N n T)
      (C : CornerData N n T Λ) (lo hi : ℝ) (i : Fin N) (ts Ht : ℝ),
      D.driver = 0 → lo < hi → (∀ α ∈ Icc lo hi, AnalyticCorner (cohortMember D Rd α) C) →
      0 ≤ ts → 0 ≤ Ht → ts + Ht ≤ H →
      (∀ t ∈ Icc ts (ts + Ht), mindActivity (C.path t) i ≤
        normalizedTarget D.data.activity.σ D.data.activity.g
          (assembledInputs D.data (D.world.input (C.clocks D.pause D.pause_pos false).val t)
            (historyPulse (D.pause true) (C.clocks D.pause D.pause_pos true).val t) (C.path t)) i) →
      (∀ α ∈ Icc lo hi, (cohortMember D Rd α).coupledHistory = C.clocks D.pause D.pause_pos ∧
        ∀ t ∈ Icc 0 H, (physicalPathValue (cohortMember D Rd α).coupledPath).IccExtend
          D.horizon_nonneg t = C.path t) ∧
      MonotoneOn (fun t ↦ mindActivity (C.path t) i) (Icc ts (ts + Ht)) ∧
      (∀ α ∈ Icc lo hi, (∃ t ∈ Icc ts (ts + Ht), α ≤ mindActivity
          ((physicalPathValue (cohortMember D Rd α).coupledPath).IccExtend D.horizon_nonneg t) i) ↔
        α ≤ mindActivity (C.path (ts + Ht)) i) ∧
      volume.real {α | α ∈ Icc lo hi ∧ ∃ t ∈ Icc ts (ts + Ht), α ≤ mindActivity
          ((physicalPathValue (cohortMember D Rd α).coupledPath).IccExtend D.horizon_nonneg t) i} /
          (hi - lo) =
        max 0 (min 1 ((mindActivity (C.path (ts + Ht)) i - lo) / (hi - lo)))) := by
  refine ⟨fun D C hD hC ↦ ?_, fun D Rd C lo hi i ts Ht hD hlohi hC hts hHt htest htarget ↦
    cohort_reference hD Rd hlohi hC i hts hHt htest htarget⟩
  obtain ⟨hh, hblock, hpath⟩ := corner_reference hD hC
  exact ⟨hh, hpath, fun ℓ hℓ ↦ ⟨hblock ℓ hℓ, seriesCoeff_zero _ _, seriesCoeff_succ _ _,
    analytic_patch (hC.certificate ℓ hℓ) |>.1, (analytic_patch (hC.certificate ℓ hℓ)).2.1, (analytic_patch (hC.certificate ℓ hℓ)).2.2.2.1,
    (analytic_patch (hC.certificate ℓ hℓ)).2.2.2.2.1, (analytic_patch (hC.certificate ℓ hℓ)).2.2.2.2.2⟩⟩

/-- 12.30.4, (RC10.4), paragraph 3: the analytic series of the reference and its convergence,
every mechanism retained, re-deriving RC9's series method for the act event. P: any admitted mind
with finite contents, value elements, horizons and traces, run noise-free (zero additive driver) on
EQUATIONS' complete I–III/D4 field with both writers, every value element, surprise gain, D4 and
minimal activity reflection, its own native IV/V clocks and its received input read from its own
action record. This covers the complete preparation and, as a mind of its own whose action clock
lists no new act, the auxiliary pre-act test continuation with the input D10 specifies on the past
record. H (`AnalyticCorner`): finitely many patches from 0 to H, each with the complete field at the
listed input and native mode equal to its absolutely convergent series on the real polydisc, the
holomorphic bound K and state Lipschitz L on |w| ≤ 2R, ‖s - s⁰‖ ≤ 2R_s, 2RK < R_s, 2RL < 1, a patch
shorter than 2R, input and mode continuous, the first center the entering state and each next one
the carried endpoint; IV's and V's listed winners qualify at their known releases with largest score
and fixed priority on the evaluated state, and after them no content qualifies. C: the mind's own
coupled reference has exactly the listed native records and on each patch is the evaluated series
Σ s_m w^m with s₀ = s⁰ and s_{m+1} the finite sum (RC10.4) of evaluated numbers; successive
integration is a contraction whose analytic fixed point has these coefficients; the series
converges for |w| < 2R and solves the ODE within |w|K of s⁰; ‖s_m‖ ≤ 2RK/(2R)^m, and the
degree-m remainder is at most 2RK(|w|/2R)^{m+1}/(1-|w|/2R). Analyticity of the field is the
corner's condition; C1 alone does not give it. Steps: none. -/
@[clause "12.30" 4]
theorem result_12_30_4_L726 :
    ∀ {H : ℝ} (D : PhysicalCouplingData H N n T Λ) (C : CornerData N n T Λ),
      D.driver = 0 → AnalyticCorner D C →
      D.coupledHistory = C.clocks D.pause D.pause_pos ∧
      (∀ t ∈ Icc 0 H, (physicalPathValue D.coupledPath).IccExtend D.horizon_nonneg t = C.path t) ∧
      ∀ ℓ < C.blocks,
        (∀ t ∈ Icc (C.time ℓ) (C.time (ℓ + 1)),
          (physicalPathValue D.coupledPath).IccExtend D.horizon_nonneg t =
            seriesPath (C.coeff ℓ) (C.centre ℓ) (t - C.time ℓ)) ∧
        seriesCoeff (C.coeff ℓ) (C.centre ℓ) 0 = C.centre ℓ ∧
        (∀ m l, seriesCoeff (C.coeff ℓ) (C.centre ℓ) (m + 1) l = ((m : ℝ) + 1)⁻¹ *
          ∑ j ∈ range (m + 1), ∑ e ∈ lowIndices (m - j), C.coeff ℓ j e l *
            (∏ h, truncPoly (fun p ↦ seriesCoeff (C.coeff ℓ) (C.centre ℓ) p h) m ^ e h).coeff (m - j)) ∧
        (∀ m, 1 ≤ m → ‖seriesCoeff (C.coeff ℓ) (C.centre ℓ) m‖ ≤
          2 * C.R ℓ * C.K ℓ / (2 * C.R ℓ) ^ m) ∧
        (∀ w : ℝ, |w| < 2 * C.R ℓ → HasSum (fun m ↦ w ^ m • seriesCoeff (C.coeff ℓ) (C.centre ℓ) m)
          (seriesPath (C.coeff ℓ) (C.centre ℓ) w)) ∧
        (∀ w : ℝ, |w| < 2 * C.R ℓ →
          ‖seriesPath (C.coeff ℓ) (C.centre ℓ) w - C.centre ℓ‖ ≤ |w| * C.K ℓ) ∧
        (∀ w : ℝ, |w| < 2 * C.R ℓ → ∀ m, ‖seriesPath (C.coeff ℓ) (C.centre ℓ) w -
            ∑ k ∈ range (m + 1), w ^ k • seriesCoeff (C.coeff ℓ) (C.centre ℓ) k‖ ≤
          2 * C.R ℓ * C.K ℓ * (|w| / (2 * C.R ℓ)) ^ (m + 1) / (1 - |w| / (2 * C.R ℓ))) ∧
        (∀ w : ℝ, |w| < 2 * C.R ℓ → HasDerivAt (seriesPath (C.coeff ℓ) (C.centre ℓ))
          (realField (C.coeff ℓ) (C.centre ℓ) w (seriesPath (C.coeff ℓ) (C.centre ℓ) w)) w) := by
  intro H D C hD hC
  obtain ⟨hh, hblock, hpath⟩ := corner_reference hD hC
  exact ⟨hh, hpath, fun ℓ hℓ ↦ ⟨hblock ℓ hℓ, seriesCoeff_zero _ _, seriesCoeff_succ _ _,
    (analytic_patch (hC.certificate ℓ hℓ)).1, (analytic_patch (hC.certificate ℓ hℓ)).2.1,
    (analytic_patch (hC.certificate ℓ hℓ)).2.2.2.1, (analytic_patch (hC.certificate ℓ hℓ)).2.2.2.2.1,
    (analytic_patch (hC.certificate ℓ hℓ)).2.2.2.2.2⟩⟩

end
end MindFormal.A726AnalyticReference
