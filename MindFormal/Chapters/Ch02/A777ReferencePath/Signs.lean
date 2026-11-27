import MindFormal.Chapters.Ch02.A630NativeMargins.MeanBound
import MindFormal.Chapters.Ch02.A630NativeMargins.MeanSpecializations
import MindFormal.Chapters.Ch02.A630NativeMargins.Learning
import MindTag

set_option linter.style.header false
set_option linter.style.longLine false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A777ReferencePath
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter GroupsWorld A630NativeMargins A674GeneralNoise
open A630NativeMargins.Learning
open scoped NNReal Topology BigOperators

universe w

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Fintype J]
  {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}

theorem family_rate (γ ε : ℝ) : (mind γ ε).activity.ν = 1 := rfl

theorem family_start (negative : Bool) : mindActivity (start negative).val 0 = 1 / 4 := rfl

/-- 02.20, clause 8: reflection alone raises the mean of a fixed-target path, whereas
target changes can give either sign, with the bound (RP4).

Hypotheses: the complete native experiment `E` on EQUATIONS' mind, its only
reflection the physical zero activity floor (`floor`: minimal regulator, no caps,
signed unbounded links and values), content `i` of participant `a`, horizon `H`;
fixed initial information `x₀`; the actual original activity loading bounded by the
finite global `G` (C1); a deterministic integrable comparison target `r` with values
in `[0, 1-g]`, the reference being RP1's `x̄ = expConv ν x₀ r`. Input, focus and
learning may move the actual target; no mean-zero, integrability or push fact is
supposed.

Conclusion, at every time `t ≤ H`, with `μ(t) = E x_i(t) - x̄(t)`:
* RP3: `μ(t) = ν∫₀ᵗ e^{-ν(t-s)}(E T_i(s) - r(s))ds + E∫₀ᵗ e^{-ν(t-s)}dK_i(s)`, with
  `E T_i` the mean of the actual nonlinear target and `K_i` the actual minimal push;
  the floor term is integrable, lies pathwise between zero and the maximal
  excursion of the discounted original innovation, and has mean in `[0, 2χ(t)]`,
  `χ(t) = G√((1-e^{-2νt})/(2ν))`;
* RP4: `-d(t) ≤ μ(t) ≤ d(t) + 2χ(t)` and `d(t) ≤ (1-g)(1-e^{-νt})`, where
  `d(t) = ν∫₀ᵗ e^{-ν(t-s)} E|T_i(s) - r(s)| ds`.
Reflection alone: if the actual target equals `r` almost surely at each time, the
mean gap is nonnegative on `[0,H]`, and it vanishes on the whole interval exactly
when the actual floor push is zero almost surely on it.
Target changes, either sign: for every gain `γ_W > 0` and every completed
three-source ground, the source's two complete one-content families (unchanged
input `3/4` or `1/2` from `W⁰ = 0` or `1`, both writers, all value dynamics, the
full pool, the physical floor, three independent positive loadings scaled by
`ε`) have held target `1/4` and held comparison `1/4` at rate one from activity
`1/4`, a complete run for every `ε > 0`, Taylor coefficients `γ_W/256` and
`-γ_W/512` with a calculated finite third-derivative bound and remainder, derived
uniform moments, uniform integrability and small-noise mean limits; and there is
`δ > 0` such that at each fixed `t ∈ (0, δ]` all sufficiently small `ε > 0` give
actual means strictly above and strictly below the held comparison respectively.
Supplied proof steps: none. -/
@[clause "02.20" 8]
theorem result_02_20_8_L777
    (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)
    (floor : FloorOnly E) (a : A) (i : Fin (N a)) (H : ℝ≥0) {G x₀ : ℝ} (hG : 0 ≤ G)
    (initial : ∀ᵐ ω ∂μ, nativeActivity E a i 0 ω = x₀)
    (bound : ∀ ω, ∀ t ∈ Ioc 0 H, ∑ j, activityLoading E a i (t, ω) j ^ 2 ≤ G ^ 2)
    (r : ℝ → ℝ) (hr : IntervalIntegrable r volume 0 H)
    (hR : ∀ s ∈ Icc (0 : ℝ) H, 0 ≤ r s ∧ r s ≤ 1 - (E.observed.member a).activity.g) :
    (∀ t : ℝ≥0, t ≤ H →
      meanActivity E a i t - expConv (E.observed.member a).activity.ν x₀ r t =
          (E.observed.member a).activity.ν *
            (∫ s in (0 : ℝ)..(t : ℝ), Real.exp (-(E.observed.member a).activity.ν * ((t : ℝ) - s)) *
              (meanTarget E a i s - r s)) +
          ∫ ω, dampedInnovation (E.observed.member a).activity.ν t (nativePush E a i) ω ∂μ ∧
        Integrable (dampedInnovation (E.observed.member a).activity.ν t (nativePush E a i)) μ ∧
        (∀ᵐ ω ∂μ,
          0 ≤ dampedInnovation (E.observed.member a).activity.ν t (nativePush E a i) ω ∧
          dampedInnovation (E.observed.member a).activity.ν t (nativePush E a i) ω ≤
            innovationSup t (discountedPrimitive (E.observed.member a).activity.ν t
              (activityInnovation E a i)) ω) ∧
        0 ≤ ∫ ω, dampedInnovation (E.observed.member a).activity.ν t (nativePush E a i) ω ∂μ ∧
        (∫ ω, dampedInnovation (E.observed.member a).activity.ν t (nativePush E a i) ω ∂μ) ≤
          2 * ReflectedOU.chi (E.observed.member a).activity.ν G t ∧
        -targetAllowance E a i r t ≤
          meanActivity E a i t - expConv (E.observed.member a).activity.ν x₀ r t ∧
        meanActivity E a i t - expConv (E.observed.member a).activity.ν x₀ r t ≤
          targetAllowance E a i r t + 2 * ReflectedOU.chi (E.observed.member a).activity.ν G t ∧
        targetAllowance E a i r t ≤ (1 - (E.observed.member a).activity.g) *
          (1 - Real.exp (-(E.observed.member a).activity.ν * t))) ∧
    ((∀ t ∈ Icc (0 : ℝ) H, ∀ᵐ ω ∂μ,
        GivenCompleteHistory.target E.observed a t.toNNReal ω i = r t) →
      (∀ t ∈ Icc (0 : ℝ) H, 0 ≤ meanActivity E a i t -
        expConv (E.observed.member a).activity.ν x₀ r t) ∧
      ((∀ t ∈ Icc (0 : ℝ) H, meanActivity E a i t =
          expConv (E.observed.member a).activity.ν x₀ r t) ↔
        ∀ᵐ ω ∂μ, ∀ t ≤ H, nativePush E a i t ω = 0)) ∧
    (∀ (γ : ℝ) (hγ : 0 < γ) (Ω' : Type w) [MeasurableSpace Ω'] (Gr : EquationGround Ω' (Fin 3))
        (hGr : CompletedEquationGround Gr),
      (∀ (ε : ℝ) (negative : Bool),
        normalizedTarget (mind γ ε).activity.σ (mind γ ε).activity.g
            (assembledInputs (mind γ ε).drift (fun _ ↦ input negative) 0 (start negative).val) 0 =
          1 / 4 ∧
        (mind γ ε).activity.ν = 1 ∧ mindActivity (start negative).val 0 = 1 / 4 ∧
        ∀ t : ℝ, expConv 1 (1 / 4) (fun _ ↦ 1 / 4) t = 1 / 4) ∧
      (∀ (ε : ℝ) (hε : 0 < ε) (negative : Bool),
        (data hγ hε Gr hGr negative).toPhysicalBrownianData.EvaluatedCompleteRun) ∧
      (∃ δ : ℝ, 0 < δ ∧ ∀ t ∈ Ioc 0 δ, ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ (ε : ℝ) (hε : 0 < ε), ε < ε₀ →
        expConv 1 (1 / 4) (fun _ ↦ 1 / 4) t <
            ∫ ω, mindActivity ((global hγ hε Gr hGr false ω).state t) 0 ∂Gr.μ ∧
          (∫ ω, mindActivity ((global hγ hε Gr hGr true ω).state t) 0 ∂Gr.μ) <
            expConv 1 (1 / 4) (fun _ ↦ 1 / 4) t) ∧
      ∀ negative : Bool,
        taylorCoefficient γ false = γ/256 ∧ taylorCoefficient γ true = -γ/512 ∧
        ∃ T : ℝ≥0, 0 < T ∧ 0 ≤ thirdDerivativeBound hγ negative T ∧
          (∀ t ∈ Icc 0 (T : ℝ),
            ‖iteratedDerivWithin 3 (Learning.referenceActivity hγ negative) (Icc 0 T) t‖ ≤
              thirdDerivativeBound hγ negative T) ∧
          (∀ t ∈ Icc 0 (T : ℝ),
            |Learning.referenceActivity hγ negative t - 1/4 - taylorCoefficient γ negative*t^2| ≤
              thirdDerivativeBound hγ negative T*t^3/6) ∧
          MemLp (uniformEnvelope Gr T) 2 Gr.μ ∧
          (∀ᵐ ω ∂Gr.μ, ∀ (ε : ℝ) (hε : 0 < ε), ε ≤ 1 →
            ∀ t : HorizonTime (T : ℝ),
            |mindActivity ((global hγ hε Gr hGr negative ω).state t) 0| ≤ uniformEnvelope Gr T ω) ∧
          ∀ t : HorizonTime (T : ℝ),
            UniformIntegrable (fun ε : Ioc (0 : ℝ) 1 ↦
              scaledActivity hγ Gr hGr negative t ε) 2 Gr.μ ∧
            Tendsto (fun ε ↦ ∫ ω, scaledActivity hγ Gr hGr negative t ε ω ∂Gr.μ)
              (𝓝[>] (0 : ℝ)) (𝓝 (Learning.referenceActivity hγ negative t))) := by
  refine ⟨?_, fun fixed ↦ result_02_20_7_fixed_target_L636 E floor a i H initial bound r hr fixed,
    ?_⟩
  · intro t ht
    have hb : ∀ ω, ∀ s ∈ Ioc 0 t, ∑ j, activityLoading E a i (s, ω) j ^ 2 ≤ G ^ 2 :=
      fun ω s hs ↦ bound ω s ⟨hs.1, hs.2.trans ht⟩
    have hrt : IntervalIntegrable r volume 0 t :=
      hr.mono_set (uIcc_subset_uIcc_left (mem_uIcc_of_le t.coe_nonneg ht))
    have hRt : ∀ s ∈ Icc (0 : ℝ) t, 0 ≤ r s ∧ r s ≤ 1 - (E.observed.member a).activity.g :=
      fun s hs ↦ hR s ⟨hs.1, hs.2.trans ht⟩
    obtain ⟨hi, h0, h2⟩ := native_floor_mean_bound E floor a i t hG initial hb
    obtain ⟨hlo, hhi, hd⟩ := result_02_20_8_RP4_L636 E floor a i t hG initial hb r hrt hRt
    exact ⟨result_02_20_7_fubini_L636 E floor a i t initial hb r hrt, hi,
      native_discounted_push_bound E floor a i t hb, h0, h2, hlo, hhi, hd⟩
  · intro γ hγ Ω' _ Gr hGr
    obtain ⟨hruns, δ, hδ, hsign⟩ := result_02_20_8_learning_L636 hγ Gr hGr
    refine ⟨fun ε negative ↦ ⟨(result_02_20_8_held_L636 γ ε negative).1, family_rate γ ε,
      family_start negative, (result_02_20_8_held_L636 γ ε negative).2⟩, hruns,
      ⟨δ, hδ, fun t ht ↦ ?_⟩, fun negative ↦ result_02_20_8_taylor_moments_L636 hγ Gr hGr negative⟩
    obtain ⟨ε₀, hε₀, hev⟩ := Metric.eventually_nhds_iff.mp
      (eventually_nhdsWithin_iff.mp (hsign t ht))
    refine ⟨ε₀, hε₀, fun ε hε hlt ↦ ?_⟩
    have hp := hev (show dist ε 0 < ε₀ by rwa [Real.dist_0_eq_abs, abs_of_pos hε]) hε
    rw [scaledActivity_pos hγ Gr hGr false t hε, scaledActivity_pos hγ Gr hGr true t hε] at hp
    rw [held_activity t]
    exact hp

end
end MindFormal.A777ReferencePath
