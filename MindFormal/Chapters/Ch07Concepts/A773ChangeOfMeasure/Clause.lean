import MindFormal.Chapters.Ch07Concepts.A773ChangeOfMeasure.FirstArrival
import MindFormal.Run.A773ChangeOfMeasure.ChangeOfMeasure
import MindFormal.Run.A773ChangeOfMeasure.SimultaneousHits
import MindTag

set_option linter.style.header false

namespace MindFormal.A773ChangeOfMeasure
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology AccessibleOutcome A695LearningValue
  A617Settling
open scoped NNReal ENNReal

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]
  {𝒩 : NoiseCase Ω (CoordinateIndex (Fin N) n T Λ) (Noisy N n T)}

/-- 10.10.3 (CC1.5), L773 G05. P: the complete constant-loading native run `S`
of EQUATIONS' mind (both II writers, every III value, D4, the whole pool,
native IV/V records, activity reflected at zero only, links and values
unbounded) on its original finite Brownian ground `hB`, one source per noisy
scalar coordinate. H: the printed hypotheses of CC1.5 and of 10.10's Claim:
the joint loading of all noisy coordinates (relations, activities, every value
component) is a constant invertible linear map `L` of the sources (`hdriver`;
D4 traces carry no noise); a fixed starting state `s₀`; a declared
action-independent presentation `u` (the world's input at every time and
history), measurable, nonnegative and bounded by `U` through the deadline `H`.
C: (i) CC1.4's auxiliary coefficients have drift `-ν x` on activity, D4's
drift on traces and none on relations and values; (ii) the actual drift is
that auxiliary drift plus the added drift `𝔟^add` (activity `ν𝒯`, II's and
III's drifts), whose trace rows vanish; (iii) on the box of radius `R` the
control `L⁻¹𝔟^add` loads back to exactly `𝔟^add`; (iv) for every box radius
`R` and every measurable event `D` of the full state path on `[0,H]`, the
chance that the actual run has `D` and stays in the box through `H` equals
`∫ 1_D(aux) 1{t_R > H} exp(∫₀^{H∧t_R} L⁻¹𝔟^add·dZ - ½∫₀^{H∧t_R}‖L⁻¹𝔟^add‖²) dQ`,
the integral under the ground's own standard Brownian law of the auxiliary
run (`auxRun S`, CC1.4's process: same start, presentation, native reads and
sources) and the exponential density of the control stopped at its first
box exit `t_R`; (v) as `R → ∞` these integrals converge to the chance of `D`.
The density, its normalization, the law of the corrected sources under the
tilt, the native identification and the box limit are derived; no unstopped
exponential martingale, transition kernel or native law is assumed. Supplied
steps: none. -/
@[clause "10.10" 3]
theorem result_10_10_3_L773 (S : PhysicalNoiseData Ω N n T Λ (Noisy N n T) 𝒩)
    [IsProbabilityMeasure S.μ]
    {B : Noisy N n T → ℝ≥0 → Ω → ℝ} (hB : BrownianFiltration S.μ S.filtration B)
    (L : (Noisy N n T → ℝ) ≃L[ℝ] (Noisy N n T → ℝ)) (s₀ : PhysicalState N n T Λ)
    (hs₀ : ∀ ω, S.start ω = s₀)
    (u : ℝ≥0 → Fin N → ℝ) (hu : Measurable u) (hnn : ∀ t, 0 ≤ u t)
    (hv : ∀ᵐ ω ∂S.μ, ∀ (t : ℝ≥0) h, (S.globalData ω).read t h = u t)
    (hdriver : ∀ᵐ ω ∂S.μ, ∀ t, (S.globalData ω).driver t = fullLoading L (fun j ↦ B j t ω))
    (H U : ℝ≥0) (hU : ∀ t ≤ H, ‖u t‖ ≤ U) :
    (∀ (v q : Fin N → ℝ) (s : MindState (Fin N) n T Λ),
      assembledDrift (auxData S.data) v q s = auxDrift S.data s) ∧
    (∀ (v q : Fin N → ℝ) (s : MindState (Fin N) n T Λ),
      assembledDrift S.data v q s = auxDrift S.data s + addDrift S.data v q s ∧
        ∀ i l, addDrift S.data v q s (.inr (.inr (.inr (i, l)))) = 0) ∧
    (∀ (R : ℝ≥0) (v q : Fin N → ℝ) (x : MindState (Fin N) n T Λ),
      0 ≤ v → ‖v‖ ≤ U → ‖q‖ ≤ 1 → ‖x‖ ≤ R → (∀ i, q i ∈ ({0, 1} : Set ℝ)) →
        (∀ i, 0 ≤ mindTrace x i) →
        fullLoading (Λ := Λ) L (addControl S.data L U R v q x) = addDrift S.data v q x) ∧
    (∀ (R : ℝ≥0) (D : Set C(HorizonTime (H : ℝ), MindState (Fin N) n T Λ)), MeasurableSet D →
      S.μ {ω | nativeCompactPath (S.globalData ω) H ∈ D ∧
          ‖nativeCompactPath (S.globalData ω) H‖ < R} =
        ∫⁻ ω in {ω | nativeCompactPath ((auxRun S).globalData ω) H ∈ D ∧
            ‖nativeCompactPath ((auxRun S).globalData ω) H‖ < R},
          ENNReal.ofReal (boundedLikelihood hB H (cutDrift S L U R hu H) ω) ∂S.μ) ∧
    (∀ (D : Set C(HorizonTime (H : ℝ), MindState (Fin N) n T Λ)), MeasurableSet D →
      Tendsto (fun R : ℕ ↦ ∫⁻ ω in {ω | nativeCompactPath ((auxRun S).globalData ω) H ∈ D ∧
            ‖nativeCompactPath ((auxRun S).globalData ω) H‖ < (R : ℝ≥0)},
          ENNReal.ofReal (boundedLikelihood hB H (cutDrift S L U (R : ℝ≥0) hu H) ω) ∂S.μ)
        atTop (𝓝 (S.μ {ω | nativeCompactPath (S.globalData ω) H ∈ D}))) :=
  ⟨fun v q s ↦ assembledDrift_auxData S.data v q s,
    fun v q s ↦ ⟨assembledDrift_eq_add S.data v q s, fun i l ↦ addDrift_trace S.data v q s i l⟩,
    fun R v q x hv0 hvU hq hx hq01 hr ↦ addControl_loaded S.data L U R v q x hv0 hvU hq hx hq01 hr,
    fun R _ hD ↦ cc15_box S hB L s₀ hs₀ u hu hnn hv hdriver H U hU R hD,
    fun _ hD ↦ cc15 S hB L s₀ hs₀ u hu hnn hv hdriver H U hU hD⟩

/-- 10.10.5, L773 G05. P: the complete constant-loading native run `S` of
EQUATIONS' mind on its original finite Brownian ground (both writers, values,
D4, the whole pool, native records, activity reflected at zero only, links and
values unbounded), one source per noisy coordinate. H: the printed hypotheses:
constant invertible joint loading `L` of every noisy coordinate, a fixed start,
the declared action-independent presentation (bounded through `H`); two
distinct contents `i ≠ ℓ` whose starting activities are below the awareness
level `α` (initially subthreshold). C: the chance that their activities first
reach `α` at the same time by the deadline `H` is zero, for every `H`. Proof:
the two activity noise rows of an invertible loading are linearly independent;
their orthonormal split gives two independent standard sources; CC1.4's
auxiliary activities are decaying reflected scalars of their own rows, so
given the first source the second activity's value at the first one's hitting
time has no atom (the two-coordinate positive-threshold corner is not hit);
CC1.5's localized change of measure (`cc15`) carries this null event to the
actual run. No independence of the actual activities, no Markov property and
no drift bound beyond each box is assumed. Supplied steps: none. -/
@[clause "10.10" 5]
theorem result_10_10_5_L773 : type_of% (@no_simultaneous_hits) :=
  @no_simultaneous_hits

/-- 10.10.6 (CC1.6), L773, on L759's complete-history restart. P: every
complete native experiment `E` of EQUATIONS' mind on its original finite
Brownian ground (activity reflected at zero only, both writers, values, D4,
the whole pool, both native clocks with their entering releases and pulses,
pending returns and original sources). H: 10.10's declared action-independent
presentation `u` (the world's emission at every time, history and sample);
the restart's declared instrument and its measurably pathwise well-posed
coupling (`WellPosed`, L759's contract); any finite tested-concept family `c`
of one member with a declared priority, awareness level `α`, deadline `H`,
second content `ℓ` and first label `i`. C: the first concept arrival `t_*`
localized on `H` is a stopping time; the complete history there (the
retained state of every mind with both remaining releases and live pulses,
the calendar time `t_*`, and the flag that `ℓ` has already arrived) and the
exclusive first-label event are known at it; `Pr(i first by H, t_ℓ ≤ H)` is
the integral over the first-label event of the continuation function
`𝔎_ℓ(𝔥_*, H - t_*)`, one if `ℓ` has already arrived and otherwise the
restart kernel's chance (fresh original Wiener innovations from the actual
retained state, the same native equations and presentation) that the
continuation brings `ℓ` to `α` within `H - t_*`; and for a first label of
positive probability `Pr(t_ℓ ≤ H | i first by H)` is that integral over
`Pr(i first by H)`. Nothing is reset at `t_*`, no attention pulse is added
there, and no ordinary-state Markov property or independent future is
assumed. Supplied steps: none. -/
@[clause "10.10" 6]
theorem result_10_10_6_L773 : type_of% (@first_arrival_continuation) :=
  @first_arrival_continuation

end
end MindFormal.A773ChangeOfMeasure
