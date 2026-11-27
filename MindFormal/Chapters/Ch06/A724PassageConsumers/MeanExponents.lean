import MindFormal.Chapters.Ch06.A699Shared.ContinuingPassage
import MindTag
set_option linter.style.header false

namespace MindFormal.A724PassageConsumers
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Asymptotics GroupsWorld GivenCompleteHistory
open A699Shared
open scoped NNReal ENNReal Topology

/-- SI5 as printed: the reflected passage-mean potential is the explicit
double Gaussian integral. -/
theorem si5_potential (ν χ T α x : ℝ) :
    ouMeanPotential ν χ T α x = (2 / χ ^ 2) * ∫ z in x..α,
      Real.exp (ν * (z - T) ^ 2 / χ ^ 2) *
        ∫ w in (0 : ℝ)..z, Real.exp (-(ν * (w - T) ^ 2 / χ ^ 2)) := rfl

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Finite J]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}

/-- SI7's two printed prefactors for the actual native mean wait: the
full Gaussian constant for a fixed complete target strictly between zero
and the bar, and half of it at target zero, where reflection folds the
mass. The target is fixed for the whole future before awareness; every
writer, native event and causal input of the experiment continues. -/
theorem native_mean_prefactors
    (E : ℝ → CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)
    {a : A} {i : Fin (N a)} {ν T α x : ℝ}
    (D : NativeConstantTargetFamily E a i ν T α x) (hν : 0 < ν)
    (hx : 0 ≤ x) (hxα : x < α) :
    (0 < T → T < α → nativeFamilyMean E a i α ~[𝓝[>] 0]
      fun χ : ℝ ↦ χ * Real.sqrt Real.pi / (ν ^ (3 / 2 : ℝ) * (α - T)) *
        Real.exp (ν * (α - T) ^ 2 / χ ^ 2)) ∧
    (T = 0 → nativeFamilyMean E a i α ~[𝓝[>] 0]
      fun χ : ℝ ↦ χ * Real.sqrt Real.pi / (2 * ν ^ (3 / 2 : ℝ) * α) *
        Real.exp (ν * α ^ 2 / χ ^ 2)) := by
  have he : (fun χ ↦ ouMeanPotential ν χ T α x) =ᶠ[𝓝[>] 0] nativeFamilyMean E a i α := by
    filter_upwards [self_mem_nhdsWithin] with χ hχ
    exact (nativeFamilyMean_eq E D hx hxα.le hχ).symm
  have hp := ouMeanPotential_prefactors hν hx hxα
  refine ⟨fun hT hTα ↦ (hp.1 T hT hTα).congr_left he, fun hT ↦ ?_⟩
  subst hT
  exact hp.2.congr_left he

namespace ZeroTargetFamily
open A699Shared.ZeroTargetWitness

/-- The source's global zero-target mind at noise size `χ`, every other
choice that of `P`. -/
def atNoise (P : Parameters) (χ : ℝ) : Parameters :=
  if h : 0 < χ then { P with noise := χ, noise_pos := h } else P

theorem atNoise_rate (P : Parameters) (χ : ℝ) : (atNoise P χ).rate = P.rate := by
  unfold atNoise
  split_ifs <;> rfl

theorem atNoise_noise (P : Parameters) {χ : ℝ} (hχ : 0 < χ) : (atNoise P χ).noise = χ := by
  simp only [atNoise, hχ, ↓reduceDIte]

/-- The actual mean first time the witness's one thought reaches `α`. -/
def mean {Ω : Type*} [MeasurableSpace Ω] (P : Parameters) (G : EquationGround Ω Coord)
    (hG : CompletedEquationGround G) (x : ℝ≥0) (v : Fin 2 → ℝ) (α χ : ℝ) : ℝ :=
  ∫ ω, ENNReal.toReal (levelHit (activity (atNoise P χ) G hG x v) α ω) ∂G.μ

/-- The global zero-target case is a nonempty native learning family:
on the source's bounded-transform mind with pool floor 100 and cost 1/10
every complete target is zero for every learned link and value, while
both II writers, III and the native focus continue and every innovation
is live. Its actual mean wait is SI5 at target zero for every positive
noise size, with SI7's half-Gaussian prefactor and exponent `ν α²`. -/
theorem witness_mean {Ω : Type*} [MeasurableSpace Ω] (P : Parameters)
    (G : EquationGround Ω Coord) (hG : CompletedEquationGround G) (x : ℝ≥0)
    (v : Fin 2 → ℝ) {α : ℝ} (hxα : (x : ℝ) < α) :
    (∀ χ : ℝ, 0 < χ → mean P G hG x v α χ = ouMeanPotential P.rate χ 0 α x) ∧
    (mean P G hG x v α ~[𝓝[>] 0] fun χ : ℝ ↦
      χ * Real.sqrt Real.pi / (2 * P.rate ^ (3 / 2 : ℝ) * α) *
        Real.exp (P.rate * α ^ 2 / χ ^ 2)) ∧
    Tendsto (fun χ : ℝ ↦ χ ^ 2 * Real.log (mean P G hG x v α χ)) (𝓝[>] 0)
      (𝓝 (P.rate * α ^ 2)) := by
  have hm (χ : ℝ) (hχ : 0 < χ) : mean P G hG x v α χ = ouMeanPotential P.rate χ 0 α x := by
    have h := (actual_mean (atNoise P χ) G hG x v α hxα.le).2.2.2
    rw [atNoise_rate, atNoise_noise P hχ] at h
    exact h
  have he : (fun χ ↦ ouMeanPotential P.rate χ 0 α x) =ᶠ[𝓝[>] 0] mean P G hG x v α := by
    filter_upwards [self_mem_nhdsWithin] with χ hχ
    exact (hm χ hχ).symm
  have hx : (0 : ℝ) ≤ x := x.coe_nonneg
  refine ⟨hm, (ouMeanPotential_prefactors P.rate_pos hx hxα).2.congr_left he, ?_⟩
  have hr := ouMeanPotential_exponential_rate P.rate_pos le_rfl (hx.trans_lt hxα) hx hxα
  rw [sub_zero] at hr
  exact hr.congr' (he.mono fun χ hχ ↦ congrArg (fun z : ℝ ↦ χ ^ 2 * Real.log z) hχ)

end ZeroTargetFamily

/-- 11.13.5; L724. Scope: EQUATIONS' complete native mind (a
`CompleteExperiment`) on finitely many Brownian sources, activity reflected
at zero only with no cap, links and values unbounded and writing, native
IV/V clocks and causal world input; the sought thought's literal
finite-source activity row has constant norm χ>0, its direction free to
read the whole state; a fixed entering activity x₀ below the bar α.
SI5: the mean-passage potential is the printed double Gaussian integral.
SI6 at each fixed χ: if almost surely the complete target lies in
[lo,hi] at every time before awareness (an all-future envelope, not a
finite-deadline check), the actual mean wait lies between the SI5
potentials at hi and lo, is finite, and awareness occurs almost surely;
a target constant up to awareness gives the SI5 mean exactly. SI6 as χ↓0
(a family of experiments, rate and start fixed, other coefficients free):
for 0≤lo≤hi<α and x₀<α, ν(α-hi)² ≤ liminf χ²·log E ≤ limsup ≤ ν(α-lo)².
SI7: a single fixed target T in [0,α) gives the exact exponent ν(α-T)²
and the mean is asymptotic to χ√π/(ν^{3/2}(α-T))·exp(ν(α-T)²/χ²) for T>0
and to χ√π/(2ν^{3/2}α)·exp(να²/χ²) at T=0. Boundary: a target fixed at
the bar gives mean ν⁻¹log(1/χ)+O(1) and exponent zero. Compatible case:
the source's global zero-target learning mind (all writers and
innovations live) has actual mean equal to SI5 at target zero, with the
half prefactor and exponent να². Printed hypotheses are hypotheses; no
mean, law, finiteness or success event is supplied. Supplied steps: none. -/
@[clause "11.13" 5]
theorem result_11_13_5_L724 :
    (type_of% (@si5_potential)) ∧
    (type_of% (@native_mean_barriers)) ∧
    (type_of% (@native_constant_target_mean)) ∧
    (type_of% (@native_mean_rates)) ∧
    (type_of% (@native_mean_asymptotic)) ∧
    (type_of% (@native_mean_prefactors)) ∧
    (type_of% (@native_mean_boundary)) ∧
    (type_of% (@ZeroTargetFamily.witness_mean)) :=
  ⟨@si5_potential, @native_mean_barriers, @native_constant_target_mean, @native_mean_rates,
    @native_mean_asymptotic, @native_mean_prefactors, @native_mean_boundary,
    @ZeroTargetFamily.witness_mean⟩

end
end MindFormal.A724PassageConsumers
