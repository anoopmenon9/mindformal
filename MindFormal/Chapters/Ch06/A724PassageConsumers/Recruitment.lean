import MindFormal.Chapters.Ch06.A699Shared.ContinuingPassage
import MindFormal.Tools.A699Shared.QuorumTail
import MindFormal.Tools.A699Shared.CountMonotone
import MindTag
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A724PassageConsumers
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter GroupsWorld GivenCompleteHistory
open A699Shared
open scoped NNReal ENNReal

/-- SF14's zero-target block endpoint probability is the printed
`2·N̄(b/[χ√((1-e^{-2νΔ})/(2ν))])`, with `N̄` the standard normal upper tail. -/
theorem zeroEndpoint_normal_tail (ν : ℝ≥0) (χ b : ℝ) (Δ : ℝ≥0) :
    zeroEndpointProbability ν χ b Δ = 2 * (gaussianReal 0 1).real
      (Ici (b / (χ * Real.sqrt ((1 - Real.exp (-2 * (ν : ℝ) * Δ)) / (2 * ν))))) := by
  rw [ReflectedOU.gaussian_tail_erfc one_pos]
  simp only [zeroEndpointProbability, ReflectedOU.chi, NNReal.coe_one, mul_one, div_div,
    mul_comm (Real.sqrt 2)]

variable {Ω A J I : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Fintype J] [Fintype I]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)

/-- SF13 at the printed rise time
`d_rise = ν⁻¹ log(T^rise/(T^rise - x^need - d))`: after the actual native
quorum of m members at or above the required level by t, with protected
total `safe < m·need - N·d` and a post-trigger certificate (on `good`, whenever
the members' total is at least `safe` on [τ, τ+d_rise] every member's
complete target is at least `T^rise > need + d`), all N members are at
or above the required level together by t + d_rise with probability at
least `[Pr{t_m ≤ t} - ε_state - 2N exp(-d²/(8𝒱_G(d_rise)))]_+`. Rows are
any adapted original rows bounded by G; all writers continue. -/
theorem native_trigger_completion_at_rise (a : A) (concept : I ↪ Fin (N a))
    (hfloor : ∀ i, (E.normal.range a).lower (.inr (.inl (concept i))) = some 0)
    (hupper : ∀ i, (E.normal.range a).upper (.inr (.inl (concept i))) = none)
    {G t : ℝ≥0} (hG : 0 < G)
    (hbound : ∀ i, ∀ᵐ ω ∂μ, ∀ s, ∑ j, ((E.observed.member a).amplitude
      (E.observed.path a s ω, E.observed.input s ω a, E.observed.rawMode s ω a)
        (.inr (.inl (concept i))) j) ^ 2 ≤ G ^ 2)
    {rise need d safe : ℝ} (hneed : 0 ≤ need) (hd : 0 < d) (hrise : need + d < rise)
    {m : ℕ} (hm : m ≤ Fintype.card I)
    (hgap : safe < (m : ℝ) * need - Fintype.card I * d)
    (good : Set Ω) {ε : ℝ} :
    let X := fun s ω i ↦ activity E.observed a s ω (concept i)
    let τ := cappedQuorumHit X (fun _ ↦ need) m t
    let S := {ω | quorumHit X (fun _ ↦ need) m ω ≤ t}
    let drise := riseDuration (nativeRate E a) rise need d
    0 < drise ∧ (μ.real (S \ good) ≤ ε →
    (∀ ω ∈ good, ∀ s : ℝ≥0, τ ω ≤ s → (s : ℝ) ≤ τ ω + drise →
      safe ≤ ∑ i, X s ω i → ∀ i, rise ≤ target E.observed a s ω (concept i)) →
    max 0 (μ.real S - ε - 2 * Fintype.card I *
      Real.exp (-d ^ 2 / (8 * ReflectedOU.clock (nativeRate E a) G drise))) ≤
      μ.real {ω | quorumHit X (fun _ ↦ need) (Fintype.card I) ω ≤
        ENNReal.ofReal (t + drise)}) := by
  intro X τ S drise
  have hν : (0 : ℝ) < nativeRate E a := (E.observed.member a).activity.ν_pos
  have hpos : 0 < drise := riseDuration_pos hν hneed hd hrise
  refine ⟨hpos, fun hε hT ↦ ?_⟩
  let h : ℝ≥0 := ⟨drise, hpos.le⟩
  have hh : 0 < h := NNReal.coe_pos.mp hpos
  have hp := native_trigger_completion E a concept hfloor hupper hG hh hbound hneed hd hrise
    le_rfl hm hgap good hε (fun ω hω s h1 h2 ↦ hT ω hω s h1 (by
      have h3 := NNReal.coe_le_coe.mpr h2
      rwa [NNReal.coe_add] at h3))
  have he : ENNReal.ofReal ((t : ℝ) + drise) = ((t + h : ℝ≥0) : ℝ≥0∞) := by
    rw [← ENNReal.ofReal_coe_nnreal, NNReal.coe_add]
    rfl
  rw [he]
  exact hp

omit [Fintype J] [Fintype I] in
/-- SF14's finite-range time law for the actual first native quorum,
from ANY certified lower and upper trigger-probability functions on
[0,H] (general adapted loadings included): their survival integrals
bracket the truncated mean, and their inverse probability levels bracket
every probability deadline within that range. No unrestricted mean or
eventual quorum is inferred from a finite certificate. -/
theorem native_quorum_certified_time [Finite I] (a : A) (concept : I → Fin (N a)) (b : I → ℝ)
    (m : ℕ) (H : ℝ≥0) (lo hi : ℝ → ℝ)
    (hb : ∀ t ∈ Icc (0 : ℝ) H,
      lo t ≤ μ.real {ω | quorumHit (nativeActivities E a concept) b m ω ≤ ENNReal.ofReal t} ∧
      μ.real {ω | quorumHit (nativeActivities E a concept) b m ω ≤ ENNReal.ofReal t} ≤ hi t)
    (p : ℝ) :
    let τ := quorumHit (nativeActivities E a concept) b m
    ((∫⁻ t in Ioo (0 : ℝ) H, ENNReal.ofReal (1 - hi t)) ≤ (∫⁻ ω, min (τ ω) H ∂μ) ∧
      (∫⁻ ω, min (τ ω) H ∂μ) ≤ ∫⁻ t in Ioo (0 : ℝ) H, ENNReal.ofReal (1 - lo t)) ∧
    (probabilityDeadline H (fun t ↦ hi t) p ≤
      probabilityDeadline H (fun t ↦ μ.real {ω | τ ω ≤ t}) p ∧
      probabilityDeadline H (fun t ↦ μ.real {ω | τ ω ≤ t}) p ≤
        probabilityDeadline H (fun t ↦ lo t) p) := by
  intro τ
  have hm : Measurable τ := (isStoppingTime_quorumHit (nativeActivities E a concept)
    (nativeActivities_adapted E a concept)
    (nativeActivities_continuous E a concept) b m).measurable'
  refine ⟨truncated_mean_bounds τ hm H lo hi (fun t ht ↦ hb t ⟨ht.1.le, ht.2.le⟩), ?_⟩
  apply probabilityDeadline_bracket μ τ H (fun t ↦ lo t) (fun t ↦ hi t) _ p
  intro t ht
  simpa only [ENNReal.ofReal_coe_nnreal] using hb t ⟨t.coe_nonneg, ht⟩

/-- SF14's conditional block probability for globally constant positive
orthogonal native norms: each member's zero-target endpoint probability
is the printed normal-tail expression and lies in (0,1], and the block
quorum probability (their Poisson-binomial tail; binomial for like
members) is strictly positive for every count up to the membership. -/
theorem native_block_probability (a : A) (concept : I ↪ Fin (N a))
    (D : NativeOrthogonalActivities E a concept) {Δ : ℝ≥0} (hΔ : 0 < Δ)
    (b : I → ℝ) (hb : ∀ i, 0 < b i) {m : ℕ} (hm : m ≤ Fintype.card I) :
    (∀ i, zeroEndpointProbability (nativeRate E a) (D.χ i) (b i) Δ =
      2 * (gaussianReal 0 1).real (Ici (b i / (D.χ i * Real.sqrt
        ((1 - Real.exp (-2 * (nativeRate E a : ℝ) * Δ)) / (2 * (nativeRate E a : ℝ))))))) ∧
    (∀ i, zeroEndpointProbability (nativeRate E a) (D.χ i) (b i) Δ ∈ Ioc (0 : ℝ) 1) ∧
    0 < poissonBinomial (fun i ↦ zeroEndpointProbability (nativeRate E a) (D.χ i) (b i) Δ) m := by
  have hν : 0 < nativeRate E a := (E.observed.member a).activity.ν_pos
  have hmem (i : I) := zeroEndpointProbability_mem D.filtration hΔ hν (D.positive i) (hb i) i
  exact ⟨fun i ↦ zeroEndpoint_normal_tail _ _ _ _, hmem, poissonBinomial_positive hmem hm⟩

/-- 11.14.8; L724. On EQUATIONS' complete native learner (finite
Brownian sources, activity reflected at zero only, links and values
unbounded, II/III/D4 writers, native IV/V clocks and causal world all
continuing). SF13: any adapted original activity rows bounded by G; the
trigger is the actual first time m members are at or above the required
level; with protected total safe < m·need - N·d and the post-trigger
complete-target certificate T^rise > need+d whenever the total is at
least safe, all N members are high together by t+d_rise with probability
at least [Pr{t_m ≤ t} - ε_state - 2N·exp(-d²/(8𝒱_G(d_rise)))]_+, at the
printed d_rise and at any longer interval; the price uses fresh stopped
original-row increments, never a reset or a future-conditioned law.
Conversely completion of all members implies every smaller quorum by
the same deadline. SF14: any certified lower/upper trigger
probabilities on [0,H] bracket the truncated mean and the inverse
probability levels, and SF9/SF10's own certificates do so for constant
orthogonal norms. For globally constant positive orthogonal norms: the
zero-target endpoint π_0 = 2N̄(b/[χ√((1-e^{-2νΔ})/(2ν))]) ∈ (0,1] and the
block quorum probability is positive; conditionally on the whole past,
Pr{t_m > s+kΔ} ≤ Pr{t_m > s}(1-π_block)^k; the mean is at most
∫₀^H(1-P_low) + (1-P_low(H))Δ/π_block, finite, and the quorum occurs
almost surely. Blocks are conditional estimates, not independent
restarted trials. Supplied steps: none. -/
@[clause "11.14" 8]
theorem result_11_14_8_L724 :
    (type_of% (@native_trigger_completion_at_rise)) ∧
    (type_of% (@native_trigger_completion)) ∧
    (type_of% (@native_completion_upper)) ∧
    (type_of% (@native_quorum_certified_time)) ∧
    (type_of% (@native_norm_quorum_time_bounds)) ∧
    (type_of% (@native_block_probability)) ∧
    (type_of% (@native_quorum_geometric_tail)) ∧
    (type_of% (@native_quorum_residual_certificate)) :=
  ⟨@native_trigger_completion_at_rise, @native_trigger_completion, @native_completion_upper,
    @native_quorum_certified_time, @native_norm_quorum_time_bounds, @native_block_probability,
    @native_quorum_geometric_tail, @native_quorum_residual_certificate⟩

end
end MindFormal.A724PassageConsumers
