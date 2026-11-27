import MindFormal.Chapters.Ch03.Certainty.Obstruction
import MindFormal.Example.SharedNoiseOptimizer.FiniteAction
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.Certainty
noncomputable section
open Set MeasureTheory ProbabilityTheory AccessibleOutcome
open scoped NNReal Topology

variable {Ω : Type*} [MeasurableSpace Ω]

/-- 03.19 OC18--19: the constructed same-run scalar value inequality
is the strict weighted maximum for weight one on the native two-output menu.
Thus label zero is an optimizer and label one is excluded throughout the act. -/
theorem sharedNoise_optimizer (P : SharedNoiseOptimizer.Parameters)
    (s : PhysicalState 2 1 Unit Unit) (hs : SharedNoiseOptimizer.InvariantAt P s) :
    ValueBest (SharedNoiseOptimizer.mind P).reads.outputs (fun _ _ ↦ 1) 0 s.val ∧
      IsOptimizer (SharedNoiseOptimizer.mind P).reads.outputs (fun _ _ ↦ 1) s.val 0 ∧
      ¬IsOptimizer (SharedNoiseOptimizer.mind P).reads.outputs (fun _ _ ↦ 1) s.val 1 := by
  have he (i : Fin 2) : weightedValue (fun _ _ ↦ 1) i s.val =
      mindValue s.val i 0 () := by
    simp [weightedValue, mindValue]
  have hb : ValueBest (SharedNoiseOptimizer.mind P).reads.outputs
      (fun _ _ ↦ 1) 0 s.val := by
    intro k _hk hne
    have hk : k = 1 := by omega
    subst k
    simpa only [he] using hs.2.2.2.2.1
  exact ⟨hb, hb.optimizer rfl (by decide : (1 : Fin 2) ≠ 0)⟩

/-- 03.19 OC18--19: the complete admitted shared-noise case on its
original completed ground. All primitive coefficients satisfy Parameters;
admission, the actual start and continuation, original independent Gaussian
trials, positive success probability, geometric no-act bound and positive
finite native optimizer agreement are conclusions, not supplied fields. -/
def SharedNoiseCase (P : SharedNoiseOptimizer.Parameters)
    (G : EquationGround Ω SharedNoiseOptimizer.Coord) (hG : CompletedEquationGround G) : Prop :=
  InstanceAdmission (SharedNoiseOptimizer.mind P) ∧
  (∀ ω, (SharedNoiseOptimizer.global P G hG ω).state 0 =
    SharedNoiseOptimizer.startValue P) ∧
  (∀ ω (H t : ℝ≥0) (ht : t ≤ H),
    (SharedNoiseOptimizer.global P G hG ω).path t =
      ((SharedNoiseOptimizer.global P G hG ω).toFinite H).coupledPath
        ⟨t, t.property, ht⟩) ∧
  0 < SharedNoiseOptimizer.trialVariance P ∧
  iIndepFun (SharedNoiseOptimizer.convolution P G) G.μ ∧
  (∀ m, HasLaw (SharedNoiseOptimizer.convolution P G m)
    (gaussianReal 0 (SharedNoiseOptimizer.trialVariance P)) G.μ) ∧
  (0 < SharedNoiseOptimizer.trialSuccess P ∧ SharedNoiseOptimizer.trialSuccess P ≤ 1) ∧
  (∀ m, G.μ.real (SharedNoiseOptimizer.noAct P G hG m) ≤
    (1 - SharedNoiseOptimizer.trialSuccess P) ^ m) ∧
  Filter.Tendsto (fun m : ℕ ↦ (1 - SharedNoiseOptimizer.trialSuccess P) ^ m)
    Filter.atTop (𝓝 0) ∧
  (∀ᵐ ω ∂G.μ, ∃ (m : ℕ) (t : ℝ), 0 < t ∧ t ≤ (m : ℝ) ∧
    (((SharedNoiseOptimizer.global P G hG ω).native m false).search 0).event =
      some (t, 0) ∧
    ∀ s ∈ Icc 0 t,
      SharedNoiseOptimizer.InvariantAt P ((SharedNoiseOptimizer.global P G hG ω).realPath s) ∧
      ValueBest (SharedNoiseOptimizer.mind P).reads.outputs (fun _ _ ↦ 1) 0
        ((SharedNoiseOptimizer.global P G hG ω).state s) ∧
      IsOptimizer (SharedNoiseOptimizer.mind P).reads.outputs (fun _ _ ↦ 1)
        ((SharedNoiseOptimizer.global P G hG ω).state s) 0 ∧
      ¬IsOptimizer (SharedNoiseOptimizer.mind P).reads.outputs (fun _ _ ↦ 1)
        ((SharedNoiseOptimizer.global P G hG ω).state s) 1)

/-- 03.19 OC18--19: derive the entire certainty case for every compatible
primitive choice. The world, solution, same-run equalities, original trials
and finite first native action were constructed in the Example layer. -/
theorem sharedNoise_case (P : SharedNoiseOptimizer.Parameters)
    (G : EquationGround Ω SharedNoiseOptimizer.Coord) (hG : CompletedEquationGround G) :
    SharedNoiseCase P G hG := by
  refine ⟨SharedNoiseOptimizer.admission P, SharedNoiseOptimizer.global_start P G hG,
    SharedNoiseOptimizer.global_horizon P G hG, SharedNoiseOptimizer.trialVariance_pos P,
    SharedNoiseOptimizer.convolution_independent P G,
    SharedNoiseOptimizer.convolution_hasLaw P G,
    SharedNoiseOptimizer.trialSuccess_bounds P, SharedNoiseOptimizer.noAct_bound P G hG,
    SharedNoiseOptimizer.noAct_bound_tendsto P, ?_⟩
  filter_upwards [SharedNoiseOptimizer.ae_optimizer_agreement P G hG] with ω hω
  obtain ⟨m, t, ht, hm, he, hi⟩ := hω
  refine ⟨m, t, ht, hm, he, fun s hs ↦ ?_⟩
  exact ⟨hi s hs, sharedNoise_optimizer P _ (hi s hs)⟩

variable {L : ℝ≥0} {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]

/-- 03.19 OC17: every priced rival event is an actual first native
label event by the inclusive horizon; its additional optimizer inequalities
strengthen the required first-label obstruction. -/
theorem rivalAct_subset (C : ConstantSetting L Ω N n T Λ) (w : Fin n → T → ℝ)
    (H j : Fin N) : rivalAct C w H j ⊆ C.firstLabel j := by
  rintro ω ⟨t, ht, he, _⟩
  exact ⟨t, ht, he⟩

/-- 03.19 OC17: the complete constant-invertible-loading obstruction.
The separately movable rival's strict prescribed corridor, the initial unique
weighted maximum H and εΣ with ε>0 are source hypotheses. Linear activities,
D4 traces, finite energy, value protection, positive original Brownian radius
and both the exact rival-event and first-label prices are derived. -/
def ObstructionConclusion (C : ConstantSetting L Ω N n T Λ) : Prop :=
  ∀ (j H : Fin N) (P : RisingCorridor C j) (w : Fin n → T → ℝ)
    (_hH : C.mind.reads.outputs H = true) (_hj : j ≠ H)
    (_hb : ValueBest C.mind.reads.outputs w H C.start.val)
    (ε : ℝ) (_hε : 0 < ε) (S : (Noisy N n T → ℝ) ≃L[ℝ] (Noisy N n T → ℝ))
    (_hload : ∀ v, C.loading v = ε • S v),
    ∃ (R : RisingCorridor C j) (r : ℝ), R.speed = P.speed ∧ 0 < r ∧
      R.corridor.error C.loading C.inputBound r < R.clearance ∧
      0 < p₀ L (Fintype.card (Noisy N n T)) r ∧
      R.corridor.energy C.loading = scaledEnergy C R ε S ∧
      0 < p₀ L (Fintype.card (Noisy N n T)) r ^ 2 * Real.exp (-scaledEnergy C R ε S) ∧
      p₀ L (Fintype.card (Noisy N n T)) r ^ 2 * Real.exp (-scaledEnergy C R ε S) ≤
        C.ground.μ.real (rivalAct C w H j) ∧
      p₀ L (Fintype.card (Noisy N n T)) r ^ 2 * Real.exp (-scaledEnergy C R ε S) ≤
        C.ground.μ.real (C.firstLabel j)

/-- 03.19 OC17: discharge every derived part of the constant-loading
obstruction from its named source accessibility hypotheses. Positivity and
finite energy are not assumptions; H has no unconditional accessibility claim. -/
theorem obstruction (C : ConstantSetting L Ω N n T Λ) (hL : 0 < L) :
    ObstructionConclusion C := by
  intro j H P w hH hj hb ε hε S hload
  obtain ⟨R, r, hs, hr, hc, hp, hE, hpos, hprice⟩ := OC17 C hL P w hH hj hb hε S hload
  let := C.ground.probability
  exact ⟨R, r, hs, hr, hc, hp, hE, hpos, hprice,
    hprice.trans (measureReal_mono (rivalAct_subset C w H j))⟩

/-- 03.19.11 OC17--19: the full source alternative. The accessible
constant-loading subclass has the quantitative less-valued-rival obstruction
and a separate positive H chance when H has a finite-energy corridor. C2 alone
also admits a concrete compatible primitive shared-noise family with positive
learning and exact optimizer agreement at a positive finite native action.
The two branches have their own original Brownian grounds and loading scope;
singular shared covariance in the example is not claimed invertible. -/
def CompleteConclusion (C : ConstantSetting L Ω N n T Λ)
    (G : EquationGround Ω SharedNoiseOptimizer.Coord) (hG : CompletedEquationGround G) : Prop :=
  ObstructionConclusion C ∧
  (∀ H (P : Corridor C.deterministic H) (_he : P.FiniteEnergy C.loading),
    0 < C.ground.μ.real (C.firstLabel H)) ∧
  ∃ P : SharedNoiseOptimizer.Parameters, SharedNoiseCase P G hG

/-- 03.19.11 OC17--19: construct both branches of the full alternative
from admitted primitive original grounds. The positive compact horizon is
for OC17; no accessibility, finite-hit or certainty certificate is supplied
for the shared-noise example. Its primitive parameter case is exhibited. -/
theorem complete (C : ConstantSetting L Ω N n T Λ) (hL : 0 < L)
    (G : EquationGround Ω SharedNoiseOptimizer.Coord) (hG : CompletedEquationGround G) :
    CompleteConclusion C G hG := by
  obtain ⟨P⟩ := SharedNoiseOptimizer.parameters_nonempty
  exact ⟨obstruction C hL, fun _ P he ↦ highest_positive C hL P he,
    P, sharedNoise_case P G hG⟩

end
end MindFormal.Certainty
