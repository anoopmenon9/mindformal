import MindFormal.Run.A595Trade.CompleteIto
import MindFormal.Tools.A641Awareness.ProjectedSquare
import MindFormal.Run.A617Market.Occupation

set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A641Awareness
noncomputable section
open MeasureTheory ProbabilityTheory Set GroupsWorld ItoFiltration Filter
open A595Trade CountableScopeRepair.CompleteProjection
open MathFin.ItoIntegralL2 (timeMeasure)
open scoped NNReal BigOperators Topology
attribute [local instance] Classical.decEq

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Finite J]
  {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a,Fintype (V a)] [∀ a,Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A:=A) (N:=N) (n:=n) (V:=V) (Λ:=Λ) hB)

structure ObservableWindow (a : A) where
  horizon : ℝ≥0
  window : E.observed.EquationWindow hB horizon
  radius : ℝ≥0

namespace ObservableWindow
variable {E} {a : A}
  (S : ObservableWindow E a) (F : MindState (Fin (N a)) (n a) (V a) (Λ a) → ℝ)
  (hF : ContDiff ℝ 2 F)

def state := stateLocalization (windowState E S.window a) S.radius
def rows := fun i ↦ stateLocalizedRow S.horizon (windowState E S.window a)
  (windowState_adapted E S.window a) (windowState_continuous E S.window a)
  S.radius (S.window.rows a i)
def finiteVariation := localizedFiniteVariation (windowState E S.window a)
  S.radius (windowFV E S.window a)

def bound : ℝ := (exists_stateGradient_bound hF S.radius).choose

omit [Finite J] in
theorem gradient : ∀ i t ω, |stateFirst F (S.state t ω) i| ≤ S.bound F hF := by
  intro i t ω
  exact (exists_stateGradient_bound hF S.radius).choose_spec.2 _
    (stateLocalization_norm_le (windowState_continuous E S.window a) S.radius t ω) i

def innovation (ω : Ω) : ℝ := finiteStochasticTerm hB S.horizon hF
  (stateLocalization_predictable (windowState_adapted E S.window a)
    (windowState_continuous E S.window a) S.radius) (S.gradient F hF) S.rows ω

def drift (ω : Ω) : ℝ := finiteStieltjes F (fun t ↦ S.state t ω)
  (fun t i ↦ S.finiteVariation i t ω) S.horizon
def qv (ω : Ω) : ℝ := (1/2:ℝ)*finiteCovarianceTerm F S.horizon S.rows S.state ω
def endpoint (ω : Ω) : ℝ := F (S.state S.horizon ω)
def initial (ω : Ω) : ℝ := F (S.state 0 ω)

theorem ito (hnull : ∀ U : Set Ω,μ U=0 → MeasurableSet[ℱ 0] U) :
    ∀ᵐ ω ∂μ,S.endpoint F ω-S.initial F ω=S.drift F ω+S.innovation F hF ω+S.qv F ω := by
  have h := finiteRowIto_boundedGradient hB hF S.horizon S.rows
    (localizedInitial (windowState E S.window a) S.radius (E.observed.path a 0))
    S.finiteVariation S.state
    (stateLocalization_decomposition hB S.horizon (S.window.rows a) (E.observed.path a 0)
      (windowFV E S.window a) (windowState E S.window a)
      (windowState_adapted E S.window a) (windowState_continuous E S.window a)
      (window_decomposition E S.window a) S.radius)
    ((((E.observed.adapted a 0).mono (ℱ.le 0)).measurable).indicator
      ((ℱ.le 0) _ (measurableSet_stateInitialBall (windowState_adapted E S.window a) S.radius)))
    (fun i t ↦ ((localizedFiniteVariation_adapted (windowState_adapted E S.window a)
      (windowState_continuous E S.window a) (windowFV E S.window a)
      (windowFV_adapted E S.window hnull a) (windowFV_continuous E S.window a)
      S.radius i t).mono (ℱ.le t)).measurable)
    (fun i ↦ .of_forall fun ω ↦
      (localizedFiniteVariation_continuous (windowFV E S.window a)
        (windowFV_continuous E S.window a) S.radius i ω).continuousOn)
    (fun i ↦ (windowFV_variation E S.window a i).mono fun ω hω ↦
      localizedFiniteVariation_bv (windowFV E S.window a) S.horizon S.radius i ω hω)
    (stateLocalization_predictable (windowState_adapted E S.window a)
      (windowState_continuous E S.window a) S.radius)
    (.of_forall (stateLocalization_continuous (windowState_continuous E S.window a) S.radius))
    (S.gradient F hF)
  filter_upwards [h] with ω hω
  simpa only [endpoint,initial,drift,innovation,qv] using hω

omit [Finite J] in
theorem innovation_integrable : Integrable (S.innovation F hF) μ :=
  finiteStochasticTerm_integrable hB S.horizon hF
    (stateLocalization_predictable (windowState_adapted E S.window a)
      (windowState_continuous E S.window a) S.radius) (S.gradient F hF) S.rows
omit [Finite J] in
theorem innovation_mean : (∫ ω,S.innovation F hF ω ∂μ)=0 :=
  finiteStochasticTerm_integral_zero hB S.horizon hF
    (stateLocalization_predictable (windowState_adapted E S.window a)
      (windowState_continuous E S.window a) S.radius) (S.gradient F hF) S.rows
end ObservableWindow

variable [Fintype J]

/-- Expectation passage for the actual stopped observable. Every sample is
built from the same complete native equation and its original source rows.
The finite-variation limit retains the full writer; this form is used for
relation observables, whose physical regulators are absent. No centered
observable identity or innovation expectation is assumed. -/
structure ObservableUnstopping (τ : Ω → ℝ≥0) (a : A)
    (F : MindState (Fin (N a)) (n a) (V a) (Λ a) → ℝ) where
  sample : ℕ → ObservableWindow E a
  endpoint_integrable : ∀ k,Integrable ((sample k).endpoint F) μ
  initial_integrable : ∀ k,Integrable ((sample k).initial F) μ
  drift_integrable : ∀ k,Integrable ((sample k).drift F) μ
  qv_integrable : ∀ k,Integrable ((sample k).qv F) μ
  endpoint_limit : Tendsto (fun k ↦ ∫ ω,(sample k).endpoint F ω ∂μ) atTop
    (𝓝 (∫ ω,F (E.observed.path a (τ ω) ω) ∂μ))
  initial_limit : Tendsto (fun k ↦ ∫ ω,(sample k).initial F ω ∂μ) atTop
    (𝓝 (∫ ω,F (E.observed.path a 0 ω) ∂μ))
  drift_limit : Tendsto (fun k ↦ ∫ ω,(sample k).drift F ω ∂μ) atTop
    (𝓝 (∫ ω,∫ t in Ioc 0 (τ ω),
      ∑ c,stateFirst F (E.observed.path a t ω) c*writer E a t ω c ∂timeMeasure ∂μ))
  qv_limit : Tendsto (fun k ↦ ∫ ω,(sample k).qv F ω ∂μ) atTop
    (𝓝 (∫ ω,∫ t in Ioc 0 (τ ω),(1/2:ℝ)*
      ∑ c,∑ d,stateSecond F (E.observed.path a t ω) c d*
        ∑ j,(E.observed.member a).amplitude
          (E.observed.path a t ω,E.observed.input t ω a,E.observed.rawMode t ω a) c j*
          (E.observed.member a).amplitude
          (E.observed.path a t ω,E.observed.input t ω a,E.observed.rawMode t ω a) d j
      ∂timeMeasure ∂μ))

theorem observable_expectation
    (hnull : ∀ U : Set Ω,μ U=0 → MeasurableSet[ℱ 0] U)
    (τ : Ω → ℝ≥0) (a : A)
    (F : MindState (Fin (N a)) (n a) (V a) (Λ a) → ℝ)
    (hF : ContDiff ℝ 2 F) (h : ObservableUnstopping E τ a F) :
    (∫ ω,F (E.observed.path a (τ ω) ω) ∂μ)-(∫ ω,F (E.observed.path a 0 ω) ∂μ)=
      (∫ ω,∫ t in Ioc 0 (τ ω),
        ∑ c,stateFirst F (E.observed.path a t ω) c*writer E a t ω c ∂timeMeasure ∂μ)+
      (∫ ω,∫ t in Ioc 0 (τ ω),(1/2:ℝ)*
        ∑ c,∑ d,stateSecond F (E.observed.path a t ω) c d*
          ∑ j,(E.observed.member a).amplitude
            (E.observed.path a t ω,E.observed.input t ω a,E.observed.rawMode t ω a) c j*
            (E.observed.member a).amplitude
            (E.observed.path a t ω,E.observed.input t ω a,E.observed.rawMode t ω a) d j
        ∂timeMeasure ∂μ) := by
  have he (k : ℕ) :
      (∫ ω,(h.sample k).endpoint F ω ∂μ)-(∫ ω,(h.sample k).initial F ω ∂μ)=
        (∫ ω,(h.sample k).drift F ω ∂μ)+(∫ ω,(h.sample k).qv F ω ∂μ) := by
    have hh := integral_congr_ae ((h.sample k).ito F hF hnull)
    have hsum := integral_add ((h.drift_integrable k).add
      ((h.sample k).innovation_integrable F hF)) (h.qv_integrable k)
    have hsum' := integral_add (h.drift_integrable k)
      ((h.sample k).innovation_integrable F hF)
    simp only [Pi.add_apply] at hsum hsum'
    rw [integral_sub (h.endpoint_integrable k) (h.initial_integrable k),hsum,hsum',
      (h.sample k).innovation_mean F hF,add_zero] at hh
    exact hh
  exact tendsto_nhds_unique (h.endpoint_limit.sub h.initial_limit)
    ((h.drift_limit.add h.qv_limit).congr' (.of_forall fun k ↦ (he k).symm))

end
end MindFormal.A641Awareness
